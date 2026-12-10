import MSEL_Clausal_Connection

/-!
Constructive transfer of a finite clausal connection closure to MSEL (the
ground core of Appendix A.4). The closure relation was defined independently
of MSEL. No completeness or simulation axiom is used in this proof.
-/
namespace MSEL.Clausal
universe u v
open FirstOrder

theorem connection_transfer
    {Func : Type u} {Pred : Type v} [DecidableEq (Atom Func Pred)]
    {B Γ : ScopedFormula (Atom Func Pred) → Prop}
    (base : ∀ V, B V → ScopedFOPlus.Derives Γ V)
    (height : Nat) : ∀ (f : ScopedFormula (Atom Func Pred)) (w : Witness f),
    w.Unmarked → ∀ c : ScopedContext (Atom Func Pred),
    ScopedFOPlus.Derives Γ (c.fill f) →
    (∀ L, L ∈ w.literals → Connection B height (ancestors c) L) →
    ScopedFOPlus.Derives Γ (c.fill .falsum) := by
  induction height using Nat.strongRecOn with
  | ind height lower =>
    intro f
    induction f with
    | lit s a =>
      intro w hu c current closures
      cases w with
      | lit s a =>
        have cl := closures (s,a) (by simp [Witness.literals])
        cases cl with
        | ancestor height available => exact close_against_ancestor c (s,a) available current
        | @extension smaller P L V input vw vu pivot children =>
          obtain ⟨visitor, he⟩ := witness_literal_context vw vu (!s,a) pivot
          have hv : ScopedFOPlus.Derives Γ (visitor.fill (.lit (!s) a)) := by
            rw [← he]
            exact base V input
          obtain ⟨id, fresh⟩ := fresh_mark_id
            (ScopedFormula.ids (c.fill (.lit s a)) ++ ScopedFormula.ids (visitor.fill (.lit (!s) a)))
          have expanded0 := ScopedFOPlus.Derives.marked Term.var id c visitor s a a rfl fresh current hv
          have expanded : ScopedFOPlus.Derives Γ
              (c.fill (.mark id s a (visitor.fill .falsum))) := by
            simpa only [scoped_subst_identity] using expanded0
          have contracted0 := contract_all_complements c .hole id s a
            (visitor.fill .falsum) (by simpa only [ScopedContext.fill] using expanded)
          have heq : falsify (!s,a) (visitor.fill .falsum) = falsify (!s,a) V := by
            rw [he]
            exact (falsify_selected (!s,a) visitor).symm
          have contracted : ScopedFOPlus.Derives Γ
              (c.fill (.mark id s a (falsify (!s,a) V))) := by
            simpa only [ScopedContext.fill, heq] using contracted0
          obtain ⟨vw', vu', vlits⟩ := falsification_witness (!s,a) vw vu
          let nested := composeContext c (.markBody id s a .hole)
          have hn : ScopedFOPlus.Derives Γ (nested.fill (falsify (!s,a) V)) := by
            simpa only [nested, fill_compose, ScopedContext.fill] using contracted
          have hc : ∀ K, K ∈ vw'.literals → Connection B smaller (ancestors nested) K := by
            intro K hk
            rw [vlits] at hk
            have hh : K ∈ vw.literals ∧ K ≠ (!s,a) := by simpa [without] using hk
            have hi := children K hh.1 hh.2
            simpa only [nested, ancestors_compose, ancestors, List.nil_append, List.singleton_append] using hi
          have closed := lower smaller (Nat.lt_succ_self smaller)
            (falsify (!s,a) V) vw' vu' nested hn hc
          apply ScopedFOPlus.Derives.reduce c id s a
          simpa only [nested, fill_compose, ScopedContext.fill] using closed
    | falsum =>
      intro w hu c current closures
      exact current
    | verum =>
      intro w
      cases w
    | conj x y ihx ihy =>
      intro w hu c current closures
      cases w with
      | conjLeft wx y =>
        let nested := composeContext c (.conjLeft .hole y)
        have hn : ScopedFOPlus.Derives Γ (nested.fill x) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wx.literals → Connection B height (ancestors nested) L := by
          intro L hl
          simpa only [nested, ancestors_compose, ancestors, List.nil_append] using closures L hl
        have closed := ihx wx hu nested hn hc
        exact .simplify (.context c (.basic (.andFalseLeft y)))
          (by simpa only [nested, fill_compose, ScopedContext.fill] using closed)
      | conjRight x wy =>
        let nested := composeContext c (.conjRight x .hole)
        have hn : ScopedFOPlus.Derives Γ (nested.fill y) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wy.literals → Connection B height (ancestors nested) L := by
          intro L hl
          simpa only [nested, ancestors_compose, ancestors, List.nil_append] using closures L hl
        have closed := ihy wy hu nested hn hc
        exact .simplify (.context c (.basic (.andFalseRight x)))
          (by simpa only [nested, fill_compose, ScopedContext.fill] using closed)
    | disj x y ihx ihy =>
      intro w hu c current closures
      cases w with
      | disj wx wy =>
        let nested := composeContext c (.disjLeft .hole y)
        have hn : ScopedFOPlus.Derives Γ (nested.fill x) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wx.literals → Connection B height (ancestors nested) L := by
          intro L hl
          have hi := closures L (List.mem_append.mpr (Or.inl hl))
          simpa only [nested, ancestors_compose, ancestors, List.nil_append] using hi
        have leftClosed := ihx wx hu.1 nested hn hc
        have rightGiven : ScopedFOPlus.Derives Γ (c.fill y) :=
          .simplify (.context c (.basic (.orFalseLeft y)))
            (by simpa only [nested, fill_compose, ScopedContext.fill] using leftClosed)
        exact ihy wy hu.2 c rightGiven
          (fun L hl => closures L (List.mem_append.mpr (Or.inr hl)))
    | mark id s a body ih =>
      intro w hu c current closures
      cases w with
      | markAncestor id s a body => exact hu.elim
      | markBody id s a wb =>
        let nested := composeContext c (.markBody id s a .hole)
        have hn : ScopedFOPlus.Derives Γ (nested.fill body) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wb.literals → Connection B height (ancestors nested) L := by
          intro L hl
          have hi := (closures L hl).weaken ((s,a) :: ancestors c)
            (fun l hm => List.mem_cons.mpr (Or.inr hm))
          simpa only [nested, ancestors_compose, ancestors, List.nil_append, List.singleton_append] using hi
        have closed := ih wb hu nested hn hc
        exact .reduce c id s a (by simpa only [nested, fill_compose, ScopedContext.fill] using closed)

def ConnectionRefutation {A : Type u} (B : ScopedFormula A → Prop) : Prop :=
  ∃ F, B F ∧ ∃ w : Witness F, w.Unmarked ∧ ∃ height,
    ∀ L, L ∈ w.literals → Connection B height [] L

/-- This proves the MSEL-specific transfer. Existence of a clausal connection
refutation for EVERY unsatisfiable base is a separate metatheorem; it is not
silently assumed or asserted here. -/
theorem connection_refutation_simulates
    {Func : Type u} {Pred : Type v} [DecidableEq (Atom Func Pred)]
    (B : ScopedFormula (Atom Func Pred) → Prop) (h : ConnectionRefutation B) :
    ScopedFOPlus.Derives B .falsum := by
  obtain ⟨F, hf, w, hu, height, closures⟩ := h
  exact connection_transfer (fun V hv => .given V hv) height F w hu .hole (.given F hf) closures

end MSEL.Clausal
