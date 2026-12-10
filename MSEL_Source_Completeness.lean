import MSEL_Source_Reflection

namespace MSEL.Thesis.Reflection
universe u v
open FirstOrder Clausal

theorem contract_all_complements
    {Func : Type u} {Pred : Type v} [DecidableEq (Atom Func Pred)]
    {Γ : ScopedFormula (Atom Func Pred) → Prop}
    (outer within : ScopedContext (Atom Func Pred)) (id : Nat) (s : Bool)
    (a : Atom Func Pred) (f : ScopedFormula (Atom Func Pred))
    (h : SourceDerives Γ (outer.fill (.mark id s a (within.fill f)))) :
    SourceDerives Γ
      (outer.fill (.mark id s a (within.fill (falsify (!s,a) f)))) := by
  induction f generalizing within with
  | lit t b =>
      by_cases he : (t,b) = (!s,a)
      · have ht : t = !s := congrArg Prod.fst he
        have hb : b = a := congrArg Prod.snd he
        subst t
        subst b
        have hr := SourceDerives.contract outer within id s a a rfl
          (by simpa only [scoped_subst_identity] using h)
        simpa [scoped_subst_identity, falsify] using hr
      · simpa [falsify, he] using h
  | falsum => exact h
  | verum => exact h
  | conj x y ihx ihy =>
      have hx := ihx (composeContext within (.conjLeft .hole y))
        (by simpa only [fill_compose, ScopedContext.fill] using h)
      have hy := ihy (composeContext within (.conjRight (falsify (!s,a) x) .hole))
        (by simpa only [fill_compose, ScopedContext.fill] using hx)
      simpa only [fill_compose, ScopedContext.fill, falsify] using hy
  | disj x y ihx ihy =>
      have hx := ihx (composeContext within (.disjLeft .hole y))
        (by simpa only [fill_compose, ScopedContext.fill] using h)
      have hy := ihy (composeContext within (.disjRight (falsify (!s,a) x) .hole))
        (by simpa only [fill_compose, ScopedContext.fill] using hx)
      simpa only [fill_compose, ScopedContext.fill, falsify] using hy
  | mark other t b body ih =>
      have hb := ih (composeContext within (.markBody other t b .hole))
        (by simpa only [fill_compose, ScopedContext.fill] using h)
      simpa only [fill_compose, ScopedContext.fill, falsify] using hb


theorem close_against_ancestor
    {Func : Type u} {Pred : Type v}
    {Γ : ScopedFormula (Atom Func Pred) → Prop}
    (c : ScopedContext (Atom Func Pred)) (L : Literal (Atom Func Pred))
    (hm : complement L ∈ ancestors c)
    (h : SourceDerives Γ (c.fill (.lit L.1 L.2))) :
    SourceDerives Γ (c.fill .falsum) := by
  rcases L with ⟨s,a⟩
  obtain ⟨outer, within, id, hc⟩ := ancestor_decomposition c (!s,a) hm
  rw [hc, fill_compose, ScopedContext.fill] at h ⊢
  have hr := SourceDerives.contract outer within id (!s) a a rfl
    (by simpa only [scoped_subst_identity, Bool.not_not] using h)
  simpa only [scoped_subst_identity] using hr


theorem connection_transfer
    {Func : Type u} {Pred : Type v} [DecidableEq (Atom Func Pred)]
    {B Γ : ScopedFormula (Atom Func Pred) → Prop}
    (base : ∀ V, B V → SourceDerives Γ V)
    (height : Nat) : ∀ (f : ScopedFormula (Atom Func Pred)) (w : Witness f),
    w.Unmarked → ∀ c : ScopedContext (Atom Func Pred),
    SourceDerives Γ (c.fill f) →
    (∀ L, L ∈ w.literals → Connection B height (ancestors c) L) →
    SourceDerives Γ (c.fill .falsum) := by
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
          have hv : SourceDerives Γ (visitor.fill (.lit (!s) a)) := by
            rw [← he]
            exact base V input
          obtain ⟨id, fresh⟩ := fresh_mark_id
            (ScopedFormula.ids (c.fill (.lit s a)) ++ ScopedFormula.ids (visitor.fill (.lit (!s) a)))
          have expanded0 := SourceDerives.marked id c visitor s a a rfl fresh current hv
          have expanded : SourceDerives Γ
              (c.fill (.mark id s a (visitor.fill .falsum))) := by
            simpa only [scoped_subst_identity] using expanded0
          have contracted0 := contract_all_complements c .hole id s a
            (visitor.fill .falsum) (by simpa only [ScopedContext.fill] using expanded)
          have heq : falsify (!s,a) (visitor.fill .falsum) = falsify (!s,a) V := by
            rw [he]
            exact (falsify_selected (!s,a) visitor).symm
          have contracted : SourceDerives Γ
              (c.fill (.mark id s a (falsify (!s,a) V))) := by
            simpa only [ScopedContext.fill, heq] using contracted0
          obtain ⟨vw', vu', vlits⟩ := falsification_witness (!s,a) vw vu
          let nested := composeContext c (.markBody id s a .hole)
          have hn : SourceDerives Γ (nested.fill (falsify (!s,a) V)) := by
            simpa only [nested, fill_compose, ScopedContext.fill] using contracted
          have hc : ∀ K, K ∈ vw'.literals → Connection B smaller (ancestors nested) K := by
            intro K hk
            rw [vlits] at hk
            have hh : K ∈ vw.literals ∧ K ≠ (!s,a) := by simpa [without] using hk
            have hi := children K hh.1 hh.2
            simpa only [nested, ancestors_compose, ancestors, List.nil_append, List.singleton_append] using hi
          have closed := lower smaller (Nat.lt_succ_self smaller)
            (falsify (!s,a) V) vw' vu' nested hn hc
          apply SourceDerives.reduce c id s a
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
        have hn : SourceDerives Γ (nested.fill x) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wx.literals → Connection B height (ancestors nested) L := by
          intro L hl
          simpa only [nested, ancestors_compose, ancestors, List.nil_append] using closures L hl
        have closed := ihx wx hu nested hn hc
        exact .simplify (.context c (.basic (.andFalseLeft y)))
          (by simpa only [nested, fill_compose, ScopedContext.fill] using closed)
      | conjRight x wy =>
        let nested := composeContext c (.conjRight x .hole)
        have hn : SourceDerives Γ (nested.fill y) := by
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
        have hn : SourceDerives Γ (nested.fill x) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wx.literals → Connection B height (ancestors nested) L := by
          intro L hl
          have hi := closures L (List.mem_append.mpr (Or.inl hl))
          simpa only [nested, ancestors_compose, ancestors, List.nil_append] using hi
        have leftClosed := ihx wx hu.1 nested hn hc
        have rightGiven : SourceDerives Γ (c.fill y) :=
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
        have hn : SourceDerives Γ (nested.fill body) := by
          simpa only [nested, fill_compose, ScopedContext.fill] using current
        have hc : ∀ L, L ∈ wb.literals → Connection B height (ancestors nested) L := by
          intro L hl
          have hi := (closures L hl).weaken ((s,a) :: ancestors c)
            (fun l hm => List.mem_cons.mpr (Or.inr hm))
          simpa only [nested, ancestors_compose, ancestors, List.nil_append, List.singleton_append] using hi
        have closed := ih wb hu nested hn hc
        exact .reduce c id s a (by simpa only [nested, fill_compose, ScopedContext.fill] using closed)

theorem connection_refutation_simulates
    {Func : Type u} {Pred : Type v} [DecidableEq (Atom Func Pred)]
    (B : ScopedFormula (Atom Func Pred) → Prop) (h : ConnectionRefutation B) :
    SourceDerives B .falsum := by
  obtain ⟨F, hf, w, hu, height, closures⟩ := h
  exact connection_transfer (fun V hv => .given V hv) height F w hu .hole (.given F hf) closures


theorem ground_resolution_refutation_simulates
    {Func : Type u} {Pred : Type v} [DecidableEq (FirstOrder.Atom Func Pred)]
    (B : ScopedFormula (FirstOrder.Atom Func Pred) → Prop)
    (h : Resolution (BaseClauses B) empty) : SourceDerives B .falsum :=
  connection_refutation_simulates B (resolution_refutation_connects h)


theorem finite_ground_complete
    {Func : Type u} {Pred : Type v}
    (Fs : List (ScopedFormula (FirstOrder.Atom Func Pred)))
    (unmarked : ∀ f, f ∈ Fs → ScopedFormula.ids f = [])
    (unsat : ¬ ∃ ρ, ∀ f, f ∈ Fs → ScopedFormula.eval ρ f) :
    SourceDerives (fun f => f ∈ Fs) .falsum := by
  classical
  let B := fun f => f ∈ Fs
  have support : ∀ C, BaseClauses B C → ∀ L, C L → L.2 ∈ Fs.flatMap atoms := by
    rintro C ⟨f,hf,w,hu,rfl⟩ L hL
    exact List.mem_flatMap.mpr ⟨f,hf,w.literal_mem_atoms hL⟩
  have clauseUnsat : Unsatisfiable (BaseClauses B) := by
    rintro ⟨ρ,hρ⟩
    apply unsat
    refine ⟨ρ, ?_⟩
    intro f hf
    apply (projection_semantics ρ f).mpr
    intro w
    exact hρ (asSet w.literals) ⟨f,hf,w,w.unmarked_of_ids_empty (unmarked f hf),rfl⟩
  exact ground_resolution_refutation_simulates B
    (resolution_complete_finite_support (Fs.flatMap atoms) support clauseUnsat)


end MSEL.Thesis.Reflection
