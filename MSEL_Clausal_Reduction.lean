import MSEL_Clausal_Projection
import MSEL_Scoped_Boolean_Calculus

/-!
Operational reduction and projection witnesses. Reductions are generated
ONLY by the certified Boolean rewrites and discharge of a false marked body.
They are not defined by semantic entailment. In particular an empty projected
clause will be connected to an actual finite reduction to bottom.
-/
namespace MSEL.Clausal
universe u v

def composeContext {A : Type u} : ScopedContext A → ScopedContext A → ScopedContext A
  | .hole, d => d
  | .conjLeft c y, d => .conjLeft (composeContext c d) y
  | .conjRight y c, d => .conjRight y (composeContext c d)
  | .disjLeft c y, d => .disjLeft (composeContext c d) y
  | .disjRight y c, d => .disjRight y (composeContext c d)
  | .markBody id s a c, d => .markBody id s a (composeContext c d)

theorem fill_compose {A : Type u} (c d : ScopedContext A) (x : ScopedFormula A) :
    (composeContext c d).fill x = c.fill (d.fill x) := by
  induction c with
  | hole => rfl
  | conjLeft c y ih => simp [composeContext, ScopedContext.fill, ih]
  | conjRight y c ih => simp [composeContext, ScopedContext.fill, ih]
  | disjLeft c y ih => simp [composeContext, ScopedContext.fill, ih]
  | disjRight y c ih => simp [composeContext, ScopedContext.fill, ih]
  | markBody id s a c ih => simp [composeContext, ScopedContext.fill, ih]

inductive Reduces {A : Type u} : ScopedFormula A → ScopedFormula A → Prop where
  | boolean {x y} : Boolean.Rewrite x y → Reduces x y
  | markFalse (id : Nat) (s : Bool) (a : A) : Reduces (.mark id s a .falsum) .falsum
  | refl (x) : Reduces x x
  | context (c : ScopedContext A) {x y} : Reduces x y → Reduces (c.fill x) (c.fill y)
  | trans {x y z} : Reduces x y → Reduces y z → Reduces x z

theorem reduction_equiv {A : Type u} (ρ : A → Prop) {x y : ScopedFormula A}
    (r : Reduces x y) : ScopedFormula.eval ρ x ↔ ScopedFormula.eval ρ y := by
  induction r with
  | boolean r => exact Boolean.rewrite_equiv ρ r
  | markFalse id s a => exact scoped_reduction_equiv ρ .hole id s a
  | refl x => exact Iff.rfl
  | context c r ih => exact Boolean.context_equiv ρ c ih
  | trans r s ihr ihs => exact ihr.trans ihs

theorem reduction_in_derivation_context
    {Func : Type u} {Pred : Type v}
    {Γ : ScopedFormula (FirstOrder.Atom Func Pred) → Prop}
    {x y : ScopedFormula (FirstOrder.Atom Func Pred)}
    (r : Reduces x y) (c : ScopedContext (FirstOrder.Atom Func Pred))
    (h : ScopedFOPlus.Derives Γ (c.fill x)) : ScopedFOPlus.Derives Γ (c.fill y) := by
  induction r generalizing c with
  | boolean r => exact .simplify (.context c r) h
  | markFalse id s a => exact .reduce c id s a h
  | refl x => exact h
  | context d r ih =>
      have hc := ih (composeContext c d) (by simpa only [fill_compose] using h)
      simpa only [fill_compose] using hc
  | trans r s ihr ihs => exact ihs c (ihr c h)

theorem reduction_preserves_derivability
    {Func : Type u} {Pred : Type v}
    {Γ : ScopedFormula (FirstOrder.Atom Func Pred) → Prop}
    {x y : ScopedFormula (FirstOrder.Atom Func Pred)}
    (r : Reduces x y) (h : ScopedFOPlus.Derives Γ x) : ScopedFOPlus.Derives Γ y :=
  reduction_in_derivation_context r .hole h

/-- A full empty witness is sufficient; it cannot select an ancestor literal
since such a selected literal would make its occurrence list nonempty. -/
theorem empty_witness_reduces {A : Type u} {f : ScopedFormula A}
    (w : Witness f) (h : w.literals = []) : Reduces f .falsum := by
  induction w with
  | lit s a => simp [Witness.literals] at h
  | falsum => exact .refl _
  | conjLeft w y ih =>
      exact .trans (.context (.conjLeft .hole y) (ih h))
        (.boolean (.basic (.andFalseLeft y)))
  | conjRight x w ih =>
      exact .trans (.context (.conjRight x .hole) (ih h))
        (.boolean (.basic (.andFalseRight x)))
  | disj wx wy ihx ihy =>
      have he : wx.literals = [] ∧ wy.literals = [] := List.append_eq_nil_iff.mp h
      exact .trans (.context (.disjLeft .hole _) (ihx he.1))
        (.trans (.boolean (.basic (.orFalseLeft _))) (ihy he.2))
  | markAncestor id s a body => simp [Witness.literals] at h
  | markBody id s a w ih =>
      exact .trans (.context (.markBody id s a .hole) (ih h)) (.markFalse id s a)

theorem projected_empty_reduces {A : Type u} {f : ScopedFormula A}
    (h : Projected f empty) : Reduces f .falsum := by
  obtain ⟨w, hw⟩ := h
  exact empty_witness_reduces w (w.literals_nil_iff_set_empty.mpr hw)

/-- The final step of the clausal invariant in Theorem 6.3 is operational. -/
theorem derived_empty_projection_refutes
    {Func : Type u} {Pred : Type v}
    {Γ : ScopedFormula (FirstOrder.Atom Func Pred) → Prop} {f}
    (h : ScopedFOPlus.Derives Γ f) (he : Projected f empty) :
    ScopedFOPlus.Derives Γ .falsum :=
  reduction_preserves_derivability (projected_empty_reduces he) h

theorem boolean_rule_witness {A : Type u} {x y : ScopedFormula A}
    (r : Boolean.NNFRule x y) (w : Witness x) (hu : w.Unmarked) :
    ∃ v : Witness y, v.Unmarked ∧ v.literals.Sublist w.literals := by
  cases r with
  | andTrueRight x =>
      cases w with
      | conjLeft wx y => exact ⟨wx, hu, List.Sublist.refl _⟩
      | conjRight x wy => cases wy
  | andTrueLeft x =>
      cases w with
      | conjLeft wx y => cases wx
      | conjRight x wy => exact ⟨wy, hu, List.Sublist.refl _⟩
  | andFalseRight x => exact ⟨.falsum, True.intro, List.nil_sublist _⟩
  | andFalseLeft x => exact ⟨.falsum, True.intro, List.nil_sublist _⟩
  | orFalseRight x =>
      cases w with
      | disj wx wy =>
        cases wy
        exact ⟨wx, hu.1, by simp [Witness.literals]⟩
  | orFalseLeft x =>
      cases w with
      | disj wx wy =>
        cases wx
        exact ⟨wy, hu.2, List.Sublist.refl _⟩
  | orTrueRight x => cases w with | disj wx wy => cases wy
  | orTrueLeft x => cases w with | disj wx wy => cases wx

theorem witness_in_context {A : Type u} (c : ScopedContext A)
    {x y : ScopedFormula A}
    (h : ∀ w : Witness x, w.Unmarked →
      ∃ v : Witness y, v.Unmarked ∧ v.literals.Sublist w.literals)
    (w : Witness (c.fill x)) (hu : w.Unmarked) :
    ∃ v : Witness (c.fill y), v.Unmarked ∧ v.literals.Sublist w.literals := by
  induction c with
  | hole => exact h w hu
  | conjLeft c z ih =>
    cases w with
    | conjLeft wx z =>
      obtain ⟨v, hv, hs⟩ := ih wx hu
      exact ⟨.conjLeft v z, hv, hs⟩
    | conjRight x wz => exact ⟨.conjRight (c.fill y) wz, hu, List.Sublist.refl _⟩
  | conjRight z c ih =>
    cases w with
    | conjLeft wz x => exact ⟨.conjLeft wz (c.fill y), hu, List.Sublist.refl _⟩
    | conjRight z wx =>
      obtain ⟨v, hv, hs⟩ := ih wx hu
      exact ⟨.conjRight z v, hv, hs⟩
  | disjLeft c z ih =>
    cases w with
    | disj wx wz =>
      obtain ⟨v, hv, hs⟩ := ih wx hu.1
      exact ⟨.disj v wz, ⟨hv, hu.2⟩, hs.append (List.Sublist.refl _)⟩
  | disjRight z c ih =>
    cases w with
    | disj wz wx =>
      obtain ⟨v, hv, hs⟩ := ih wx hu.2
      exact ⟨.disj wz v, ⟨hu.1, hv⟩, (List.Sublist.refl _).append hs⟩
  | markBody id s a c ih =>
    cases w with
    | markAncestor id s a body => exact hu.elim
    | markBody id s a wx =>
      obtain ⟨v, hv, hs⟩ := ih wx hu
      exact ⟨.markBody id s a v, hv, hs⟩

theorem boolean_rewrite_witness {A : Type u} {x y : ScopedFormula A}
    (r : Boolean.Rewrite x y) (w : Witness x) (hu : w.Unmarked) :
    ∃ v : Witness y, v.Unmarked ∧ v.literals.Sublist w.literals := by
  induction r with
  | basic r => exact boolean_rule_witness r w hu
  | refl x => exact ⟨w, hu, List.Sublist.refl _⟩
  | context c r ih => exact witness_in_context c ih w hu
  | trans r s ihr ihs =>
      obtain ⟨v, hv, hvs⟩ := ihr w hu
      obtain ⟨z, hz, hzs⟩ := ihs v hv
      exact ⟨z, hz, hzs.trans hvs⟩

theorem reduction_witness {A : Type u} {x y : ScopedFormula A}
    (r : Reduces x y) (w : Witness x) (hu : w.Unmarked) :
    ∃ v : Witness y, v.Unmarked ∧ v.literals.Sublist w.literals := by
  induction r with
  | boolean r => exact boolean_rewrite_witness r w hu
  | markFalse id s a => exact ⟨.falsum, True.intro, List.nil_sublist _⟩
  | refl x => exact ⟨w, hu, List.Sublist.refl _⟩
  | context c r ih => exact witness_in_context c ih w hu
  | trans r s ihr ihs =>
      obtain ⟨v, hv, hvs⟩ := ihr w hu
      obtain ⟨z, hz, hzs⟩ := ihs v hv
      exact ⟨z, hz, hzs.trans hvs⟩

end MSEL.Clausal
