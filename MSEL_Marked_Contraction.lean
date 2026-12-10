import MSEL_FirstOrder_Semantics

/-!
# MSEL marked contraction within a correctly scoped continuation

Marks are represented only by the truth value of their ancestral literal;
`outer` is the enclosing formula, and `within` locates a complementary
occurrence inside that ancestor's continuation. The theorem states that
replacing this occurrence by bottom preserves truth in the marked scope.

This does NOT yet encode mark IDs, multiple ancestors, or all admissibility
conditions of the complete marked calculus. Those are separate obligations.
-/

namespace MSEL

universe u

/-- If an ancestor literal is held true, its complement is false in the
    ancestor's continuation. Replacing the selected complement with bottom
    therefore preserves the complete conjunction's truth value. -/
theorem contraction_inside_mark
    {A : Type u} (ρ : A → Prop)
    (within : Context A) (sign : Bool) (a : A) :
    Formula.eval ρ
      (.conj (.lit sign a) (within.fill (.lit (!sign) a))) ↔
    Formula.eval ρ
      (.conj (.lit sign a) (within.fill .falsum)) := by
  constructor
  · intro h
    have hReduce : Formula.litTruth ρ (!sign) a → False :=
      complementary_literals ρ sign a h.1
    exact ⟨h.1,
      Context.monotone ρ within (.lit (!sign) a) .falsum
        hReduce h.2⟩
  · intro h
    exact ⟨h.1,
      Context.monotone ρ within .falsum (.lit (!sign) a)
        (fun hf => False.elim hf) h.2⟩

/-- A valid ancestor contraction remains valid inside an arbitrary positive
    enclosing context. The `within` scope is essential. -/
theorem contraction_in_outer_context
    {A : Type u} (ρ : A → Prop)
    (outer within : Context A) (sign : Bool) (a : A) :
    Formula.eval ρ
      (outer.fill (.conj (.lit sign a)
        (within.fill (.lit (!sign) a)))) ↔
    Formula.eval ρ
      (outer.fill (.conj (.lit sign a)
        (within.fill .falsum))) := by
  have hLocal := contraction_inside_mark ρ within sign a
  constructor
  · exact Context.monotone ρ outer _ _ hLocal.mp
  · exact Context.monotone ρ outer _ _ hLocal.mpr

/-- The Boolean reduction `[L] ∧ ⊥ = ⊥` is valid under any positive
    enclosing context. -/
theorem marked_false_reduction
    {A : Type u} (ρ : A → Prop)
    (outer : Context A) (sign : Bool) (a : A) :
    Formula.eval ρ (outer.fill (.conj (.lit sign a) .falsum)) ↔
    Formula.eval ρ (outer.fill .falsum) := by
  constructor
  · apply Context.monotone ρ outer _ _
    intro h
    exact h.2
  · apply Context.monotone ρ outer _ _
    intro h
    exact False.elim h

/-- A marked complementary *unit* continuation closes to bottom.
    It combines the two previously proved transformations. -/
theorem marked_unit_closure
    {A : Type u} (ρ : A → Prop)
    (outer : Context A) (sign : Bool) (a : A) :
    Formula.eval ρ
      (outer.fill (.conj (.lit sign a) (.lit (!sign) a))) ↔
    Formula.eval ρ (outer.fill .falsum) := by
  have hContract := contraction_in_outer_context ρ outer
    (Context.hole : Context A) sign a
  have hReduce := marked_false_reduction ρ outer sign a
  exact Iff.trans hContract hReduce

end MSEL
