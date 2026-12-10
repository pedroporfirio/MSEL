import MSEL_Scoped_Derivations

/-!
Small audit examples for the explicit mark-scope calculus.
The out-of-scope counterexample shows why an ancestor mark cannot justify
replacement of a complementary literal in an unrelated disjunct.
-/

namespace MSEL.ScopedExamples

inductive AtomName where
  | p
  deriving Repr

/-- A valuation in which `p` is false. -/
def valuation : AtomName → Prop := fun _ => False

/-- The original disjunction is valid even when its left marked block fails. -/
example :
    ScopedFormula.eval valuation
      (.disj (.mark 7 true .p .verum) (.lit false .p)) := by
  simp [ScopedFormula.eval, ScopedFormula.erase, Formula.eval,
    Formula.litTruth, valuation]

/-- Deleting the complement OUTSIDE the mark's scope is not justified:
    this modification makes the previously true disjunction false. -/
example :
    ¬ ScopedFormula.eval valuation
      (.disj (.mark 7 true .p .verum) .falsum) := by
  simp [ScopedFormula.eval, ScopedFormula.erase, Formula.eval,
    Formula.litTruth, valuation]

/-- The two complementary unit clauses have a syntactic refutation. -/
def base (f : ScopedFormula AtomName) : Prop :=
  f = .lit true .p ∨ f = .lit false .p

theorem unit_refutation :
    MSEL.Scoped.Derives base (.falsum : ScopedFormula AtomName) := by
  exact MSEL.Scoped.Derives.unmarked .hole .hole true .p
    (MSEL.Scoped.Derives.given _ (Or.inl rfl))
    (MSEL.Scoped.Derives.given _ (Or.inr rfl))

end MSEL.ScopedExamples
