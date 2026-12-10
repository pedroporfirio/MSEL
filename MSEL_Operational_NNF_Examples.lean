import MSEL_Operational_NNF

/-!
Concrete negative-context test: in the antecedent of implication,
Definition 4.3 inserts a disjunction with a negated continuation.
After NNF, this is the conjunction of the effective ancestor with the
unmodified visitor continuation, as required by Theorem 6.1.
-/
namespace MSEL.OperationalExamples

inductive AtomName where
  | p | q
  deriving Repr

/-- The source host is `p → q`, with the selected `p` in a negative context. -/
def host : RawContext AtomName :=
  .implLeft .hole (.lit true .q)

/-- The source visitor is `p`, at a positive occurrence. -/
def visitor : RawContext AtomName := .hole

/-- Original and NNF calculations agree for this negative-context case. -/
example :
    RawFormula.nnf
      (host.markedInference visitor true .p) true =
    expandMarked (host.nnfContext true) (visitor.nnfContext true)
      (host.effectiveSign true true) .p := by
  exact RawContext.nnf_marked_inference host visitor true .p

/-- The raw inference is logically correct when the original premises hold. -/
example (ρ : AtomName → Prop)
    (hh : RawFormula.eval ρ (host.fill (.lit true .p)))
    (hv : RawFormula.eval ρ (visitor.fill (.lit true .p))) :
    RawFormula.eval ρ (host.markedInference visitor true .p) := by
  apply raw_marked_sound ρ host visitor true true .p
  · rfl
  · exact hh
  · exact hv

end MSEL.OperationalExamples
