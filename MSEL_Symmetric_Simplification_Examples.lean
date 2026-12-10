import MSEL_Boolean_Examples

namespace MSEL.Thesis.SymmetricExamples
open FirstOrder

-- The four formerly missing source steps, for an arbitrary formula.
example {A : Type} (x : Source A) : Simplifies (.disj .falsum x) x :=
  .inside .hole (.F1_left x)
example {A : Type} (x : Source A) : Simplifies (.conj .falsum x) .falsum :=
  .inside .hole (.F2_left x)
example {A : Type} (x : Source A) : Simplifies (.disj .verum x) .verum :=
  .inside .hole (.V1_left x)
example {A : Type} (x : Source A) : Simplifies (.conj .verum x) x :=
  .inside .hole (.V2_left x)

-- A negative context uses the dual NNF identity, rather than merely a
-- positive-context semantic implication.
example {A : Type} (x : Source A) : Boolean.Rewrite
    ((Source.neg (.conj .falsum x)).nnf true) ScopedFormula.verum :=
  simplification_simulation (.inside (.neg .hole) (.F2_left x)) true

-- The surrounding ancestor and the chain of every surviving observation
-- are retained when simplifying its continuation.
example {A : Type} (a : A) (x : Source A) :
    (Boolean.traces ((Source.block 7 true a true x).nnf true)).Sublist
      (Boolean.traces ((Source.block 7 true a true (.conj .verum x)).nnf true)) :=
  simplification_preserves_scopes (.inside (.body 7 true a true .hole) (.V2_left x)) true

abbrev A := Atom Unit Bool
def p : A := ⟨true, []⟩
def q : A := ⟨false, []⟩
def identity : Nat → Term Unit := Term.var
def inputs (x : Source A) : Prop :=
  x = .conj (.lit true p) (.lit true q) ∨ x = .lit false p

/-- A constant-free starting base: {P ∧ Q, ¬P}. The inference creates
⊥ ∧ Q, and the newly explicit left-hand F2 completes the refutation. -/
theorem conjunction_refutation : Full.Proof inputs .falsum := by
  have middle : Full.Proof inputs (.conj .falsum (.lit true q)) := by
    apply Full.Proof.step (.inference (Rule.unmarked identity
      (.conjLeft .hole (.lit true q)) .hole true false p p rfl rfl))
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .given _ (Or.inl rfl)
    · exact .given _ (Or.inr rfl)
  apply Full.Proof.step (.simplify (.inside .hole (.F2_left (.lit true q))))
  intro x hx
  have he : x = Source.conj .falsum (.lit true q) := by simpa [Path.fill] using hx
  subst x
  exact middle

theorem conjunction_refutation_simulates :
    ScopedFOPlus.Derives (Premises inputs) .falsum :=
  Full.proof_simulation conjunction_refutation

#print axioms MSEL.Thesis.source_conj_comm
#print axioms MSEL.Thesis.source_disj_comm
#print axioms MSEL.Thesis.constant_rule_simulation
#print axioms MSEL.Thesis.simplification_preserves_scopes
#print axioms MSEL.Thesis.Full.deduction_sound
#print axioms conjunction_refutation_simulates
end MSEL.Thesis.SymmetricExamples
