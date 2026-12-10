import MSEL_Classical_Compactness
namespace MSEL.ClassicalReuse.Examples
open FirstOrder Thesis Thesis.Reflection Thesis.InstanceReflection

-- An infinite family: every positive atom P(n), together with not P(0).
def infiniteFamily (f : ScopedFormula Nat) : Prop :=
  (∃ n, f = .lit true n) ∨ f = .lit false 0

theorem infinite_family_finite_witness :
    ∃ Fs : List (ScopedFormula Nat), (∀ f, f ∈ Fs → infiniteFamily f) ∧
      (¬ ∃ rho, ∀ f, f ∈ Fs → ScopedFormula.eval rho f) := by
  apply propositional_compactness Nat infiniteFamily
  rintro ⟨rho,hmodel⟩
  have hp := hmodel (.lit true 0) (Or.inl ⟨0,rfl⟩)
  have hn := hmodel (.lit false 0) (Or.inr rfl)
  exact hn hp

abbrev T := Term Unit
abbrev A := Atom Unit Unit
def p (t : T) : A := ⟨(),[t]⟩
def host : Source A := .lit true (p (.var 0))
def visitor : Source A := .lit false (p (.app () [.var 0]))
def premises (x : Source A) : Prop := x = host ∨ x = visitor

-- A semantic first-order refutation, without supplying a ground proof,
-- a finite-instance certificate, or a compactness theorem as a parameter.
-- The chosen old source relation admits any unifier; the MGU-restricted
-- theorem remains separately identified and explicitly parameterized.
theorem first_order_semantic_refutation : Full.Proof premises .falsum := by
  apply first_order_refutation_any_unifier premises
  · intro x hx
    rcases hx with rfl | rfl <;> exact .lit _ _
  · rintro ⟨I,hmodel⟩
    let base : T := .var 0
    let image : T := I.function () [base]
    have hp := hmodel host (Or.inl rfl) (fun _ => image)
    have hn := hmodel visitor (Or.inr rfl) (fun _ => base)
    simp only [host,visitor,Source.erase,RawFormula.eval,Formula.litTruth,Atom.eval,p,
      List.map_cons,List.map_nil,Term.eval] at hp hn
    exact hn hp

end MSEL.ClassicalReuse.Examples

-- Compactness has been discharged; only the MGU-existence parameter
-- appears on the MGU-restricted signature. The any-unifier signature has
-- neither of v18's two external classical parameters.
#check MSEL.ClassicalReuse.first_order_refutation
#check MSEL.ClassicalReuse.first_order_refutation_any_unifier
#print axioms MSEL.ClassicalReuse.propositional_compactness
#print axioms MSEL.ClassicalReuse.first_order_refutation_any_unifier
#print axioms MSEL.ClassicalReuse.first_order_refutation
#print axioms MSEL.ClassicalReuse.Examples.infinite_family_finite_witness
#print axioms MSEL.ClassicalReuse.Examples.first_order_semantic_refutation

