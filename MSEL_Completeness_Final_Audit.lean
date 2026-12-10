import MSEL_Completeness
import MSEL_Classical_Reuse_Audit
namespace MSEL.Completeness.Examples
open FirstOrder Thesis Thesis.Reflection Thesis.Lifting

abbrev T := Term Unit
abbrev A := Atom Unit Unit
def c : T := .app () []
def repeatedLeft : A := ⟨(),[.var 0,.var 0]⟩
def repeatedRight : A := ⟨(),[.var 1,c]⟩

theorem repeated_variable_mgu : ∃ mu, MostGeneral mu repeatedLeft repeatedRight := by
  apply ClassicalUnification.atom_mgu_existence Unit Unit repeatedLeft repeatedRight
  refine ⟨fun n => if n = 0 ∨ n = 1 then c else .var n,?_⟩
  simp [Atom.subst,Term.subst,repeatedLeft,repeatedRight,c]

theorem cyclic_equation_has_no_unifier :
    ¬ ∃ sigma : Nat → T,
      Term.subst sigma (.var 0) = Term.subst sigma (.app () [.var 0]) := by
  rintro ⟨sigma,he⟩
  have hc := ClassicalUnification.occurs_check sigma 0 (.app () [.var 0])
    (by simp) (by simpa only [Term.subst] using he)
  exact hc (by simp [Variables.term])

theorem different_symbols_have_no_unifier :
    ¬ ∃ sigma : Nat → Term Bool,
      Term.subst sigma (.app true []) = Term.subst sigma (.app false []) := by
  rintro ⟨sigma,he⟩
  simp [Term.subst] at he

-- This strict MGU proof starts from semantic unsatisfiability. Neither a
-- unification theorem nor compactness is supplied as a hypothesis.
open MSEL.ClassicalReuse.Examples in
theorem closed_first_order_mgu_refutation : Thesis.MGU.Proof premises .falsum := by
  apply first_order_refutation premises
  · intro x hx
    rcases hx with rfl | rfl <;> exact .lit _ _
  · rintro ⟨I,hmodel⟩
    let base : MSEL.ClassicalReuse.Examples.T := .var 0
    let image := I.function () [base]
    have hp := hmodel host (Or.inl rfl) (fun _ => image)
    have hn := hmodel visitor (Or.inr rfl) (fun _ => base)
    simp only [host,visitor,Source.erase,RawFormula.eval,Formula.litTruth,Atom.eval,
      MSEL.ClassicalReuse.Examples.p,List.map_cons,List.map_nil,Term.eval] at hp hn
    exact hn hp

open MSEL.ClassicalReuse.Examples in
example : ∃ ds, Full.Deduction premises ds ∧ Source.falsum ∈ ds :=
  Full.proof_to_deduction closed_first_order_mgu_refutation.forget
end MSEL.Completeness.Examples

-- No compactness, MGU-existence, resolution-completeness or MSEL-simulation
-- premise remains on either of these final signatures.
#check MSEL.Completeness.first_order_refutation
#check MSEL.Completeness.refutable_iff_unsatisfiable
#print axioms MSEL.ClassicalUnification.list_mgu_exists
#print axioms MSEL.ClassicalUnification.atom_mgu_existence
#print axioms MSEL.Completeness.first_order_refutation
#print axioms MSEL.Completeness.first_order_deduction
#print axioms MSEL.Completeness.refutable_iff_unsatisfiable
#print axioms MSEL.Completeness.Examples.repeated_variable_mgu
#print axioms MSEL.Completeness.Examples.cyclic_equation_has_no_unifier
#print axioms MSEL.Completeness.Examples.closed_first_order_mgu_refutation
