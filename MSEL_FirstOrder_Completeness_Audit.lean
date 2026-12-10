import MSEL_MGU_Completeness_Assembly
import MSEL_Global_Lifting_Audit
namespace MSEL.Thesis.InstanceReflection.Examples
open FirstOrder Reflection Lifting
abbrev T := Term Unit
abbrev A := Atom Unit Unit
def c : T := .app () []
def p (t : T) : A := ⟨(),[t]⟩
def binding : Nat → T := Lifting.bind 0 c

def premises (x : Source A) : Prop := x = .lit true (p (.var 0)) ∨ x = .lit false (p c)

-- The target explicitly instantiates a universal premise. Reflection must
-- eliminate that standalone instantiation from the resulting SOURCE proof.
theorem reflected_instantiation_refutes : Full.Proof premises .falsum := by
  have pos : ScopedFOPlus.Derives (Instances premises) (.lit true (p (.var 0))) :=
    .given _ ⟨.lit true (p (.var 0)),Term.var,Or.inl rfl,Clausal.scoped_subst_identity _⟩
  have neg : ScopedFOPlus.Derives (Instances premises) (.lit false (p c)) :=
    .given _ ⟨.lit false (p c),Term.var,Or.inr rfl,Clausal.scoped_subst_identity _⟩
  have inst0 := ScopedFOPlus.Derives.instantiate binding _ pos
  have inst : ScopedFOPlus.Derives (Instances premises) (.lit true (p c)) := by
    simpa [binding,Lifting.bind,c,p,ScopedFO.subst,ScopedFormula.mapAtoms,Atom.subst,Term.subst] using inst0
  have result0 := ScopedFOPlus.Derives.unmarked Term.var .hole .hole true (p c) (p c) rfl inst neg
  have result : ScopedFOPlus.Derives (Instances premises) .falsum := result0
  exact instance_refutation_reflects premises result

-- No clausal refutation is given as a premise: the finite substituted
-- inputs are shown propositionally unsatisfiable, then reflected globally.
theorem finite_instances_example : Full.Proof premises .falsum := by
  let Fs : List (ScopedFormula A) := [.lit true (p c),.lit false (p c)]
  apply finite_instances_refute premises Fs
  · intro f hf
    simp only [Fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨.lit true (p (.var 0)),binding,Or.inl rfl,?_⟩
      simp [ScopedFO.subst,ScopedFormula.mapAtoms,Atom.subst,Term.subst,p,binding,Lifting.bind,c]
    · exact ⟨.lit false (p c),Term.var,Or.inr rfl,Clausal.scoped_subst_identity _⟩
  · intro f hf
    simp only [Fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl <;> rfl
  · rintro ⟨rho,hmodel⟩
    have hp := hmodel (.lit true (p c)) (by simp [Fs])
    have hn := hmodel (.lit false (p c)) (by simp [Fs])
    exact hn hp
end MSEL.Thesis.InstanceReflection.Examples

namespace MSEL.Thesis.MGUReflection.Examples
open FirstOrder Reflection Lifting
open MSEL.Thesis.Lifting.GlobalExamples

/-- A restricted source proof whose TYPE guarantees that BOTH unifications
use certified MGUs. Every constructor forgets to a pre-existing source step. -/
theorem checked_marked_refutation : MGU.Proof premises .falsum := by
  have hh : MGU.Proof premises host := .given _ (Or.inl rfl)
  have hv : MGU.Proof premises visitor := .given _ (Or.inr rfl)
  let vp : Path A := .disjLeft .hole (.lit false (p c))
  have expanded0 := MGU.Proof.marked first .hole vp 7 true false (p (.var 0)) (p (.var 1))
    rfl first_mgu (by trivial) (by trivial) (by simp [vp,Path.fill,Source.ids]) hh hv
  have expanded : MGU.Proof premises
      (.block 7 true (p (.var 1)) true (.disj .falsum (.lit false (p c)))) := by
    simpa [substitute,Path.markedInsert,Path.insert,Path.fill,Path.polarity,vp,
      Source.mapAtoms,Atom.subst,p,unary,Term.subst,first,Lifting.bind,c] using expanded0
  have simplified : MGU.Proof premises (.block 7 true (p (.var 1)) true (.lit false (p c))) :=
    .simplify (.inside (.body 7 true (p (.var 1)) true .hole) (.F1_left (.lit false (p c)))) expanded
  have contracted0 := MGU.Proof.contract second .hole .hole 7 true false (p (.var 1)) (p c) rfl second_mgu simplified
  have contracted : MGU.Proof premises (.block 7 true (p c) true .falsum) := by
    simpa [substitute,Source.mapAtoms,Path.markedInsert,Path.insert,Path.fill,Path.polarity,
      Atom.subst,p,unary,Term.subst,second,Lifting.bind,c] using contracted0
  exact .reduce .hole 7 true (p c) contracted

example : ∃ ds, Full.Deduction premises ds ∧ Source.falsum ∈ ds :=
  Full.proof_to_deduction checked_marked_refutation.forget
end MSEL.Thesis.MGUReflection.Examples

-- These two signatures EXPLICITLY display the still-unproved general
-- unification/compactness parameters. Axiom lists alone do not discharge them.
#check MSEL.Thesis.MGUReflection.first_order_refutation
#check MSEL.Thesis.MGUReflection.first_order_deduction
#print axioms MSEL.Thesis.InstanceReflection.derives_schematic
#print axioms MSEL.Thesis.InstanceReflection.instance_refutation_reflects
#print axioms MSEL.Thesis.InstanceReflection.finite_instances_refute
#print axioms MSEL.Thesis.InstanceReflection.model_of_all_instances
#print axioms MSEL.Thesis.MGU.Proof.forget
#print axioms MSEL.Thesis.MGUReflection.derives_schematic
#print axioms MSEL.Thesis.MGUReflection.instance_refutation_reflects
#print axioms MSEL.Thesis.MGUReflection.first_order_refutation
#print axioms MSEL.Thesis.InstanceReflection.Examples.reflected_instantiation_refutes
#print axioms MSEL.Thesis.MGUReflection.Examples.checked_marked_refutation

