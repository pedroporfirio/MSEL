import MSEL_Unification_Prefixes
import MSEL_Fresh_Instance_Recovery
import MSEL_Variable_Binding_MGU
namespace MSEL.Thesis.Lifting.GlobalExamples
open FirstOrder
abbrev A := Atom Unit Unit
abbrev T := Term Unit
def c : T := .app () []
def p (t : T) : A := unary () t
def first : Nat → T := bind 0 (.var 1)
def second : Nat → T := bind 1 c

theorem first_mgu : MostGeneral first (p (.var 0)) (p (.var 1)) :=
  binding_most_general () 0 (.var 1) (by simp [Variables.term])
theorem second_mgu : MostGeneral second (p (.var 1)) (p c) :=
  binding_most_general () 1 c (by simp [Variables.term,c])

def equations : Equations Unit Unit := [(p (.var 0),p (.var 1)),(p (.var 1),p c)]

theorem two_step_run : UnificationRun equations (compose second first) := by
  have one : UnificationRun [(p (.var 1),p c)] second := by
    simpa only [compose_identity_left] using
      (UnificationRun.cons (rest := []) second_mgu UnificationRun.nil)
  have tail : UnificationRun (mapEquations first [(p (.var 1),p c)]) second := by
    simpa [mapEquations,Atom.subst,p,unary,Term.subst,first,bind,c] using one
  exact UnificationRun.cons first_mgu tail

def state : Source A :=
  .block 7 true (p (.var 0)) true (.conj (.lit false (p (.var 1))) (.lit true (p (.var 2))))

-- Both the ancestor and the continuation follow the SAME accumulated
-- substitution; the unrelated variable 2 is retained.
example : substitute (compose second first) state =
    .block 7 true (p c) true (.conj (.lit false (p c)) (.lit true (p (.var 2)))) := by
  simp [substitute,Source.mapAtoms,Atom.subst,p,unary,compose,first,second,bind,Term.subst,c,state]

-- A full source refutation requiring two successive MGUs and a retained
-- marked ancestor. No standalone instantiation rule is used.
def host : Source A := .lit true (p (.var 0))
def visitor : Source A := .disj (.lit false (p (.var 1))) (.lit false (p c))
def premises (x : Source A) : Prop := x = host ∨ x = visitor

theorem marked_first_order_refutation : Full.Proof premises .falsum := by
  have hh : Full.Proof premises host := .given _ (Or.inl rfl)
  have hv : Full.Proof premises visitor := .given _ (Or.inr rfl)
  let vp : Path A := .disjLeft .hole (.lit false (p c))
  have r := Rule.marked first .hole vp 7 true false (p (.var 0)) (p (.var 1))
    rfl first_mgu.1 (by trivial) (by trivial) (by simp [vp,Path.fill,Source.ids])
  have expanded0 := binary_rule_derivable r hh hv
  have expanded : Full.Proof premises
      (.block 7 true (p (.var 1)) true (.disj .falsum (.lit false (p c)))) := by
    simpa [substitute,Path.markedInsert,Path.insert,Path.fill,Path.polarity,vp,
      Source.mapAtoms,Atom.subst,p,unary,Term.subst,first,bind,c] using expanded0
  have simplification := Simplifies.inside (.body 7 true (p (.var 1)) true .hole)
    (ConstantRule.F1_left (.lit false (p c)))
  have simplified : Full.Proof premises (.block 7 true (p (.var 1)) true (.lit false (p c))) :=
    Full.Proof.step (Full.Step.simplify simplification) (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact expanded)
  have contracted0 := contraction_instance_derivable .hole .hole 7 true false
    (p (.var 1)) (p c) second rfl second_mgu.1 simplified
  have contracted : Full.Proof premises (.block 7 true (p c) true .falsum) := by
    simpa [pathSubst,Path.mapAtoms,Path.markedInsert,Path.insert,Path.fill,Path.polarity,
      Atom.subst,p,unary,Term.subst,second,bind,c] using contracted0
  exact Full.Proof.step (Full.Step.inference (Rule.reduce .hole 7 true (p c))) (by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact contracted)

theorem marked_first_order_deduction :
    ∃ ds, Full.Deduction premises ds ∧ Source.falsum ∈ ds :=
  Full.proof_to_deduction marked_first_order_refutation

end MSEL.Thesis.Lifting.GlobalExamples
#print axioms MSEL.Thesis.Lifting.unification_run_most_general
#print axioms MSEL.Thesis.Lifting.unification_run_state_factorization
#print axioms MSEL.Thesis.Lifting.recover_shift_state
#print axioms MSEL.Thesis.Lifting.fresh_instance_copy
#print axioms MSEL.Thesis.Lifting.binding_most_general
#print axioms MSEL.Thesis.Lifting.GlobalExamples.two_step_run
#print axioms MSEL.Thesis.Lifting.GlobalExamples.marked_first_order_refutation
#print axioms MSEL.Thesis.Lifting.GlobalExamples.marked_first_order_deduction

#print axioms MSEL.Thesis.Lifting.unification_run_append
#print axioms MSEL.Thesis.Lifting.prefix_residual_compatibility

