import MSEL_MGU_Local_Lifting
namespace MSEL.Thesis.Lifting.Examples
open FirstOrder
abbrev T := Term Unit
abbrev A := Atom Unit Unit
def c : T := .app () []
def p (t : T) : A := ⟨(),[t]⟩
def binding : Nat → T := fun n => if n = 0 then c else .var n

theorem binding_mgu : MostGeneral binding (p (.var 0)) (p c) := by
  constructor
  · simp [Atom.subst, p, binding, Term.subst, c]
  · intro sigma unifies
    have hargs := congrArg Atom.args unifies
    have hc : sigma 0 = c := by simpa [Atom.subst,p,Term.subst,c] using hargs
    refine ⟨sigma, ?_⟩
    funext n
    by_cases he : n = 0
    · subst n
      simpa [compose,binding,Term.subst,c] using hc.symm
    · simp [compose,binding,he,Term.subst]

def premises (x : Source A) : Prop := x = .lit true (p (.var 0)) ∨ x = .lit false (p c)

/-- A genuinely first-order refutation using a PROVED MGU, directly in the
source relation; the universally quantified positive premise is not assumed
as a separately instantiated axiom. -/
theorem first_order_refutes : Full.Proof premises .falsum := by
  have r := Rule.unmarked binding .hole .hole true false (p (.var 0)) (p c) rfl binding_mgu.1
  have hh : Full.Proof premises (.lit true (p (.var 0))) := .given _ (Or.inl rfl)
  have hv : Full.Proof premises (.lit false (p c)) := .given _ (Or.inr rfl)
  exact binary_rule_derivable r hh hv

-- Metadata is part of the state: both the retained ancestor and its body
-- are renamed by the fresh-copy construction.
example : substitute (shift 3) (.block 7 true (p (.var 0)) true (.lit false (p (.var 1)))) =
    .block 7 true (p (.var 3)) true (.lit false (p (.var 4))) := by
  simp [substitute,Source.mapAtoms,Atom.subst,p,Term.subst,shift]

-- Negative-polarity host: insertion uses the required negation adjustment.
example (sigma : Nat → T) :
    substitute sigma ((Path.neg .hole).insert (.lit true (p (.var 0)))) =
      (pathSubst sigma (Path.neg .hole)).insert (.lit true (Atom.subst sigma (p (.var 0)))) :=
  map_insert (Atom.subst sigma) _ _

end MSEL.Thesis.Lifting.Examples
#print axioms MSEL.Thesis.Lifting.source_compose
#print axioms MSEL.Thesis.Lifting.merge_premises
#print axioms MSEL.Thesis.Lifting.standardize_apart
#print axioms MSEL.Thesis.Lifting.unmarked_mgu_lifting
#print axioms MSEL.Thesis.Lifting.marked_mgu_lifting
#print axioms MSEL.Thesis.Lifting.contraction_mgu_lifting
#print axioms MSEL.Thesis.Lifting.Examples.binding_mgu
#print axioms MSEL.Thesis.Lifting.Examples.first_order_refutes
