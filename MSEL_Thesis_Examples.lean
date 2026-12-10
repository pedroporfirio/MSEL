import MSEL_Thesis_Target_Gap

namespace MSEL.Thesis.Examples
open FirstOrder
abbrev A := Atom Unit Unit
def a : A := ⟨(), []⟩
def identity : Nat → Term Unit := Term.var

-- The negative host retains its written positive literal. Translation turns
-- the DISJUNCTIVE source block into a negative ancestor conjoined with body.
example : ((Path.neg Path.hole : Path A).markedInsert 7 true a
    (.lit true a)).erase =
    .neg (.disj (.lit true a) (.neg (.lit true a))) := rfl

example : ((Path.neg Path.hole : Path A).markedInsert 7 true a
    (.lit true a)).nnf true = .mark 7 false a (.lit true a) := rfl

-- A negative-context reduction produces ¬(¬⊥) in SOURCE, not ¬⊥.
example : ((Path.neg Path.hole : Path A).insert .falsum).erase =
    .neg (.neg .falsum) := rfl

-- Selected contraction under a negation in the recorded continuation.
example : Rule
    [((Path.hole : Path A).markedInsert 7 true a
      (.neg (.lit true a)))]
    (substitute identity ((Path.hole : Path A).markedInsert 7 true a
      ((Path.neg Path.hole).insert .falsum))) :=
  Rule.contract identity .hole (.neg .hole) 7 true true a a rfl rfl

-- Real source proof with an adjusted marked expansion followed by discharge.
def negativePremises (x : Source A) : Prop :=
  x = .neg (.lit true a) ∨ x = .lit true a

theorem negative_expansion : Proof negativePremises
    (substitute identity ((Path.neg Path.hole : Path A).markedInsert 7 true a
      ((Path.hole : Path A).insert .falsum))) := by
  apply Proof.step (Rule.marked identity (.neg .hole) .hole 7
    true true a a rfl rfl (by trivial) (by trivial) (by simp [Source.ids, Path.fill]))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .given _ (Or.inl rfl)
  · exact .given _ (Or.inr rfl)

theorem negative_expansion_simulates :
    ScopedFO.Derives (Premises negativePremises)
      ((substitute identity ((Path.neg Path.hole : Path A).markedInsert 7 true a
        ((Path.hole : Path A).insert .falsum))).nnf true) :=
  proof_simulation negative_expansion

theorem negative_refutation : Proof negativePremises
    ((Path.neg Path.hole : Path A).insert .falsum) := by
  apply Proof.step (Rule.reduce (.neg .hole) 7 true a)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  exact negative_expansion

theorem negative_refutation_simulates :
    ScopedFO.Derives (Premises negativePremises) .falsum :=
  proof_simulation negative_refutation

-- The selected ancestor is inside another ancestor's continuation.
example : Rule
    [((Path.body 3 false a true (.neg .hole) : Path A).markedInsert
      7 true a (.lit true a))]
    (substitute identity
      ((Path.body 3 false a true (.neg .hole) : Path A).markedInsert
        7 true a ((Path.hole : Path A).insert .falsum))) :=
  Rule.contract identity (.body 3 false a true (.neg .hole)) .hole
    7 true true a a rfl rfl

-- Distinct first-order atoms, unified by x := c, in a negative host.
def variableAtom : A := ⟨(), [.var 0]⟩
def constantAtom : A := ⟨(), [.app () []]⟩
def theta : Nat → Term Unit := fun _ => .app () []

example : Rule
    [Source.neg (.lit true variableAtom), Source.lit true constantAtom]
    (substitute theta ((Path.neg Path.hole : Path A).markedInsert 9 true
      variableAtom ((Path.hole : Path A).insert .falsum))) := by
  apply Rule.marked theta (.neg .hole) .hole 9 true true variableAtom constantAtom
  · rfl
  · simp [theta, variableAtom, constantAtom, Atom.subst, Term.subst]
  · trivial
  · trivial
  · simp [Source.ids, Path.fill]

end MSEL.Thesis.Examples


