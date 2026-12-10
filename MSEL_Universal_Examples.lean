import MSEL_FirstOrder_Semantics

/-!
# First-order example of the universally closed MSEL soundness theorem

The universally closed premises `P(x) ∨ Q(x)` and `¬P(c) ∨ R(c)`
imply `Q(c) ∨ R(c)`. The proof invokes the MSEL theorem and then
normalizes its unsimplified syntactic result.
-/

namespace MSEL.FirstOrder.UniversalExamples

inductive FunSym where
  | c
  deriving Repr

inductive PredSym where
  | p | q | r
  deriving Repr

abbrev FAtom := Atom FunSym PredSym

def c : Term FunSym := .app .c []
def px : FAtom := ⟨.p, [.var 0]⟩
def pc : FAtom := ⟨.p, [c]⟩
def qx : FAtom := ⟨.q, [.var 0]⟩
def qc : FAtom := ⟨.q, [c]⟩
def rc : FAtom := ⟨.r, [c]⟩

def θ : Nat → Term FunSym := fun _ => c

def H : Context FAtom := .disjLeft .hole (.lit true qx)
def V : Context FAtom := .disjLeft .hole (.lit true rc)

private theorem unifier_example :
    Atom.subst θ px = Atom.subst θ pc := by
  simp [θ, px, pc, c, Atom.subst, Term.subst]

/-- The unmarked MSEL step is sound from original universal premises. -/
theorem from_original_universal_premises
    {D : Type} (I : Interpretation FunSym PredSym D)
    (hHost : UniversallyTrue I (H.fill (.lit true px)))
    (hVisitor : UniversallyTrue I (V.fill (.lit false pc))) :
    UniversallyTrue I
      (Formula.mapAtoms (Atom.subst θ) (eliminate H V)) := by
  exact soundness_unmarked_universally_closed I θ H V true px pc
    unifier_example hHost hVisitor

/-- The familiar clause `Q(c) ∨ R(c)` is a Boolean simplification of
    the unmarked MSEL output `(⊥ ∨ R(c)) ∨ Q(c)`. -/
theorem simplified_resolvent
    {D : Type} (I : Interpretation FunSym PredSym D)
    (hHost : UniversallyTrue I (H.fill (.lit true px)))
    (hVisitor : UniversallyTrue I (V.fill (.lit false pc))) :
    UniversallyTrue I (.disj (.lit true qc) (.lit true rc)) := by
  intro σ
  have h := from_original_universal_premises I hHost hVisitor σ
  have hNormalized : Atom.eval I σ rc ∨ Atom.eval I σ qc := by
    simpa [H, V, eliminate, Context.fill, Formula.mapAtoms,
      Formula.eval, Formula.litTruth, θ, qx, qc, rc, c,
      Atom.subst, Term.subst] using h
  rcases hNormalized with hr | hq
  · exact Or.inr hr
  · exact Or.inl hq

end MSEL.FirstOrder.UniversalExamples
