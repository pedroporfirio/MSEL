import MSEL_FirstOrder_Soundness

/-!
# Examples of the intended first-order MSEL soundness interface

`P(f(c))` and `¬P(f(x))` are complementary after x := c.
The example exercises the syntactic substitution and the resulting
soundness theorem with host and visitor both equal to the hole context.
-/

namespace MSEL.FirstOrder.Examples

inductive FunSym where
  | c
  | f
  deriving Repr

inductive PredSym where
  | p
  deriving Repr

def theta : Nat → Term FunSym := fun _ => .app .c []

def aHost : Atom FunSym PredSym :=
  ⟨.p, [.app .f [.app .c []]]⟩

def aVisitor : Atom FunSym PredSym :=
  ⟨.p, [.app .f [.var 0]]⟩

private theorem unifier_example :
    Atom.subst theta aHost = Atom.subst theta aVisitor := by
  simp [theta, aHost, aVisitor, Atom.subst, Term.subst]

/-- The unmarked MSEL inference closes the two unit premises. -/
example (ρ : Atom FunSym PredSym → Prop)
    (hp : Formula.eval ρ
      (Formula.mapAtoms (Atom.subst theta)
        ((Context.hole : Context (Atom FunSym PredSym)).fill (.lit true aHost))))
    (hn : Formula.eval ρ
      (Formula.mapAtoms (Atom.subst theta)
        ((Context.hole : Context (Atom FunSym PredSym)).fill (.lit false aVisitor)))) :
    False := by
  have h := soundness_after_term_unification
    theta ρ Context.hole Context.hole true aHost aVisitor
    unifier_example hp hn
  exact h

end MSEL.FirstOrder.Examples
