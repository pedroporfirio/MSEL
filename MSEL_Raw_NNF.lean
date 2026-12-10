import MSEL_FirstOrder_Semantics

/-!
MSEL: from general Boolean syntax to negation normal form.

This is a semantic bridge toward Theorem 6.1, NOT yet the full operational
correspondence theorem. Original syntax is represented by RawFormula,
including negation and implication. `nnf` tracks the effective sign under
negation and implication. The soundness theorem transports the already
formalized NNF inference back to the meaning of the original premises.

The shape hypotheses explicitly identify the selected occurrences in NNF.
Proving that the complete original marked [//] operation is transported
by NNF, including its occurrence annotations, is future work.
-/

namespace MSEL

universe u v w

inductive RawFormula (A : Type u) where
  | lit : Bool → A → RawFormula A
  | falsum : RawFormula A
  | verum : RawFormula A
  | conj : RawFormula A → RawFormula A → RawFormula A
  | disj : RawFormula A → RawFormula A → RawFormula A
  | neg : RawFormula A → RawFormula A
  | impl : RawFormula A → RawFormula A → RawFormula A
  deriving Repr

namespace RawFormula

/-- Ordinary classical first-order propositional connectives over atoms. -/
def eval {A : Type u} (ρ : A → Prop) : RawFormula A → Prop
  | .lit sign a => Formula.litTruth ρ sign a
  | .falsum => False
  | .verum => True
  | .conj p q => eval ρ p ∧ eval ρ q
  | .disj p q => eval ρ p ∨ eval ρ q
  | .neg p => ¬ eval ρ p
  | .impl p q => eval ρ p → eval ρ q

/-- `nnf f true` represents f; `nnf f false` represents ¬f. The function
    keeps one literal occurrence for each original literal occurrence. -/
def nnf {A : Type u} : RawFormula A → Bool → Formula A
  | .lit sign a, pol => .lit (if pol then sign else !sign) a
  | .falsum, pol => if pol then .falsum else .verum
  | .verum, pol => if pol then .verum else .falsum
  | .conj p q, pol =>
      if pol then .conj (nnf p true) (nnf q true)
      else .disj (nnf p false) (nnf q false)
  | .disj p q, pol =>
      if pol then .disj (nnf p true) (nnf q true)
      else .conj (nnf p false) (nnf q false)
  | .neg p, pol => nnf p (!pol)
  | .impl p q, pol =>
      if pol then .disj (nnf p false) (nnf q true)
      else .conj (nnf p true) (nnf q false)

/-- Complementing the effective sign complements the value of a literal. -/
theorem lit_complement {A : Type u} (ρ : A → Prop)
    (sign : Bool) (a : A) :
    Formula.litTruth ρ (!sign) a ↔ ¬ Formula.litTruth ρ sign a := by
  classical
  cases sign <;> simp [Formula.litTruth]

/-- Semantic correctness of both polarities of the NNF transformation.
    The two assertions are proved simultaneously by structural induction. -/
theorem nnf_correct {A : Type u} (ρ : A → Prop) (f : RawFormula A) :
    (Formula.eval ρ (nnf f true) ↔ eval ρ f) ∧
    (Formula.eval ρ (nnf f false) ↔ ¬ eval ρ f) := by
  classical
  induction f with
  | lit sign a =>
      constructor
      · rfl
      · exact lit_complement ρ sign a
  | falsum =>
      constructor <;> simp [nnf, eval, Formula.eval]
  | verum =>
      constructor <;> simp [nnf, eval, Formula.eval]
  | conj p q ihp ihq =>
      constructor
      · simp [nnf, eval, Formula.eval, ihp.1, ihq.1]
      · by_cases hp : eval ρ p
        · simp [nnf, eval, Formula.eval, ihp.2, ihq.2, hp]
        · simp [nnf, eval, Formula.eval, ihp.2, ihq.2, hp]
  | disj p q ihp ihq =>
      constructor
      · simp [nnf, eval, Formula.eval, ihp.1, ihq.1]
      · simp [nnf, eval, Formula.eval, ihp.2, ihq.2]
  | neg p ih =>
      constructor
      · simpa [nnf, eval] using ih.2
      · by_cases hp : eval ρ p
        · simpa [nnf, eval, ih.1, hp]
        · simpa [nnf, eval, ih.1, hp]
  | impl p q ihp ihq =>
      constructor
      · by_cases hp : eval ρ p
        · simp [nnf, eval, Formula.eval, ihp.2, ihq.1, hp]
        · simp [nnf, eval, Formula.eval, ihp.2, ihq.1, hp]
      · by_cases hp : eval ρ p
        · simp [nnf, eval, Formula.eval, ihp.1, ihq.2, hp]
        · simp [nnf, eval, Formula.eval, ihp.1, ihq.2, hp]

/-- Positive NNF has the same truth value as the source formula. -/
theorem nnf_equivalent {A : Type u} (ρ : A → Prop) (f : RawFormula A) :
    Formula.eval ρ (nnf f true) ↔ eval ρ f :=
  (nnf_correct ρ f).1

end RawFormula

/-- Soundness from source formulas in the original syntax, provided that
    their NNF images have the selected host and visitor occurrence shapes.
    This checks semantic transport, not the syntactic identity of [//]. -/
theorem soundness_raw_via_nnf {A : Type u} (ρ : A → Prop)
    (rawHost rawVisitor : RawFormula A)
    (host visitor : Context A) (sign : Bool) (a : A)
    (hHostShape : RawFormula.nnf rawHost true = host.fill (.lit sign a))
    (hVisitorShape : RawFormula.nnf rawVisitor true =
      visitor.fill (.lit (!sign) a))
    (hh : RawFormula.eval ρ rawHost)
    (hv : RawFormula.eval ρ rawVisitor) :
    Formula.eval ρ (eliminate host visitor) := by
  apply soundness_nnf ρ host visitor sign a
  · rw [← hHostShape]
    exact (RawFormula.nnf_equivalent ρ rawHost).2 hh
  · rw [← hVisitorShape]
    exact (RawFormula.nnf_equivalent ρ rawVisitor).2 hv

/-- First-order version: original source formulas have universally true
    semantics, and a uniform substitution unifies the selected atoms. -/
theorem soundness_raw_first_order
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : FirstOrder.Interpretation Func Pred D)
    (θ : Nat → FirstOrder.Term Func)
    (rawHost rawVisitor : RawFormula (FirstOrder.Atom Func Pred))
    (host visitor : Context (FirstOrder.Atom Func Pred))
    (sign : Bool)
    (a b : FirstOrder.Atom Func Pred)
    (hUnifier : FirstOrder.Atom.subst θ a = FirstOrder.Atom.subst θ b)
    (hHostShape : RawFormula.nnf rawHost true = host.fill (.lit sign a))
    (hVisitorShape : RawFormula.nnf rawVisitor true =
      visitor.fill (.lit (!sign) b))
    (hh : ∀ σ : Nat → D,
      RawFormula.eval (FirstOrder.Atom.eval I σ) rawHost)
    (hv : ∀ σ : Nat → D,
      RawFormula.eval (FirstOrder.Atom.eval I σ) rawVisitor) :
    FirstOrder.UniversallyTrue I
      (Formula.mapAtoms (FirstOrder.Atom.subst θ) (eliminate host visitor)) := by
  apply FirstOrder.soundness_unmarked_universally_closed I θ
    host visitor sign a b hUnifier
  · intro σ
    rw [← hHostShape]
    exact (RawFormula.nnf_equivalent (FirstOrder.Atom.eval I σ) rawHost).2 (hh σ)
  · intro σ
    rw [← hVisitorShape]
    exact (RawFormula.nnf_equivalent (FirstOrder.Atom.eval I σ) rawVisitor).2 (hv σ)

end MSEL
