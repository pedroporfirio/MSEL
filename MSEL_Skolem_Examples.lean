import MSEL_Skolem_Bridge

namespace MSEL.Skolem.Examples
open FirstOrder Thesis

def variableAtom : Atom Unit Unit := ⟨(), [.var 0]⟩
def matrix : Matrix 0 Unit Unit where
  body := .lit true variableAtom
  bounded := by
    intro i hi
    simp [Variables.source, Variables.atom, Variables.term, variableAtom] at hi
    subst i
    exact Nat.le_refl 0

def oldPremises (x : Source (Atom Unit Unit)) := x = .lit false variableAtom
def constantAtom : Atom (Sum Unit Unit) Unit := ⟨(), [.app (.inr ()) []]⟩
def embeddedVariable : Atom (Sum Unit Unit) Unit := ⟨(), [.var 0]⟩
def theta : Nat → Term (Sum Unit Unit) := fun _ => .app (.inr ()) []

theorem prepared_is_constant : prepared matrix = .lit true constantAtom := by
  simp [prepared, matrix, embed, embedAtom, embedTerm, substitute, Source.mapAtoms,
    variableAtom, constantAtom, Atom.subst, Term.subst, substitution, skolemTerm]

/-- Actual MSEL refutation: P(c) from the prepared existential, and ¬P(x)
from the old universally closed base. It is transported back to ∃x P(x).
The old signature and the fresh constant are disjoint constructors. -/
theorem prepared_refutation : Thesis.Full.Proof (PreparedTheory oldPremises matrix) .falsum := by
  apply Thesis.Full.Proof.step (.inference (Rule.unmarked theta .hole .hole
    true false constantAtom embeddedVariable rfl
    (by simp [theta, constantAtom, embeddedVariable, Atom.subst, Term.subst])))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · apply Thesis.Full.Proof.given
    exact Or.inr prepared_is_constant.symm
  · apply Thesis.Full.Proof.given
    left
    refine ⟨.lit false variableAtom, rfl, ?_⟩
    simp [embed, embedAtom, embedTerm, Source.mapAtoms, variableAtom, embeddedVariable, Path.fill]

theorem original_quantified_refutation {D : Type} [Nonempty D] :
    ¬ ∃ I : Interpretation Unit Unit D,
      (∀ x, oldPremises x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase) ∧
      (∀ τ : Fin 0 → D, ∃ d,
        RawFormula.eval (Atom.eval I (environment τ d)) matrix.body.erase) :=
  refutation_excludes_original_model oldPremises matrix prepared_refutation

-- The Skolem term for two universal parameters uses both, in order.
example : (skolemTerm (Func := Unit) 2) =
    .app (.inr ()) [.var 0, .var 1] := rfl

-- Reusing the library works directly for dependent witness types as well.
example {X : Type} {Y : X → Type} (P : ∀ x, Y x → Prop)
    (h : ∀ x, ∃ y, P x y) : ∃ f : ∀ x, Y x, ∀ x, P x (f x) :=
  Classical.skolem.mp h

end MSEL.Skolem.Examples
