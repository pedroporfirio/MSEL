import MSEL_Classical_Compactness
import MSEL_Classical_MGU_Existence

/-! Closed refutational completeness after the classical preparation phase.
Both general classical inputs are supplied: Mathlib compactness and the
classical unification existence theorem in the project's term representation.
No MSEL correspondence, completeness, MGU existence or compactness hypothesis
is left as an external argument. -/
namespace MSEL.Completeness
universe u v w
open FirstOrder Thesis Thesis.Reflection

theorem first_order_refutation {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    Thesis.MGU.Proof Γ .falsum :=
  ClassicalReuse.first_order_refutation (ClassicalUnification.atom_mgu_existence Func Pred) Γ nnf noModel

theorem first_order_deduction {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    ∃ ds, Thesis.Full.Deduction Γ ds ∧ Source.falsum ∈ ds :=
  Thesis.Full.proof_to_deduction (first_order_refutation Γ nnf noModel).forget

/-- Standard semantic unsatisfiability over nonempty domains. The theorem is
universe-polymorphic; domain universes can be lifted with the signature. -/
def Unsatisfiable {Func : Type u} {Pred : Type v} (Γ : Source (Atom Func Pred) → Prop) : Prop :=
  ∀ D : Type u, Nonempty D → ¬ ∃ I : Interpretation Func Pred D,
    ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase

theorem refutation_excludes_model {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D] (Γ : Source (Atom Func Pred) → Prop) (h : Thesis.MGU.Proof Γ .falsum) :
    ¬ ∃ I : Interpretation Func Pred D,
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase :=
  Thesis.Full.refutation_excludes_model Γ h.forget

/-- Soundness and refutational completeness of the original source rules
with certified MGUs, for universally closed, initially unmarked NNF inputs. -/
theorem refutable_iff_unsatisfiable {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x) :
    Thesis.MGU.Proof Γ .falsum ↔ Unsatisfiable Γ := by
  constructor
  · intro proof D inhabited
    exact @refutation_excludes_model Func Pred D inhabited Γ proof
  · intro noModel
    exact first_order_refutation Γ nnf (noModel (Term Func) ⟨.var 0⟩)

end MSEL.Completeness

