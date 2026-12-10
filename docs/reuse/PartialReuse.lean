import MSEL_Completeness

/-! Small checked interfaces for readers of Appendices B and C.
Run: lake env lean docs/reuse/PartialReuse.lean
These examples add no axiom and change no mathematical module. -/
namespace MSEL.BookExamples
open FirstOrder Thesis Thesis.Reflection
universe u v w

-- Reuse the classical MGU theorem with arbitrary symbol types.
example (Func : Type u) (Pred : Type v) : Thesis.MGU.Existence Func Pred :=
  ClassicalUnification.atom_mgu_existence Func Pred

-- Reuse soundness without importing an assumption of correspondence.
example {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (premisesTrue : ∀ x, Γ x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase)
    (proof : Full.Proof Γ y) :
    ∀ σ, RawFormula.eval (Atom.eval I σ) y.erase :=
  Full.proof_sound I premisesTrue proof

-- Reuse the complete source-to-target simulation.
example {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (proof : Full.Proof Γ y) :
    ScopedFOPlus.Derives (Premises Γ) (y.nnf true) :=
  Full.proof_simulation proof

-- The sole input restriction is explicit; no MGU-existence or compactness
-- hypothesis is passed to the final theorem.
example {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop)
    (prepared : ∀ x, Γ x → InputNNF x) :
    Thesis.MGU.Proof Γ .falsum ↔ Completeness.Unsatisfiable Γ :=
  Completeness.refutable_iff_unsatisfiable Γ prepared

#check MSEL.soundness_nnf
#check MSEL.Clausal.projection_semantics
#check MSEL.Thesis.Full.proof_simulation
#check MSEL.Completeness.first_order_deduction
#print axioms MSEL.Thesis.Full.proof_sound
#print axioms MSEL.Completeness.refutable_iff_unsatisfiable
end MSEL.BookExamples
