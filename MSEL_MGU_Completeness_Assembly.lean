import MSEL_MGU_Refutation_Reflection
import MSEL_Term_Model_Instance_Bridge
namespace MSEL.Thesis.MGUReflection
universe u v
open FirstOrder Reflection Lifting InstanceReflection

theorem finite_instances_refute {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred) (Γ : Source (Atom Func Pred) → Prop)
    (Fs : List (ScopedFormula (Atom Func Pred)))
    (inputs : ∀ f, f ∈ Fs → Instances Γ f)
    (unmarked : ∀ f, f ∈ Fs → ScopedFormula.ids f = [])
    (unsat : ¬ ∃ rho, ∀ f, f ∈ Fs → ScopedFormula.eval rho f) : MGU.Proof Γ .falsum := by
  have ground := Clausal.finite_ground_complete Fs unmarked unsat
  exact instance_refutation_reflects existence Γ (target_map_premises ground inputs)

/-- All MSEL-specific lifting and scope obligations are proved. The explicit
parameters are the two remaining GENERAL classical theorems; no MSEL
correspondence or completeness hypothesis occurs in either parameter. -/
theorem first_order_refutation {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred)
    (compactness : PropositionalCompactness (Atom Func Pred))
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) : MGU.Proof Γ .falsum := by
  obtain ⟨Fs,inputs,unsat⟩ := compactness (Instances Γ) (all_instances_unsatisfiable Γ nnf noModel)
  apply finite_instances_refute existence Γ Fs inputs _ unsat
  intro f hf
  obtain ⟨schema,sigma,hp,rfl⟩ := inputs f hf
  have hm := input_unmarked (nnf (embed schema) hp)
  rw [embed_nnf] at hm
  simpa only [ScopedFO.subst,ScopedFormula.ids_mapAtoms] using hm

theorem first_order_deduction {Func : Type u} {Pred : Type v}
    (existence : MGU.Existence Func Pred)
    (compactness : PropositionalCompactness (Atom Func Pred))
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    ∃ ds, Full.Deduction Γ ds ∧ Source.falsum ∈ ds :=
  Full.proof_to_deduction (first_order_refutation existence compactness Γ nnf noModel).forget

end MSEL.Thesis.MGUReflection
