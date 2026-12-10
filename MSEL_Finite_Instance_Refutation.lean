import MSEL_Instance_Refutation_Reflection
import MSEL_Source_Complete_Deduction
namespace MSEL.Thesis.InstanceReflection
universe u v
open FirstOrder Reflection Lifting

theorem target_map_premises {Func : Type u} {Pred : Type v}
    {B C : ScopedFormula (Atom Func Pred) → Prop} {f}
    (h : ScopedFOPlus.Derives B f) (premises : ∀ x, B x → C x) : ScopedFOPlus.Derives C f := by
  induction h with
  | given f hf => exact .given f (premises f hf)
  | instantiate theta f h ih => exact .instantiate theta f ih
  | unmarked theta c d s a b unifies hh hv ihh ihv => exact .unmarked theta c d s a b unifies ihh ihv
  | marked theta id c d s a b unifies fresh hh hv ihh ihv => exact .marked theta id c d s a b unifies fresh ihh ihv
  | contract theta c d id s a b unifies h ih => exact .contract theta c d id s a b unifies ih
  | reduce c id s a h ih => exact .reduce c id s a ih
  | simplify r h ih => exact .simplify r ih

/-- Finite unsatisfiable instances suffice for refutation in the existing
source calculus. This proves the global MSEL transfer without assuming it.
The current source relation allows any unifier, so this does not assert
MGU-restricted completeness. No compactness/Herbrand hypothesis is hidden. -/
theorem finite_instances_refute {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop)
    (Fs : List (ScopedFormula (Atom Func Pred)))
    (inputs : ∀ f, f ∈ Fs → Instances Γ f)
    (unmarked : ∀ f, f ∈ Fs → ScopedFormula.ids f = [])
    (unsat : ¬ ∃ rho, ∀ f, f ∈ Fs → ScopedFormula.eval rho f) : Full.Proof Γ .falsum := by
  have ground := Clausal.finite_ground_complete Fs unmarked unsat
  exact instance_refutation_reflects Γ (target_map_premises ground inputs)

theorem finite_instances_deduction {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop)
    (Fs : List (ScopedFormula (Atom Func Pred)))
    (inputs : ∀ f, f ∈ Fs → Instances Γ f)
    (unmarked : ∀ f, f ∈ Fs → ScopedFormula.ids f = [])
    (unsat : ¬ ∃ rho, ∀ f, f ∈ Fs → ScopedFormula.eval rho f) :
    ∃ ds, Full.Deduction Γ ds ∧ Source.falsum ∈ ds :=
  Full.proof_to_deduction (finite_instances_refute Γ Fs inputs unmarked unsat)

end MSEL.Thesis.InstanceReflection
