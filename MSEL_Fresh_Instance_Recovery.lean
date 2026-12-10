import MSEL_Global_Unification
import MSEL_Standardize_Apart
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

/-- Restore the original instantiation after the injective variable shift.
Values below the offset are immaterial to the renamed premise. -/
def recoverShift {Func : Type u} (offset : Nat) (sigma : Nat → Term Func) : Nat → Term Func :=
  fun n => if offset ≤ n then sigma (n-offset) else .var n

theorem recover_shift_composition {Func : Type u} (offset : Nat) (sigma : Nat → Term Func) :
    compose (recoverShift offset sigma) (shift offset) = sigma := by
  funext n
  simp [compose,shift,Term.subst,recoverShift]

theorem recover_shift_state {Func : Type u} {Pred : Type v} (offset : Nat)
    (sigma : Nat → Term Func) (x : Source (Atom Func Pred)) :
    substitute (recoverShift offset sigma) (substitute (shift offset) x) = substitute sigma x := by
  rw [source_compose, recover_shift_composition]

/-- A fresh, derivable visitor retains EXACTLY its chosen old instance.
Both the new premise and its recovering substitution are constructed. -/
theorem fresh_instance_copy {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {visitor : Source (Atom Func Pred)}
    (h : Full.Proof Γ visitor) (host : Source (Atom Func Pred)) (sigma : Nat → Term Func) :
    ∃ fresh tau, Full.Proof Γ fresh ∧ Apart fresh host ∧
      substitute tau fresh = substitute sigma visitor ∧ fresh.ids = visitor.ids := by
  let offset := bound (Variables.source host) + 1
  refine ⟨substitute (shift offset) visitor,recoverShift offset sigma,
    fresh_copy_derivable h _,shift_apart visitor host,recover_shift_state offset sigma visitor,?_⟩
  exact source_map_ids _ visitor

end MSEL.Thesis.Lifting
