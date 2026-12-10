import MSEL_Original_Completeness

/-! Proof trees yield finite deductions in Definition 4.7's sequence form.
No new inference constructor or semantic entailment rule is introduced. -/
namespace MSEL.Thesis.Full
universe u v
open FirstOrder

theorem deduction_append {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {xs ys}
    (hx : Deduction Γ xs) (hy : Deduction Γ ys) : Deduction Γ (xs ++ ys) := by
  induction hy with
  | nil => simpa using hx
  | premise h x hg ih =>
      simpa only [List.append_assoc] using Deduction.premise ih x hg
  | step h r earlier ih =>
      apply List.append_assoc xs _ _ ▸ Deduction.step ih r
      intro x hm
      rcases earlier x hm with hg | he
      · exact Or.inl hg
      · exact Or.inr (List.mem_append_right _ he)

theorem assemble_deductions {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} (xs : List (Source (Atom Func Pred)))
    (h : ∀ x, x ∈ xs → ∃ ds, Deduction Γ ds ∧ x ∈ ds) :
    ∃ ds, Deduction Γ ds ∧ ∀ x, x ∈ xs → x ∈ ds := by
  induction xs with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons x xs ih =>
      obtain ⟨left,hl,hxl⟩ := h x (by simp)
      obtain ⟨right,hr,hxs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨left ++ right, deduction_append hl hr, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_append_left _ hxl
      · exact List.mem_append_right _ (hxs y hy)

theorem proof_to_deduction {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x} (h : Proof Γ x) :
    ∃ ds, Deduction Γ ds ∧ x ∈ ds := by
  induction h with
  | given x hx => exact ⟨[x], .premise .nil x hx, by simp⟩
  | @step xs y r hp ih =>
      obtain ⟨ds,hd,earlier⟩ := assemble_deductions xs ih
      exact ⟨ds ++ [y], .step hd r (fun x hx => Or.inr (earlier x hx)), by simp⟩
end MSEL.Thesis.Full

namespace MSEL.Thesis.Reflection
universe u v
open FirstOrder

theorem finite_original_nnf_deduction {Func : Type u} {Pred : Type v}
    (xs : List (Source (Atom Func Pred)))
    (nnf : ∀ x, x ∈ xs → InputNNF x)
    (unsat : ¬ ∃ ρ, ∀ x, x ∈ xs → RawFormula.eval ρ x.erase) :
    ∃ ds, Full.Deduction (fun x => x ∈ xs) ds ∧ Source.falsum ∈ ds :=
  Full.proof_to_deduction (finite_original_nnf_complete xs nnf unsat)
end MSEL.Thesis.Reflection
#print axioms MSEL.Thesis.Reflection.finite_original_nnf_deduction
