import MSEL_Original_Completeness
import MSEL_Completeness_Audit
namespace MSEL.Thesis.Reflection
open FirstOrder Clausal

-- Repeated literals are tested through the original source relation.
open MSEL.Clausal.Examples in
example : Full.Proof (Inputs (fun f => f ∈ repeated)) .falsum := by
  apply finite_ground_complete repeated
  · intro f hf
    simp [repeated] at hf
    rcases hf with rfl | rfl <;> rfl
  · rintro ⟨ρ,hρ⟩
    have hp := hρ (.disj (.lit true p) (.lit true p)) (by simp [repeated])
    have hn := hρ (.disj (.lit false p) (.lit false p)) (by simp [repeated])
    change ρ p ∨ ρ p at hp
    change (¬ρ p) ∨ (¬ρ p) at hn
    exact (hn.elim id id) (hp.elim id id)

open MSEL.Clausal.Examples in
def sourceRepeated : List (Source (Atom Unit Bool)) :=
  [.disj (.lit true p) (.lit true p), .disj (.lit false p) (.lit false p)]

open MSEL.Clausal.Examples in
theorem source_repeated_refutes : Full.Proof (fun x => x ∈ sourceRepeated) .falsum := by
  apply finite_original_nnf_complete sourceRepeated
  · intro x hx
    simp [sourceRepeated] at hx
    rcases hx with rfl | rfl
    · exact .disj (.lit _ _) (.lit _ _)
    · exact .disj (.lit _ _) (.lit _ _)
  · rintro ⟨ρ,hρ⟩
    have hp := hρ (.disj (.lit true p) (.lit true p)) (by simp [sourceRepeated])
    have hn := hρ (.disj (.lit false p) (.lit false p)) (by simp [sourceRepeated])
    change ρ p ∨ ρ p at hp
    change (¬ρ p) ∨ (¬ρ p) at hn
    exact (hn.elim id id) (hp.elim id id)
end MSEL.Thesis.Reflection
#print axioms MSEL.Thesis.Reflection.SourceDerives.marked
#print axioms MSEL.Thesis.Reflection.SourceDerives.contract
#print axioms MSEL.Thesis.Reflection.connection_transfer
#print axioms MSEL.Thesis.Reflection.finite_ground_complete
#print axioms MSEL.Thesis.Reflection.finite_original_nnf_complete

#print axioms MSEL.Thesis.Reflection.source_repeated_refutes

