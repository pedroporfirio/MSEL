import MSEL_Ground_Completeness
namespace MSEL.Clausal.Examples
abbrev A := FirstOrder.Atom Unit Bool
def p : A := ⟨true, []⟩
def q : A := ⟨false, []⟩
def repeated : List (ScopedFormula A) :=
  [.disj (.lit true p) (.lit true p), .disj (.lit false p) (.lit false p)]

theorem repeated_refutes : ScopedFOPlus.Derives (fun f => f ∈ repeated) .falsum := by
  apply finite_ground_complete repeated
  · intro f hf
    simp [repeated] at hf
    rcases hf with rfl | rfl <;> rfl
  · rintro ⟨ρ,hρ⟩
    have hp := hρ (.disj (.lit true p) (.lit true p)) (by simp [repeated])
    have hn := hρ (.disj (.lit false p) (.lit false p)) (by simp [repeated])
    simp [ScopedFormula.eval, ScopedFormula.erase, Formula.eval, Formula.litTruth] at hp hn
    exact hn hp

-- Distinct occurrence addresses survive even when the associated set has
-- only a single literal. The completeness construction cannot collapse them.
example : (Witness.disj (Witness.lit true p) (Witness.lit true p)).occurrences =
    [([.left],(true,p)),([.right],(true,p))] := rfl

-- A genuinely nonclausal input, not a list of preconverted clauses.
def nonclausal : List (ScopedFormula A) :=
  [.disj (.conj (.lit true p) (.lit true q)) (.lit false p),
   .lit true p, .lit false q]

theorem nonclausal_refutes : ScopedFOPlus.Derives (fun f => f ∈ nonclausal) .falsum := by
  apply finite_ground_complete nonclausal
  · intro f hf
    simp [nonclausal] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  · rintro ⟨ρ,hρ⟩
    have h := hρ (.disj (.conj (.lit true p) (.lit true q)) (.lit false p)) (by simp [nonclausal])
    have hp := hρ (.lit true p) (by simp [nonclausal])
    have hn := hρ (.lit false q) (by simp [nonclausal])
    change (ρ p ∧ ρ q) ∨ ¬ρ p at h
    change ρ p at hp
    change ¬ρ q at hn
    rcases h with h | h
    · exact hn h.2
    · exact h hp
end MSEL.Clausal.Examples

#print axioms MSEL.Clausal.projection_semantics
#print axioms MSEL.Clausal.falsification_witness
#print axioms MSEL.Clausal.connection_transfer
#print axioms MSEL.Clausal.ground_resolution_refutation_simulates
#print axioms MSEL.Clausal.resolution_complete_finite_support
#print axioms MSEL.Clausal.finite_ground_complete
#print axioms MSEL.Clausal.Examples.repeated_refutes
#print axioms MSEL.Clausal.Examples.nonclausal_refutes

