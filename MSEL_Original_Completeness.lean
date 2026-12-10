import MSEL_Source_Completeness

namespace MSEL.Thesis.Reflection
universe u v
open FirstOrder Clausal

/-- Input NNF in the original source syntax: signed literals, constants and
Boolean conjunction/disjunction. Initial inputs contain no proof marks. -/
inductive InputNNF {A : Type u} : Source A → Prop where
  | lit (s a) : InputNNF (.lit s a)
  | falsum : InputNNF .falsum
  | verum : InputNNF .verum
  | conj {x y} : InputNNF x → InputNNF y → InputNNF (.conj x y)
  | disj {x y} : InputNNF x → InputNNF y → InputNNF (.disj x y)

theorem input_reconstruction {A : Type u} {x : Source A} (h : InputNNF x) :
    embed (x.nnf true) = x := by
  induction h <;> simp_all [Source.nnf, embed]

theorem input_unmarked {A : Type u} {x : Source A} (h : InputNNF x) :
    ScopedFormula.ids (x.nnf true) = [] := by
  induction h <;> simp_all [Source.nnf, ScopedFormula.ids]

theorem proof_map_premises {Func : Type u} {Pred : Type v}
    {Γ Δ : Source (Atom Func Pred) → Prop} {x}
    (h : Full.Proof Γ x) (premises : ∀ f, Γ f → Δ f) : Full.Proof Δ x := by
  induction h with
  | given x hx => exact .given x (premises x hx)
  | step r hp ih => exact .step r ih

/-- Completeness for finite NNF inputs IN THE ORIGINAL SOURCE RELATION.
No hypothesis asserts simulation or equality between proof relations. -/
theorem finite_original_nnf_complete {Func : Type u} {Pred : Type v}
    (xs : List (Source (Atom Func Pred)))
    (nnf : ∀ x, x ∈ xs → InputNNF x)
    (unsat : ¬ ∃ ρ, ∀ x, x ∈ xs → RawFormula.eval ρ x.erase) :
    Full.Proof (fun x => x ∈ xs) .falsum := by
  let Fs := xs.map (fun x => x.nnf true)
  have hu : ∀ f, f ∈ Fs → ScopedFormula.ids f = [] := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact input_unmarked (nnf x hx)
  have hn : ¬ ∃ ρ, ∀ f, f ∈ Fs → ScopedFormula.eval ρ f := by
    rintro ⟨ρ,hρ⟩
    apply unsat
    refine ⟨ρ, ?_⟩
    intro x hx
    have he := hρ (x.nnf true) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    change Formula.eval ρ (ScopedFormula.erase (x.nnf true)) at he
    rw [Source.erase_nnf] at he
    exact (RawFormula.nnf_correct ρ x.erase).1.mp he
  have derivation := finite_ground_complete Fs hu hn
  apply proof_map_premises derivation
  rintro f ⟨g,hg,rfl⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  rw [input_reconstruction (nnf x hx)]
  exact hx


end MSEL.Thesis.Reflection
