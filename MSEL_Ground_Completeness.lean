import MSEL_Resolution_Completeness

namespace MSEL.Clausal
universe u v

def atoms {A : Type u} : ScopedFormula A → List A
  | .lit _ a => [a]
  | .falsum | .verum => []
  | .conj x y | .disj x y => atoms x ++ atoms y
  | .mark _ _ a f => a :: atoms f

theorem Witness.literal_mem_atoms {A : Type u} {f : ScopedFormula A}
    (w : Witness f) {L : Literal A} (h : L ∈ w.literals) : L.2 ∈ atoms f := by
  induction w with
  | lit s a =>
      have he : L = (s,a) := by simpa [Witness.literals] using h
      subst L
      exact List.mem_cons_self
  | falsum => simp [Witness.literals] at h
  | conjLeft w y ih => exact List.mem_append_left _ (ih h)
  | conjRight x w ih => exact List.mem_append_right _ (ih h)
  | disj wx wy ihx ihy =>
      rcases List.mem_append.mp h with hx | hy
      · exact List.mem_append_left _ (ihx hx)
      · exact List.mem_append_right _ (ihy hy)
  | markAncestor id s a body =>
      have he : L = (s,a) := by simpa [Witness.literals] using h
      subst L
      exact List.mem_cons_self
  | markBody id s a w ih => exact List.mem_cons_of_mem _ (ih h)

/-- Semantic refutational completeness for finite, initially unmarked NNF
inputs, with syntactic equality of atoms. This is not a first-order lifting
or a reflection theorem into the original annotated source syntax. -/
theorem finite_ground_complete
    {Func : Type u} {Pred : Type v}
    (Fs : List (ScopedFormula (FirstOrder.Atom Func Pred)))
    (unmarked : ∀ f, f ∈ Fs → ScopedFormula.ids f = [])
    (unsat : ¬ ∃ ρ, ∀ f, f ∈ Fs → ScopedFormula.eval ρ f) :
    ScopedFOPlus.Derives (fun f => f ∈ Fs) .falsum := by
  classical
  let B := fun f => f ∈ Fs
  have support : ∀ C, BaseClauses B C → ∀ L, C L → L.2 ∈ Fs.flatMap atoms := by
    rintro C ⟨f,hf,w,hu,rfl⟩ L hL
    exact List.mem_flatMap.mpr ⟨f,hf,w.literal_mem_atoms hL⟩
  have clauseUnsat : Unsatisfiable (BaseClauses B) := by
    rintro ⟨ρ,hρ⟩
    apply unsat
    refine ⟨ρ, ?_⟩
    intro f hf
    apply (projection_semantics ρ f).mpr
    intro w
    exact hρ (asSet w.literals) ⟨f,hf,w,w.unmarked_of_ids_empty (unmarked f hf),rfl⟩
  exact ground_resolution_refutation_simulates B
    (resolution_complete_finite_support (Fs.flatMap atoms) support clauseUnsat)

end MSEL.Clausal

