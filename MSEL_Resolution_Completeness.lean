import MSEL_Clausal_Resolution

/-!
Completeness of ground/propositional set resolution for a clause family with
finite atom support. This is a proof by Davis–Putnam variable elimination,
not an axiom supplying a resolution refutation to the MSEL transfer.
-/
namespace MSEL.Clausal
universe u

def holds {A : Type u} (ρ : A → Prop) (C : Clause A) : Prop :=
  ∃ L, C L ∧ literalTruth ρ L
def Unsatisfiable {A : Type u} (S : Clause A → Prop) : Prop :=
  ¬ ∃ ρ : A → Prop, ∀ C, S C → holds ρ C
def removeAtom {A : Type u} (C : Clause A) (a : A) : Clause A := fun L => C L ∧ L.2 ≠ a

def update {A : Type u} [DecidableEq A] (ρ : A → Prop) (a : A) (value : Prop) : A → Prop :=
  fun b => if b = a then value else ρ b

theorem remainder_away {A : Type u} {C : Clause A} (s : Bool) (a : A)
    {K : Literal A} (opposite : ¬ C (!s,a)) (member : C K) (different : K ≠ (s,a)) :
    K.2 ≠ a := by
  rintro he
  rcases K with ⟨t,b⟩
  dsimp at he
  subst b
  cases s <;> cases t <;> simp_all

theorem neutral_away {A : Type u} {C : Clause A} (a : A) {K : Literal A}
    (hp : ¬ C (true,a)) (hn : ¬ C (false,a)) (hk : C K) : K.2 ≠ a := by
  rintro he
  rcases K with ⟨s,b⟩
  dsimp at he
  subst b
  cases s <;> contradiction

theorem holds_remainder_update {A : Type u} [DecidableEq A]
    (ρ : A → Prop) (a : A) (value : Prop) (C : Clause A)
    (h : holds ρ (removeAtom C a)) : holds (update ρ a value) C := by
  obtain ⟨⟨s,b⟩, ⟨hk,ha⟩, ht⟩ := h
  refine ⟨(s,b), hk, ?_⟩
  cases s <;> simpa [literalTruth, Formula.litTruth, update, ha] using ht

def eliminate {A : Type u} (S : Clause A → Prop) (a : A) (E : Clause A) : Prop :=
  (S E ∧ ¬ E (true,a) ∧ ¬ E (false,a)) ∨
  ∃ C D, S C ∧ S D ∧ C (true,a) ∧ D (false,a) ∧
    ¬ C (false,a) ∧ ¬ D (true,a) ∧ E = resolvent C D (true,a)

theorem elimination_model_extension {A : Type u} [DecidableEq A]
    {S : Clause A → Prop} (a : A) (ρ : A → Prop)
    (hρ : ∀ E, eliminate S a E → holds ρ E) :
    ∃ τ : A → Prop, ∀ C, S C → holds τ C := by
  classical
  let forced : Prop := ∃ D, S D ∧ D (true,a) ∧ ¬ D (false,a) ∧ ¬ holds ρ (removeAtom D a)
  refine ⟨update ρ a forced, ?_⟩
  intro C hC
  by_cases hp : C (true,a)
  · by_cases hf : forced
    · exact ⟨(true,a), hp, by simp [literalTruth, Formula.litTruth, update, hf]⟩
    · by_cases hn : C (false,a)
      · exact ⟨(false,a), hn, by simp [literalTruth, Formula.litTruth, update, hf]⟩
      · have hr : holds ρ (removeAtom C a) := by
          apply Classical.byContradiction
          intro hbad
          exact hf ⟨C,hC,hp,hn,hbad⟩
        exact holds_remainder_update ρ a forced C hr
  · by_cases hn : C (false,a)
    · by_cases hf : forced
      · obtain ⟨D,hD,hpD,hnD,hrD⟩ := hf
        have he := hρ (resolvent D C (true,a))
          (Or.inr ⟨D,C,hD,hC,hpD,hn,hnD,hp,rfl⟩)
        obtain ⟨K,hK,ht⟩ := he
        rcases hK with fromD | fromC
        · have ha := remainder_away true a hnD fromD.1 fromD.2
          exact (hrD ⟨K,⟨fromD.1,ha⟩,ht⟩).elim
        · have ha := remainder_away false a (by simpa using hp) fromC.1 fromC.2
          exact holds_remainder_update ρ a forced C ⟨K,⟨fromC.1,ha⟩,ht⟩
      · exact ⟨(false,a), hn, by simp [literalTruth, Formula.litTruth, update, hf]⟩
    · obtain ⟨K,hK,ht⟩ := hρ C (Or.inl ⟨hC,hp,hn⟩)
      have ha := neutral_away a hp hn hK
      exact holds_remainder_update ρ a forced C ⟨K,⟨hK,ha⟩,ht⟩

theorem eliminate_unsatisfiable {A : Type u} [DecidableEq A]
    {S : Clause A → Prop} (a : A) (h : Unsatisfiable S) : Unsatisfiable (eliminate S a) := by
  rintro ⟨ρ,hρ⟩
  exact h (elimination_model_extension a ρ hρ)

theorem eliminate_support {A : Type u} {S : Clause A → Prop} (a : A) (xs : List A)
    (support : ∀ C, S C → ∀ K, C K → K.2 ∈ a::xs) :
    ∀ E, eliminate S a E → ∀ K, E K → K.2 ∈ xs := by
  intro E he K hk
  rcases he with ⟨hE,hp,hn⟩ | ⟨C,D,hC,hD,hpC,hnD,hnC,hpD,rfl⟩
  · have hm := support E hE K hk
    have ha := neutral_away a hp hn hk
    exact (List.mem_cons.mp hm).resolve_left ha
  · rcases hk with fromC | fromD
    · have hm := support C hC K fromC.1
      have ha := remainder_away true a hnC fromC.1 fromC.2
      exact (List.mem_cons.mp hm).resolve_left ha
    · have hm := support D hD K fromD.1
      have ha := remainder_away false a (by simpa using hpD) fromD.1 fromD.2
      exact (List.mem_cons.mp hm).resolve_left ha

theorem Resolution.bind {A : Type u} {S T : Clause A → Prop} {C}
    (h : Resolution S C) (inputs : ∀ D, S D → Resolution T D) : Resolution T C := by
  induction h with
  | given C hc => exact inputs C hc
  | resolve L positive negative hC hD ihC ihD => exact .resolve L positive negative ihC ihD

theorem eliminated_clause_derivable {A : Type u} {S : Clause A → Prop}
    (a : A) {E} (h : eliminate S a E) : Resolution S E := by
  rcases h with ⟨hE,hp,hn⟩ | ⟨C,D,hC,hD,hpC,hnD,hnC,hpD,rfl⟩
  · exact .given E hE
  · exact .resolve (true,a) hpC hnD (.given C hC) (.given D hD)

/-- Completeness of resolution for any clause family over a finite atom
support. Both satisfiability transfer and the derivation are proved above. -/
theorem resolution_complete_finite_support {A : Type u} [DecidableEq A]
    (xs : List A) {S : Clause A → Prop}
    (support : ∀ C, S C → ∀ K, C K → K.2 ∈ xs)
    (unsat : Unsatisfiable S) : Resolution S empty := by
  classical
  induction xs generalizing S with
  | nil =>
      by_cases he : ∃ C, S C
      · obtain ⟨C,hC⟩ := he
        have hc : C = empty := by
          funext K
          apply propext
          constructor
          · intro hk
            have hm := support C hC K hk
            exact (List.not_mem_nil hm).elim
          · intro hf; exact hf.elim
        rw [hc] at hC
        exact .given empty hC
      · exact (unsat ⟨fun _ => False, fun C hC => (he ⟨C,hC⟩).elim⟩).elim
  | cons a xs ih =>
      have he := ih (S := eliminate S a) (eliminate_support a xs support)
        (eliminate_unsatisfiable a unsat)
      exact he.bind (fun E hE => eliminated_clause_derivable a hE)

end MSEL.Clausal
