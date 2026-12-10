import MSEL_Boolean_Simplification

/-!
An extension of the unchanged v9 calculus by explicit Boolean rewrites.
All old rule schemes are retained verbatim. The extension preserves their
soundness and embeds every old derivation. It does not claim that adding rules
leaves the set of derivable formulas unchanged (the v10 obstruction proves
otherwise). The new rule accepts a syntactic rewrite witness, not an arbitrary
semantic implication or an assumed correspondence theorem.
-/
namespace MSEL.ScopedFOPlus
universe u v w
open FirstOrder

inductive Derives {Func : Type u} {Pred : Type v}
    (Γ : ScopedFormula (Atom Func Pred) → Prop) :
    ScopedFormula (Atom Func Pred) → Prop where
  | given (φ) (hφ : Γ φ) : Derives Γ φ
  | instantiate (θ : Nat → Term Func) (φ) :
      Derives Γ φ → Derives Γ (ScopedFO.subst θ φ)
  | unmarked (θ : Nat → Term Func)
      (host visitor : ScopedContext (Atom Func Pred))
      (sign : Bool) (a b : Atom Func Pred)
      (unifies : Atom.subst θ a = Atom.subst θ b) :
      Derives Γ (host.fill (.lit sign a)) →
      Derives Γ (visitor.fill (.lit (!sign) b)) →
      Derives Γ (ScopedFO.subst θ (host.fill (visitor.fill .falsum)))
  | marked (θ : Nat → Term Func)
      (id : Nat) (host visitor : ScopedContext (Atom Func Pred))
      (sign : Bool) (a b : Atom Func Pred)
      (unifies : Atom.subst θ a = Atom.subst θ b)
      (fresh : id ∉
        (ScopedFormula.ids (host.fill (.lit sign a)) ++
         ScopedFormula.ids (visitor.fill (.lit (!sign) b)))) :
      Derives Γ (host.fill (.lit sign a)) →
      Derives Γ (visitor.fill (.lit (!sign) b)) →
      Derives Γ (ScopedFO.subst θ
        (host.fill (.mark id sign a (visitor.fill .falsum))))
  | contract (θ : Nat → Term Func)
      (outer within : ScopedContext (Atom Func Pred))
      (id : Nat) (sign : Bool) (a b : Atom Func Pred)
      (unifies : Atom.subst θ a = Atom.subst θ b) :
      Derives Γ (ScopedFO.subst θ
        (outer.fill (.mark id sign a (within.fill (.lit (!sign) b))))) →
      Derives Γ (ScopedFO.subst θ
        (outer.fill (.mark id sign a (within.fill .falsum))))
  | reduce (outer : ScopedContext (Atom Func Pred))
      (id : Nat) (sign : Bool) (a : Atom Func Pred) :
      Derives Γ (outer.fill (.mark id sign a .falsum)) →
      Derives Γ (outer.fill .falsum)
  | simplify {x y} : Boolean.Rewrite x y → Derives Γ x → Derives Γ y

theorem embeds_v9 {Func : Type u} {Pred : Type v}
    {Γ : ScopedFormula (Atom Func Pred) → Prop} {φ}
    (h : ScopedFO.Derives Γ φ) : Derives Γ φ := by
  induction h with
  | given φ hφ => exact .given φ hφ
  | instantiate θ φ h ih => exact .instantiate θ φ ih
  | unmarked θ host visitor s a b unifies hh hv ihh ihv =>
      exact .unmarked θ host visitor s a b unifies ihh ihv
  | marked θ id host visitor s a b unifies fresh hh hv ihh ihv =>
      exact .marked θ id host visitor s a b unifies fresh ihh ihv
  | contract θ outer within id s a b unifies h ih =>
      exact .contract θ outer within id s a b unifies ih
  | reduce outer id s a h ih => exact .reduce outer id s a ih

theorem derives_sound {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (Γ : ScopedFormula (Atom Func Pred) → Prop)
    (hΓ : ∀ φ, Γ φ → ScopedFO.UniversallyTrue I φ)
    {φ} (h : Derives Γ φ) : ScopedFO.UniversallyTrue I φ := by
  induction h with
  | given φ hφ => exact hΓ φ hφ
  | instantiate θ φ h ih => exact ScopedFO.universal_instantiation I θ φ ih
  | unmarked θ host visitor s a b unifies hh hv ihh ihv =>
      exact ScopedFO.unmarked_after_unification I θ host visitor s a b unifies ihh ihv
  | marked θ id host visitor s a b unifies fresh hh hv ihh ihv =>
      exact ScopedFO.marked_after_unification I θ host visitor id s a b unifies ihh ihv
  | contract θ outer within id s a b unifies h ih =>
      exact ScopedFO.contraction_after_unification I θ outer within id s a b unifies ih
  | reduce outer id s a h ih =>
      intro σ
      exact (scoped_reduction_equiv (Atom.eval I σ) outer id s a).mp (ih σ)
  | simplify r h ih =>
      intro σ
      exact (Boolean.rewrite_equiv (Atom.eval I σ) r).mp (ih σ)

theorem refutation_excludes_model {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D] (Γ : ScopedFormula (Atom Func Pred) → Prop)
    (h : Derives Γ .falsum) :
    ¬ ∃ I : Interpretation Func Pred D, ∀ φ, Γ φ → ScopedFO.UniversallyTrue I φ := by
  rintro ⟨I, hΓ⟩
  have hf := derives_sound I Γ hΓ h
  classical
  exact hf (fun _ => Classical.choice (inferInstance : Nonempty D))

end MSEL.ScopedFOPlus

namespace MSEL.Thesis.Full
universe u v w
open FirstOrder

/-- Original inference rules plus precisely the ten displayed constant schemes
at explicit paths. Keeping the old `Rule` as a summand preserves its definition;
the added source cases do not refer to the target relation. -/
inductive Step {Func : Type u} {Pred : Type v} :
    List (Source (Atom Func Pred)) → Source (Atom Func Pred) → Prop where
  | inference {xs y} : Rule xs y → Step xs y
  | simplify {x y} : Simplifies x y → Step [x] y
  | freshCopy (x : Source (Atom Func Pred)) (renameVar : Nat → Nat)
      (injective : Function.Injective renameVar) (avoid : List Nat)
      (fresh : ∀ n, n ∈ Variables.source x → renameVar n ∉ avoid) :
      Step [x] (substitute (fun n => .var (renameVar n)) x)

theorem step_simulation {Func : Type u} {Pred : Type v}
    (Δ : ScopedFormula (Atom Func Pred) → Prop)
    {xs : List (Source (Atom Func Pred))} {y : Source (Atom Func Pred)}
    (r : Step xs y)
    (hp : ∀ x, x ∈ xs → ScopedFOPlus.Derives Δ (x.nnf true)) :
    ScopedFOPlus.Derives Δ (y.nnf true) := by
  cases r with
  | freshCopy x renameVar injective avoid fresh =>
      rw [nnf_substitute]
      exact .instantiate (fun n => .var (renameVar n)) _ (hp x (by simp))
  | simplify r => exact .simplify (simplification_simulation r true) (hp _ (by simp))
  | inference r =>
    cases r with
    | unmarked θ h v s t a b comp unifies =>
      have hh := hp (h.fill (.lit s a)) (by simp)
      have hv := hp (v.fill (.lit t b)) (by simp)
      rw [Path.nnf_selected] at hh hv
      rw [comp] at hv
      rw [nnf_substitute, Path.nnf_insert, Path.nnf_insert]
      exact .unmarked θ (h.nnf true) (v.nnf true) (h.effectiveSign s) a b unifies hh hv
    | marked θ h v id s t a b comp unifies ho vo fresh =>
      have hh := hp (h.fill (.lit s a)) (by simp)
      have hv := hp (v.fill (.lit t b)) (by simp)
      have hf : id ∉ (ScopedFormula.ids ((h.nnf true).fill (.lit (h.effectiveSign s) a)) ++
          ScopedFormula.ids ((v.nnf true).fill (.lit (!(h.effectiveSign s)) b))) := by
        rw [← comp, ← Path.nnf_selected, ← Path.nnf_selected,
          Source.nnf_ids _ true ho, Source.nnf_ids _ true vo]
        exact fresh
      rw [Path.nnf_selected] at hh hv
      rw [comp] at hv
      rw [nnf_substitute, Path.nnf_markedInsert, Path.nnf_insert]
      exact .marked θ id (h.nnf true) (v.nnf true) (h.effectiveSign s) a b unifies hf hh hv
    | contract θ outer within id s t a b comp unifies =>
      have hs := hp (outer.markedInsert id s a (within.fill (.lit t b))) (by simp)
      rw [Path.nnf_markedInsert, Path.nnf_selected, comp] at hs
      rw [nnf_substitute, Path.nnf_markedInsert, Path.nnf_insert]
      exact .contract θ (outer.nnf true) (within.nnf true) id (outer.effectiveSign s) a b
        unifies (.instantiate θ _ hs)
    | reduce outer id s a =>
      have hs := hp (outer.markedInsert id s a .falsum) (by simp)
      rw [Path.nnf_markedInsert] at hs
      rw [Path.nnf_insert]
      exact .reduce (outer.nnf true) id (outer.effectiveSign s) a hs

inductive Proof {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) : Source (Atom Func Pred) → Prop where
  | given (x) : Γ x → Proof Γ x
  | step {xs y} : Step xs y → (∀ x, x ∈ xs → Proof Γ x) → Proof Γ y

theorem embeds_v10 {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (h : Thesis.Proof Γ y) : Proof Γ y := by
  induction h with
  | given x hx => exact .given x hx
  | step r hp ih => exact .step (.inference r) ih

theorem proof_simulation {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (h : Proof Γ y) : ScopedFOPlus.Derives (Premises Γ) (y.nnf true) := by
  induction h with
  | given x hx => exact .given _ ⟨x, hx, rfl⟩
  | step r hp ih => exact step_simulation (Premises _) r ih

theorem proof_oriented {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (hΓ : ∀ x, Γ x → x.Oriented true) (h : Proof Γ y) : y.Oriented true := by
  induction h with
  | given x hx => exact hΓ x hx
  | step r hp ih =>
      cases r with
      | inference r => exact rule_preserves_orientation r ih
      | simplify r => exact simplification_oriented r true (ih _ (by simp))
      | freshCopy x renameVar injective avoid fresh =>
          exact (Source.oriented_mapAtoms _ x true).mpr (ih x (by simp))

theorem proof_preserves_all_tags {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (hΓ : ∀ x, Γ x → x.Oriented true) (h : Proof Γ y) :
    ScopedFormula.ids (y.nnf true) = y.ids :=
  Source.nnf_ids y true (proof_oriented hΓ h)

/-- Soundness for every finite proof formed by the marked/unmarked inference,
scoped contraction, reduction and the TEN original constant simplifications.
Initial first-order premises are universally closed, after preparation. -/
theorem proof_sound {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    {Γ : Source (Atom Func Pred) → Prop} {y : Source (Atom Func Pred)}
    (hΓ : ∀ x, Γ x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase)
    (h : Proof Γ y) : ∀ σ, RawFormula.eval (Atom.eval I σ) y.erase := by
  have ht := ScopedFOPlus.derives_sound I (Premises Γ) (by
    rintro f ⟨x, hx, rfl⟩ σ
    change Formula.eval (Atom.eval I σ) (ScopedFormula.erase (x.nnf true))
    rw [Source.erase_nnf]
    exact (RawFormula.nnf_correct (Atom.eval I σ) x.erase).1.mpr (hΓ x hx σ))
    (proof_simulation h)
  intro σ
  apply (RawFormula.nnf_correct (Atom.eval I σ) y.erase).1.mp
  rw [← Source.erase_nnf]
  exact ht σ

theorem refutation_excludes_model {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D] (Γ : Source (Atom Func Pred) → Prop)
    (h : Proof Γ .falsum) :
    ¬ ∃ I : Interpretation Func Pred D,
      ∀ x, Γ x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase := by
  rintro ⟨I, hΓ⟩
  have hf := proof_sound I hΓ h
  classical
  exact hf (fun _ => Classical.choice (inferInstance : Nonempty D))

 /-- Definition 4.7 in sequence form. Every entry is a premise or follows
from input premises/earlier entries by an explicitly witnessed inference or
constant simplification. The order of the finite list is part of the witness. -/
inductive Deduction {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) : List (Source (Atom Func Pred)) → Prop where
  | nil : Deduction Γ []
  | premise {ds} (h : Deduction Γ ds) (x) : Γ x → Deduction Γ (ds ++ [x])
  | step {ds xs y} (h : Deduction Γ ds) (r : Step xs y)
      (earlier : ∀ x, x ∈ xs → Γ x ∨ x ∈ ds) : Deduction Γ (ds ++ [y])

theorem deduction_to_proof {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {ds}
    (h : Deduction Γ ds) : ∀ x, x ∈ ds → Proof Γ x := by
  induction h with
  | nil => simp
  | premise h x hx ih =>
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ih y hy
      · exact .given _ hx
  | step h r earlier ih =>
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ih y hy
      · apply Proof.step r
        intro x hx
        rcases earlier x hx with hg | he
        · exact .given x hg
        · exact ih x he

theorem deduction_sound {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    {Γ : Source (Atom Func Pred) → Prop} {ds}
    (hΓ : ∀ x, Γ x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase)
    (h : Deduction Γ ds) : ∀ x, x ∈ ds → ∀ σ,
      RawFormula.eval (Atom.eval I σ) x.erase := by
  intro x hx
  exact proof_sound I hΓ (deduction_to_proof h x hx)

theorem deduction_refutation_excludes_model
    {Func : Type u} {Pred : Type v} {D : Type w} [Nonempty D]
    (Γ : Source (Atom Func Pred) → Prop) {ds}
    (h : Deduction Γ ds) (hf : Source.falsum ∈ ds) :
    ¬ ∃ I : Interpretation Func Pred D,
      ∀ x, Γ x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase :=
  refutation_excludes_model Γ (deduction_to_proof h _ hf)

end MSEL.Thesis.Full
