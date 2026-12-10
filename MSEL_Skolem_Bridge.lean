import MSEL_Skolem_Reuse

/-!
A concrete MSEL instance of the existing library Skolem theorem:
  forall x_0 ... x_(n-1), exists x_n, matrix.
The matrix is quantifier-free, all variables are explicitly bounded by n.
A fresh function symbol takes exactly the preceding n variables as arguments.
For n=0 this is a fresh Skolem constant. All old symbols keep their meanings.
This proves an actual model expansion, not an assumed satisfiability transfer.
Arbitrary quantified syntax/prenex conversion is NOT claimed here.
-/
namespace MSEL.Skolem
universe u v w
open FirstOrder Thesis

structure Matrix (n : Nat) (Func : Type u) (Pred : Type v) where
  body : Source (Atom Func Pred)
  bounded : ∀ i, i ∈ Variables.source body → i ≤ n

def environment {D : Type w} {n : Nat} (σ : Fin n → D) (d : D) : Nat → D :=
  fun i => if h : i < n then σ ⟨i,h⟩ else d

def skolemTerm {Func : Type u} (n : Nat) : Term (Sum Func Unit) :=
  .app (.inr ()) (List.ofFn fun i : Fin n => .var i.val)

def substitution {Func : Type u} (n : Nat) : Nat → Term (Sum Func Unit) :=
  fun i => if i < n then .var i else skolemTerm n

def prepared {Func : Type u} {Pred : Type v} {n : Nat} (m : Matrix n Func Pred) :=
  substitute (substitution n) (embed m.body)

def encodeFunction {D : Type w} {n : Nat} (fallback : D)
    (f : (Fin n → D) → D) : List D → D :=
  fun args => f (fun i => args[i.val]?.getD fallback)

theorem eval_skolemTerm {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) {n : Nat} (fallback : D)
    (f : (Fin n → D) → D) (σ : Nat → D) :
    Term.eval (extend I (encodeFunction fallback f)).function σ (skolemTerm n) =
      f (fun i => σ i.val) := by
  simp [skolemTerm, Term.eval, extend, encodeFunction, List.map_ofFn]

theorem substituted_environment {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) {n : Nat} (fallback : D)
    (f : (Fin n → D) → D) (σ : Nat → D) :
    Term.substitutedEnv (extend I (encodeFunction fallback f)).function σ (substitution n) =
      environment (fun i : Fin n => σ i.val) (f (fun i => σ i.val)) := by
  funext i
  unfold Term.substitutedEnv substitution environment
  split
  · simp only [Term.eval]
  · exact eval_skolemTerm I fallback f σ

theorem substituted_environment_general {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (g : List D → D) (n : Nat) (σ : Nat → D) :
    Term.substitutedEnv (extend I g).function σ (substitution n) =
      environment (fun i : Fin n => σ i.val)
        (Term.eval (extend I g).function σ (skolemTerm n)) := by
  funext i
  unfold Term.substitutedEnv substitution environment
  split
  · simp only [Term.eval]
  · rfl

theorem prepared_eval {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (g : List D → D) {n : Nat}
    (m : Matrix n Func Pred) (σ : Nat → D) :
    RawFormula.eval (Atom.eval (extend I g) σ) (prepared m).erase ↔
    RawFormula.eval (Atom.eval I (environment (fun i : Fin n => σ i.val)
      (Term.eval (extend I g).function σ (skolemTerm n)))) m.body.erase := by
  have h := source_eval_substitute (extend I g) σ (substitution n) (embed m.body)
  rw [substituted_environment_general I g n σ] at h
  exact h.trans (source_eval_embed I g _ m.body)

/-- For every old interpretation there is a fresh-symbol expansion giving
the pointwise existential equivalence. Classical.skolem is used via
conditional_witnesses, not postulated as a new axiom. -/
theorem exists_skolem_expansion {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D] (I : Interpretation Func Pred D) {n : Nat} (m : Matrix n Func Pred) :
    ∃ g : List D → D, ∀ σ : Nat → D,
      (∃ d, RawFormula.eval (Atom.eval I
        (environment (fun i : Fin n => σ i.val) d)) m.body.erase) ↔
      RawFormula.eval (Atom.eval (extend I g) σ) (prepared m).erase := by
  classical
  obtain ⟨f, hf⟩ := conditional_witnesses
    (fun (τ : Fin n → D) d => RawFormula.eval (Atom.eval I (environment τ d)) m.body.erase)
  let fallback : D := Classical.choice (inferInstance : Nonempty D)
  let g := encodeFunction fallback f
  refine ⟨g, ?_⟩
  intro σ
  have he := source_eval_substitute (extend I g) σ (substitution n) (embed m.body)
  rw [substituted_environment I fallback f σ] at he
  have hm := source_eval_embed I g
    (environment (fun i : Fin n => σ i.val) (f (fun i => σ i.val))) m.body
  exact (hf (fun i => σ i.val)).trans (he.trans hm).symm

/-- Universal closure of the prepared matrix and the original quantified
premise are equisatisfiable via a fresh expansion of each original model. -/
theorem original_model_expands {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D] (I : Interpretation Func Pred D) {n : Nat} (m : Matrix n Func Pred)
    (h : ∀ τ : Fin n → D, ∃ d,
      RawFormula.eval (Atom.eval I (environment τ d)) m.body.erase) :
    ∃ g : List D → D, ∀ σ : Nat → D,
      RawFormula.eval (Atom.eval (extend I g) σ) (prepared m).erase := by
  obtain ⟨g, hg⟩ := exists_skolem_expansion I m
  exact ⟨g, fun σ => (hg σ).mp (h (fun i => σ i.val))⟩

theorem quantified_iff_exists_expansion
    {Func : Type u} {Pred : Type v} {D : Type w} [Nonempty D]
    (I : Interpretation Func Pred D) {n : Nat} (m : Matrix n Func Pred) :
    (∀ τ : Fin n → D, ∃ d,
      RawFormula.eval (Atom.eval I (environment τ d)) m.body.erase) ↔
    ∃ g : List D → D, ∀ σ : Nat → D,
      RawFormula.eval (Atom.eval (extend I g) σ) (prepared m).erase := by
  constructor
  · exact original_model_expands I m
  · rintro ⟨g, hg⟩ τ
    classical
    let fallback : D := Classical.choice (inferInstance : Nonempty D)
    let σ := environment τ fallback
    have ht : (fun i : Fin n => σ i.val) = τ := by
      funext i
      simp [σ, environment, i.isLt]
    have h := (prepared_eval I g m σ).mp (hg σ)
    rw [ht] at h
    exact ⟨_, h⟩

def PreparedTheory {Func : Type u} {Pred : Type v} {n : Nat}
    (Γ : Source (Atom Func Pred) → Prop) (m : Matrix n Func Pred)
    (φ : Source (Atom (Sum Func Unit) Pred)) : Prop :=
  (∃ x, Γ x ∧ embed x = φ) ∨ φ = prepared m

/-- End-to-end refutational transport for a quantified premise and an
arbitrary old-signature prepared base. The existential model-expansion step
is PROVED above using the existing library theorem; it is not a premise here. -/
theorem refutation_excludes_original_model
    {Func : Type u} {Pred : Type v} {D : Type w} [Nonempty D]
    (Γ : Source (Atom Func Pred) → Prop) {n : Nat} (m : Matrix n Func Pred)
    (hRef : Thesis.Full.Proof (PreparedTheory Γ m) .falsum) :
    ¬ ∃ I : Interpretation Func Pred D,
      (∀ x, Γ x → ∀ σ, RawFormula.eval (Atom.eval I σ) x.erase) ∧
      (∀ τ : Fin n → D, ∃ d,
        RawFormula.eval (Atom.eval I (environment τ d)) m.body.erase) := by
  rintro ⟨I, hΓ, hm⟩
  obtain ⟨g, hg⟩ := original_model_expands I m hm
  apply Thesis.Full.refutation_excludes_model (D := D) (PreparedTheory Γ m) hRef
  refine ⟨extend I g, ?_⟩
  intro φ hφ σ
  rcases hφ with ⟨x, hx, rfl⟩ | rfl
  · exact (source_eval_embed I g σ x).mpr (hΓ x hx σ)
  · exact hg σ

end MSEL.Skolem
