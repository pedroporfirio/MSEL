import MSEL_Simplification_Transport

/-!
Reuse of `Classical.skolem` from the ACTUAL Lean 4.35.0 core.
This is not an axiom asserting correctness of preprocessing. We construct a
fresh-symbol extension of an existing MSEL interpretation, and prove that it
preserves the old signature. The classical library theorem supplies witnesses.
-/
namespace MSEL.Skolem
universe u v w z
open FirstOrder Thesis

/-- The library theorem itself is reused, including dependent witness types. -/
theorem witnesses {X : Sort u} {Y : X → Sort v} (P : ∀ x, Y x → Prop) :
    (∀ x, ∃ y, P x y) ↔ ∃ f : ∀ x, Y x, ∀ x, P x (f x) := Classical.skolem

/-- Witness selection is available even where the existential is false: those
arguments impose no constraint. This formulation supports local elimination
under an outer quantifier context, rather than assuming all existentials true. -/
theorem conditional_witnesses {X : Type u} {D : Type v} [Nonempty D]
    (P : X → D → Prop) : ∃ f : X → D,
      ∀ x, (∃ d, P x d) ↔ P x (f x) := by
  classical
  have h : ∀ x, ∃ d, (∃ y, P x y) → P x d := by
    intro x
    by_cases he : ∃ y, P x y
    · obtain ⟨d, hd⟩ := he
      exact ⟨d, fun _ => hd⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty D), fun h => (he h).elim⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp h
  exact ⟨f, fun x => ⟨hf x, fun h => ⟨f x, h⟩⟩⟩

/-- Sum.inr () is fresh by construction, disjoint from every old Sum.inl f. -/
def extend {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (g : List D → D) :
    Interpretation (Sum Func Unit) Pred D where
  function := fun f args => match f with
    | .inl old => I.function old args
    | .inr _ => g args
  predicate := I.predicate

def embedTerm {Func : Type u} : Term Func → Term (Sum Func Unit)
  | .var n => .var n
  | .app f args => .app (.inl f) (args.map embedTerm)

def embedAtom {Func : Type u} {Pred : Type v} (a : Atom Func Pred) :
    Atom (Sum Func Unit) Pred := ⟨a.pred, a.args.map embedTerm⟩

def embed {Func : Type u} {Pred : Type v} (f : Source (Atom Func Pred)) :=
  f.mapAtoms embedAtom

mutual
  theorem term_eval_embed {Func : Type u} {Pred : Type v} {D : Type w}
      (I : Interpretation Func Pred D) (g : List D → D) (σ : Nat → D)
      (t : Term Func) : Term.eval (extend I g).function σ (embedTerm t) =
        Term.eval I.function σ t := by
    match t with
    | .var n => simp only [embedTerm, Term.eval]
    | .app f args =>
      simpa only [embedTerm, Term.eval, extend] using
        congrArg (I.function f) (terms_eval_embed I g σ args)

  theorem terms_eval_embed {Func : Type u} {Pred : Type v} {D : Type w}
      (I : Interpretation Func Pred D) (g : List D → D) (σ : Nat → D)
      (ts : List (Term Func)) :
      (ts.map embedTerm).map (Term.eval (extend I g).function σ) =
        ts.map (Term.eval I.function σ) := by
    match ts with
    | [] => rfl
    | t :: ts =>
      simp only [List.map_cons, term_eval_embed I g σ t, terms_eval_embed I g σ ts]
end

theorem atom_eval_embed {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (g : List D → D) (σ : Nat → D)
    (a : Atom Func Pred) : Atom.eval (extend I g) σ (embedAtom a) = Atom.eval I σ a :=
  congrArg (I.predicate a.pred) (terms_eval_embed I g σ a.args)

theorem source_map_eval {A : Type u} {B : Type v} (f : A → B)
    (ρ : A → Prop) (τ : B → Prop) (h : ∀ a, τ (f a) ↔ ρ a) (x : Source A) :
    RawFormula.eval τ (x.mapAtoms f).erase ↔ RawFormula.eval ρ x.erase := by
  induction x with
  | lit s a => cases s <;> simp [Source.mapAtoms, Source.erase, RawFormula.eval, Formula.litTruth, h]
  | falsum => rfl
  | verum => rfl
  | conj x y hx hy => simp [Source.mapAtoms, Source.erase, RawFormula.eval, hx, hy]
  | disj x y hx hy => simp [Source.mapAtoms, Source.erase, RawFormula.eval, hx, hy]
  | neg x hx => simp [Source.mapAtoms, Source.erase, RawFormula.eval, hx]
  | impl x y hx hy => simp [Source.mapAtoms, Source.erase, RawFormula.eval, hx, hy]
  | block id s a q x hx => cases q <;> cases s <;>
      simp [Source.mapAtoms, Source.erase, RawFormula.eval, Formula.litTruth, h, hx]

theorem source_eval_embed {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (g : List D → D) (σ : Nat → D)
    (f : Source (Atom Func Pred)) :
    RawFormula.eval (Atom.eval (extend I g) σ) (embed f).erase ↔
      RawFormula.eval (Atom.eval I σ) f.erase := by
  apply source_map_eval embedAtom (Atom.eval I σ) (Atom.eval (extend I g) σ)
  intro a
  rw [atom_eval_embed]

theorem source_eval_substitute {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (σ : Nat → D) (θ : Nat → Term Func)
    (f : Source (Atom Func Pred)) :
    RawFormula.eval (Atom.eval I σ) (substitute θ f).erase ↔
      RawFormula.eval (Atom.eval I (Term.substitutedEnv I.function σ θ)) f.erase := by
  have h1 := (RawFormula.nnf_correct (Atom.eval I σ) (substitute θ f).erase).1
  have h2 := (RawFormula.nnf_correct
    (Atom.eval I (Term.substitutedEnv I.function σ θ)) f.erase).1
  rw [← Source.erase_nnf, nnf_substitute] at h1
  rw [← Source.erase_nnf] at h2
  change ScopedFormula.eval (Atom.eval I σ) (ScopedFO.subst θ (f.nnf true)) ↔ _ at h1
  rw [ScopedFO.eval_subst] at h1
  exact h1.symm.trans h2

end MSEL.Skolem
