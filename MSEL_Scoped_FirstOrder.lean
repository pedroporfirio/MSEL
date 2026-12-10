import MSEL_Scoped_Derivations
import MSEL_FirstOrder_Semantics

/-!
# MSEL v8 — first-order substitutions on explicitly scoped marks

This module extends the v7 scoped NNF calculus with a UNIFORM, syntactic
first-order substitution. It preserves the complete structure of marks and
one-hole paths, and gives a sound finite-derivation relation whose marked,
unmarked, and contracted steps may use any unifier.

Logical formulas remain quantifier-free, with universal closure interpreted
semantically (after Skolemization). Inference uses finite first-order terms.
No algorithm for computing MGUs, no standardization-apart freshness proof,
and no identity-level mapping of original pre-NNF marks are claimed here.

A successful `lake build` and `lake check` are required before claiming these
new theorems have been formally verified by the Lean kernel.
-/

namespace MSEL
universe u v w

namespace ScopedFormula

/-- Replace EVERY atom, including atoms inside marked ancestors, without
changing mark identities or the shape of any continuation. -/
def mapAtoms {A : Type u} {B : Type v}
    (f : A → B) : ScopedFormula A → ScopedFormula B
  | .lit sign a => .lit sign (f a)
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (mapAtoms f x) (mapAtoms f y)
  | .disj x y => .disj (mapAtoms f x) (mapAtoms f y)
  | .mark id sign a body => .mark id sign (f a) (mapAtoms f body)

/-- Substitution does not change the ordered sequence of mark IDs. -/
theorem ids_mapAtoms {A : Type u} {B : Type v}
    (f : A → B) (φ : ScopedFormula A) :
    ids (mapAtoms f φ) = ids φ := by
  induction φ with
  | lit _ _ => rfl
  | falsum => rfl
  | verum => rfl
  | conj x y ihx ihy => simp [mapAtoms, ids, ihx, ihy]
  | disj x y ihx ihy => simp [mapAtoms, ids, ihx, ihy]
  | mark id sign a body ih => simp [mapAtoms, ids, ih]

/-- Erasing mark identities commutes with uniform atom substitution. -/
theorem erase_mapAtoms {A : Type u} {B : Type v}
    (f : A → B) (φ : ScopedFormula A) :
    erase (mapAtoms f φ) = Formula.mapAtoms f (erase φ) := by
  induction φ with
  | lit _ _ => rfl
  | falsum => rfl
  | verum => rfl
  | conj x y ihx ihy => simp [mapAtoms, erase, Formula.mapAtoms, ihx, ihy]
  | disj x y ihx ihy => simp [mapAtoms, erase, Formula.mapAtoms, ihx, ihy]
  | mark id sign a body ih =>
      simp [mapAtoms, erase, Formula.mapAtoms, ih]

end ScopedFormula

namespace ScopedContext

/-- A substitution acts in every fixed side-formula and marked ancestor,
while leaving the distinguished hole on the same path. -/
def mapAtoms {A : Type u} {B : Type v}
    (f : A → B) : ScopedContext A → ScopedContext B
  | .hole => .hole
  | .conjLeft c y => .conjLeft (mapAtoms f c) (ScopedFormula.mapAtoms f y)
  | .conjRight y c => .conjRight (ScopedFormula.mapAtoms f y) (mapAtoms f c)
  | .disjLeft c y => .disjLeft (mapAtoms f c) (ScopedFormula.mapAtoms f y)
  | .disjRight y c => .disjRight (ScopedFormula.mapAtoms f y) (mapAtoms f c)
  | .markBody id sign a c => .markBody id sign (f a) (mapAtoms f c)

/-- In particular, substitution cannot move a selected occurrence outside
its enclosing mark: plugging commutes with mapping the whole marked state. -/
theorem map_fill {A : Type u} {B : Type v}
    (f : A → B) (c : ScopedContext A) (x : ScopedFormula A) :
    ScopedFormula.mapAtoms f (fill c x) =
      fill (mapAtoms f c) (ScopedFormula.mapAtoms f x) := by
  induction c with
  | hole => rfl
  | conjLeft c y ih =>
      simp [fill, mapAtoms, ScopedFormula.mapAtoms, ih]
  | conjRight y c ih =>
      simp [fill, mapAtoms, ScopedFormula.mapAtoms, ih]
  | disjLeft c y ih =>
      simp [fill, mapAtoms, ScopedFormula.mapAtoms, ih]
  | disjRight y c ih =>
      simp [fill, mapAtoms, ScopedFormula.mapAtoms, ih]
  | markBody id sign a c ih =>
      simp [fill, mapAtoms, ScopedFormula.mapAtoms, ih]

end ScopedContext

/-- A chosen contraction stays inside its marked continuation after any
uniform atom mapping. Both the ancestor and the selected occurrence move
under the same mapping. -/
theorem map_scopedContractionSource {A : Type u} {B : Type v}
    (f : A → B) (outer within : ScopedContext A)
    (id : Nat) (sign : Bool) (a : A) :
    ScopedFormula.mapAtoms f
      (scopedContractionSource outer within id sign a) =
    scopedContractionSource (ScopedContext.mapAtoms f outer)
      (ScopedContext.mapAtoms f within) id sign (f a) := by
  simp [scopedContractionSource, ScopedContext.map_fill, ScopedFormula.mapAtoms]

/-- The contracted target has precisely the same transformed structural
path as its source. -/
theorem map_scopedContractionTarget {A : Type u} {B : Type v}
    (f : A → B) (outer within : ScopedContext A)
    (id : Nat) (sign : Bool) (a : A) :
    ScopedFormula.mapAtoms f
      (scopedContractionTarget outer within id sign a) =
    scopedContractionTarget (ScopedContext.mapAtoms f outer)
      (ScopedContext.mapAtoms f within) id sign (f a) := by
  simp [scopedContractionTarget, ScopedContext.map_fill, ScopedFormula.mapAtoms]

namespace ScopedFO

open FirstOrder

/-- The universal-closure semantics of an NNF formula with explicit marks. -/
def UniversallyTrue
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (φ : ScopedFormula (Atom Func Pred)) : Prop :=
  FirstOrder.UniversallyTrue I (ScopedFormula.erase φ)

/-- Uniform term substitution into the entire marked state, including every
ancestor literal and every branch that shares its variables. -/
def subst {Func : Type u} {Pred : Type v}
    (θ : Nat → Term Func)
    (φ : ScopedFormula (Atom Func Pred)) : ScopedFormula (Atom Func Pred) :=
  ScopedFormula.mapAtoms (Atom.subst θ) φ

/-- Evaluation of substituted marked formulas agrees with evaluation in the
transformed environment, by the independently proved v4 semantic lemma. -/
theorem eval_subst
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (σ : Nat → D)
    (θ : Nat → Term Func) (φ : ScopedFormula (Atom Func Pred)) :
    ScopedFormula.eval (Atom.eval I σ) (subst θ φ) =
      ScopedFormula.eval
        (Atom.eval I (Term.substitutedEnv I.function σ θ)) φ := by
  unfold ScopedFormula.eval subst
  rw [ScopedFormula.erase_mapAtoms]
  exact FirstOrder.eval_formula_subst I σ θ (ScopedFormula.erase φ)

/-- Universal closure is preserved by EVERY uniform first-order substitution;
this includes variable renaming as a special case. -/
theorem universal_instantiation
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (θ : Nat → Term Func)
    (φ : ScopedFormula (Atom Func Pred))
    (h : UniversallyTrue I φ) :
    UniversallyTrue I (subst θ φ) := by
  intro σ
  -- UniversallyTrue unfolds to Formula.eval of the erased syntax.
  -- The substitution lemma is stated using ScopedFormula.eval.
  change ScopedFormula.eval (Atom.eval I σ) (subst θ φ)
  rw [eval_subst I σ θ φ]
  exact h (Term.substitutedEnv I.function σ θ)

/-- The mark list and therefore the distinctness of mark IDs are unchanged. -/
theorem subst_ids
    {Func : Type u} {Pred : Type v}
    (θ : Nat → Term Func)
    (φ : ScopedFormula (Atom Func Pred)) :
    ScopedFormula.ids (subst θ φ) = ScopedFormula.ids φ :=
  ScopedFormula.ids_mapAtoms (Atom.subst θ) φ

/-- Uniformly substitute and unify the two (possibly different) atoms
selected by a marked expansion. No MGU existence is postulated. -/
theorem marked_after_unification
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (θ : Nat → Term Func)
    (host visitor : ScopedContext (Atom Func Pred))
    (id : Nat) (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b)
    (hh : UniversallyTrue I (host.fill (.lit sign a)))
    (hv : UniversallyTrue I (visitor.fill (.lit (!sign) b))) :
    UniversallyTrue I
      (subst θ (host.fill (.mark id sign a (visitor.fill .falsum)))) := by
  intro σ
  have hhθ := (universal_instantiation I θ _ hh) σ
  have hvθ := (universal_instantiation I θ _ hv) σ
  have hh' : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) host).fill
        (.lit sign (Atom.subst θ a))) := by
    simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hhθ
  have hv0 : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) visitor).fill
        (.lit (!sign) (Atom.subst θ b))) := by
    simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hvθ
  have hv' : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) visitor).fill
        (.lit (!sign) (Atom.subst θ a))) := by
    simpa only [hUnifier] using hv0
  have hr := Scoped.marked_step_sound (Atom.eval I σ) id
    (ScopedContext.mapAtoms (Atom.subst θ) host)
    (ScopedContext.mapAtoms (Atom.subst θ) visitor)
    sign (Atom.subst θ a) hh' hv'
  simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hr

/-- An unmarked step with first-order unification in the same scoped syntax. -/
theorem unmarked_after_unification
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (θ : Nat → Term Func)
    (host visitor : ScopedContext (Atom Func Pred))
    (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b)
    (hh : UniversallyTrue I (host.fill (.lit sign a)))
    (hv : UniversallyTrue I (visitor.fill (.lit (!sign) b))) :
    UniversallyTrue I
      (subst θ (host.fill (visitor.fill .falsum))) := by
  intro σ
  have hhθ := (universal_instantiation I θ _ hh) σ
  have hvθ := (universal_instantiation I θ _ hv) σ
  have hh' : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) host).fill
        (.lit sign (Atom.subst θ a))) := by
    simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hhθ
  have hv0 : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) visitor).fill
        (.lit (!sign) (Atom.subst θ b))) := by
    simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hvθ
  have hv' : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) visitor).fill
        (.lit (!sign) (Atom.subst θ a))) := by
    simpa only [hUnifier] using hv0
  have hr := Scoped.unmarked_step_sound (Atom.eval I σ)
    (ScopedContext.mapAtoms (Atom.subst θ) host)
    (ScopedContext.mapAtoms (Atom.subst θ) visitor)
    sign (Atom.subst θ a) hh' hv'
  simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hr

/-- Contraction is legal only within the selected mark's continuation.
After a whole-state unifier makes the complementary atoms equal, the same
scope witness and mark identity remain valid. -/
theorem contraction_after_unification
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (θ : Nat → Term Func)
    (outer within : ScopedContext (Atom Func Pred))
    (id : Nat) (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b)
    (hSource : UniversallyTrue I
      (subst θ (outer.fill (.mark id sign a
        (within.fill (.lit (!sign) b)))))) :
    UniversallyTrue I
      (subst θ (outer.fill (.mark id sign a
        (within.fill .falsum)))) := by
  intro σ
  have hs := hSource σ
  have hs0 : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) outer).fill
        (.mark id sign (Atom.subst θ a)
          ((ScopedContext.mapAtoms (Atom.subst θ) within).fill
            (.lit (!sign) (Atom.subst θ b))))) := by
    simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill, ScopedFormula.mapAtoms] using hs
  have hs' : ScopedFormula.eval (Atom.eval I σ)
      ((ScopedContext.mapAtoms (Atom.subst θ) outer).fill
        (.mark id sign (Atom.subst θ a)
          ((ScopedContext.mapAtoms (Atom.subst θ) within).fill
            (.lit (!sign) (Atom.subst θ a))))) := by
    simpa only [hUnifier] using hs0
  have ht := (scoped_contraction_equiv (Atom.eval I σ)
    (ScopedContext.mapAtoms (Atom.subst θ) outer)
    (ScopedContext.mapAtoms (Atom.subst θ) within)
    id sign (Atom.subst θ a)).mp hs'
  simpa only [ScopedFormula.eval, subst, ScopedContext.map_fill,
    ScopedFormula.mapAtoms, scopedContractionTarget] using ht

/-- A single first-order calculus with tagged marks and explicitly scoped
unification and contraction. Each rule carries enough data to be checked
independently of any search procedure or Prolog code. -/
inductive Derives {Func : Type u} {Pred : Type v}
    (Γ : ScopedFormula (Atom Func Pred) → Prop) :
    ScopedFormula (Atom Func Pred) → Prop where
  | given (φ) (hφ : Γ φ) : Derives Γ φ
  | instantiate (θ : Nat → Term Func) (φ) :
      Derives Γ φ → Derives Γ (subst θ φ)
  | unmarked (θ : Nat → Term Func)
      (host visitor : ScopedContext (Atom Func Pred))
      (sign : Bool) (a b : Atom Func Pred)
      (unifies : Atom.subst θ a = Atom.subst θ b) :
      Derives Γ (host.fill (.lit sign a)) →
      Derives Γ (visitor.fill (.lit (!sign) b)) →
      Derives Γ (subst θ (host.fill (visitor.fill .falsum)))
  | marked (θ : Nat → Term Func)
      (id : Nat) (host visitor : ScopedContext (Atom Func Pred))
      (sign : Bool) (a b : Atom Func Pred)
      (unifies : Atom.subst θ a = Atom.subst θ b)
      (fresh : id ∉
        (ScopedFormula.ids (host.fill (.lit sign a)) ++
         ScopedFormula.ids (visitor.fill (.lit (!sign) b)))) :
      Derives Γ (host.fill (.lit sign a)) →
      Derives Γ (visitor.fill (.lit (!sign) b)) →
      Derives Γ (subst θ
        (host.fill (.mark id sign a (visitor.fill .falsum))))
  | contract (θ : Nat → Term Func)
      (outer within : ScopedContext (Atom Func Pred))
      (id : Nat) (sign : Bool) (a b : Atom Func Pred)
      (unifies : Atom.subst θ a = Atom.subst θ b) :
      Derives Γ (subst θ
        (outer.fill (.mark id sign a (within.fill (.lit (!sign) b))))) →
      Derives Γ (subst θ
        (outer.fill (.mark id sign a (within.fill .falsum))))
  | reduce (outer : ScopedContext (Atom Func Pred))
      (id : Nat) (sign : Bool) (a : Atom Func Pred) :
      Derives Γ (outer.fill (.mark id sign a .falsum)) →
      Derives Γ (outer.fill .falsum)

/-- Induction on the entire finite proof tree in the first-order calculus.
Soundness is proved, not postulated: each rule reduces to a prior v7 result
and the first-order substitution lemma. -/
theorem derives_sound
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (Γ : ScopedFormula (Atom Func Pred) → Prop)
    (hΓ : ∀ φ, Γ φ → UniversallyTrue I φ)
    {φ : ScopedFormula (Atom Func Pred)} (h : Derives Γ φ) :
    UniversallyTrue I φ := by
  induction h with
  | given φ hφ => exact hΓ φ hφ
  | instantiate θ φ _ ih =>
      exact universal_instantiation I θ φ ih
  | unmarked θ host visitor sign a b unifies _ _ ihHost ihVisitor =>
      exact unmarked_after_unification I θ host visitor sign a b
        unifies ihHost ihVisitor
  | marked θ id host visitor sign a b unifies fresh _ _ ihHost ihVisitor =>
      exact marked_after_unification I θ host visitor id sign a b
        unifies ihHost ihVisitor
  | contract θ outer within id sign a b unifies _ ih =>
      exact contraction_after_unification I θ outer within id sign a b
        unifies ih
  | reduce outer id sign a _ ih =>
      intro σ
      exact (scoped_reduction_equiv (Atom.eval I σ) outer id sign a).mp
        (ih σ)

/-- If a derivation reaches bottom, no nonempty-domain first-order
interpretation can satisfy all its premises under universal closure. -/
theorem refutation_excludes_model
    {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D]
    (Γ : ScopedFormula (Atom Func Pred) → Prop)
    (hRef : Derives Γ (.falsum : ScopedFormula (Atom Func Pred))) :
    ¬ (∃ I : Interpretation Func Pred D,
        ∀ φ, Γ φ → UniversallyTrue I φ) := by
  intro ⟨I, hΓ⟩
  have hf := derives_sound I Γ hΓ hRef
  classical
  have inhabitant : D := Classical.choice inferInstance
  exact hf (fun _ => inhabitant)

end ScopedFO
end MSEL
