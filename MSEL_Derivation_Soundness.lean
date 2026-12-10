import MSEL_Marked_Contraction

/-!
# Soundness of finite derivations in the currently formalized MSEL fragment

This inductive relation contains only operations for which the project has
already established first-order, universally closed soundness:
* a formula from the initial base;
* unmarked literal elimination after a unifying term substitution;
* marked expansion after a unifying term substitution;
* a contraction inside the continuation of the selected ancestor;
* the Boolean simplification `[L] ∧ ⊥ = ⊥` in a positive context.

It is a SOUND FRAGMENT, not yet a full definition of every admissible MSEL
step. In particular, mark identities/records, the complete simplification
calculus, operational NNF translation, and preprocessing are not modeled.

The theorem below is NOT the assertion that this relation is complete.
It states only that its derivations cannot produce false from true premises.
-/

namespace MSEL.FirstOrder

universe u v w

/-- A formal proof sequence for the subset of MSEL operations already
    semantically justified. `Γ` is a predicate encoding the initial base. -/
inductive Derives {Func : Type u} {Pred : Type v}
    (Γ : Formula (Atom Func Pred) → Prop) :
    Formula (Atom Func Pred) → Prop where
  | given (φ : Formula (Atom Func Pred)) (hφ : Γ φ) :
      Derives Γ φ
  | unmarked
      (θ : Nat → Term Func)
      (host visitor : Context (Atom Func Pred))
      (sign : Bool) (a b : Atom Func Pred)
      (hUnifier : Atom.subst θ a = Atom.subst θ b) :
      Derives Γ (host.fill (.lit sign a)) →
      Derives Γ (visitor.fill (.lit (!sign) b)) →
      Derives Γ (Formula.mapAtoms (Atom.subst θ)
        (eliminate host visitor))
  | marked
      (θ : Nat → Term Func)
      (host visitor : Context (Atom Func Pred))
      (sign : Bool) (a b : Atom Func Pred)
      (hUnifier : Atom.subst θ a = Atom.subst θ b) :
      Derives Γ (host.fill (.lit sign a)) →
      Derives Γ (visitor.fill (.lit (!sign) b)) →
      Derives Γ (Formula.mapAtoms (Atom.subst θ)
        (expandMarked host visitor sign a))
  | contract
      (outer within : Context (Atom Func Pred))
      (sign : Bool) (a : Atom Func Pred) :
      Derives Γ (outer.fill
        (.conj (.lit sign a) (within.fill (.lit (!sign) a)))) →
      Derives Γ (outer.fill
        (.conj (.lit sign a) (within.fill .falsum)))
  | reduce
      (outer : Context (Atom Func Pred))
      (sign : Bool) (a : Atom Func Pred) :
      Derives Γ (outer.fill (.conj (.lit sign a) .falsum)) →
      Derives Γ (outer.fill .falsum)

/-- Induction on the derivation certifies every finite sequence of the
    five rules above. No soundness assumption about MSEL is used. -/
theorem derives_sound
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (Γ : Formula (Atom Func Pred) → Prop)
    (hΓ : ∀ φ, Γ φ → UniversallyTrue I φ)
    {φ : Formula (Atom Func Pred)} (h : Derives Γ φ) :
    UniversallyTrue I φ := by
  induction h with
  | given φ hφ =>
      exact hΓ φ hφ
  | unmarked θ host visitor sign a b hUnifier _ _ ihHost ihVisitor =>
      exact soundness_unmarked_universally_closed I θ
        host visitor sign a b hUnifier ihHost ihVisitor
  | marked θ host visitor sign a b hUnifier _ _ ihHost ihVisitor =>
      exact soundness_marked_universally_closed I θ
        host visitor sign a b hUnifier ihHost ihVisitor
  | contract outer within sign a _ ih =>
      intro σ
      exact (MSEL.contraction_in_outer_context
        (Atom.eval I σ) outer within sign a).mp (ih σ)
  | reduce outer sign a _ ih =>
      intro σ
      exact (MSEL.marked_false_reduction
        (Atom.eval I σ) outer sign a).mp (ih σ)

/-- A refutation in this fragment rules out an interpretation with
    nonempty domain satisfying all of the original premises. -/
theorem refutation_excludes_model
    {Func : Type u} {Pred : Type v} {D : Type w}
    [Nonempty D]
    (I : Interpretation Func Pred D)
    (Γ : Formula (Atom Func Pred) → Prop)
    (hRef : Derives Γ (.falsum : Formula (Atom Func Pred))) :
    ¬ (∀ φ, Γ φ → UniversallyTrue I φ) := by
  intro hΓ
  have hFalse : UniversallyTrue I
      (.falsum : Formula (Atom Func Pred)) :=
    derives_sound I Γ hΓ hRef
  exact hFalse (fun _ => Classical.choice (inferInstance : Nonempty D))

end MSEL.FirstOrder
