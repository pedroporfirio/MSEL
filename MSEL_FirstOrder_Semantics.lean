import MSEL_FirstOrder_Soundness

/-!
# MSEL — semantic first-order soundness (Theorem 6.2, NNF case)

Extends MSEL_FirstOrder_Soundness with first-order interpretations,
variable environments, evaluation of terms and atoms, and a substitution
lemma. The conclusions are consequences of universally closed ORIGINAL
premises, not merely of premises after syntactic substitution.

No theorem of MSEL soundness is introduced as an axiom. This file concerns
quantifier-free formulas with implicit universal closure at the inference
stage, as assumed after Skolemization in the revised thesis.

Still outside the scope: Theorem 6.1 (correspondence with original syntax),
full marked contraction/reduction, standardization apart, and proof search.
This source must be compiled with Lean before claiming certification.
-/

namespace MSEL.FirstOrder

universe u v w

/-- Interpretation over a domain D. Function/predicate symbols receive
    interpretations for finite argument lists. Arity well-formedness, while
    desirable for a full signature calculus, is not needed for soundness. -/
structure Interpretation (Func : Type u) (Pred : Type v) (D : Type w) where
  function : Func → List D → D
  predicate : Pred → List D → Prop

namespace Term

/-- Semantics of a term in a first-order interpretation and environment. -/
def eval {Func : Type u} {D : Type w}
    (I : Func → List D → D) (σ : Nat → D) : Term Func → D
  | .var x => σ x
  | .app f args => I f (args.map (eval I σ))

/-- The environment obtained by evaluating a term substitution in σ. -/
def substitutedEnv {Func : Type u} {D : Type w}
    (I : Func → List D → D) (σ : Nat → D)
    (θ : Nat → Term Func) : Nat → D :=
  fun x => eval I σ (θ x)

/- Syntactic substitution commutes with evaluating a term.
   The auxiliary list lemma makes recursive arguments of functions explicit.
   This is an ordinary comment: a doc comment may not annotate `mutual`. -/
mutual
  theorem eval_subst {Func : Type u} {D : Type w}
      (I : Func → List D → D) (σ : Nat → D)
      (θ : Nat → Term Func) (t : Term Func) :
      eval I σ (subst θ t) = eval I (substitutedEnv I σ θ) t := by
    match t with
    | .var x =>
        simp only [subst, eval, substitutedEnv]
    | .app f args =>
        simpa only [subst, eval] using
          congrArg (I f) (eval_subst_list I σ θ args)

  theorem eval_subst_list {Func : Type u} {D : Type w}
      (I : Func → List D → D) (σ : Nat → D)
      (θ : Nat → Term Func) (ts : List (Term Func)) :
      (ts.map (subst θ)).map (eval I σ) =
        ts.map (eval I (substitutedEnv I σ θ)) := by
    match ts with
    | [] => rfl
    | t :: rest =>
        simp only [List.map_cons, eval_subst I σ θ t,
          eval_subst_list I σ θ rest]
end

end Term

namespace Atom

/-- Semantics of an atomic predicate (possibly with variables). -/
def eval {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (σ : Nat → D)
    (a : Atom Func Pred) : Prop :=
  I.predicate a.pred (a.args.map (Term.eval I.function σ))

/-- A substituted atom has the same truth value as the original atom under
    the environment transformed by the substitution. -/
theorem eval_subst {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (σ : Nat → D)
    (θ : Nat → Term Func) (a : Atom Func Pred) :
    eval I σ (subst θ a) =
      eval I (Term.substitutedEnv I.function σ θ) a := by
  change I.predicate a.pred
      ((a.args.map (Term.subst θ)).map (Term.eval I.function σ)) =
    I.predicate a.pred
      (a.args.map (Term.eval I.function
        (Term.substitutedEnv I.function σ θ)))
  exact congrArg (I.predicate a.pred)
    (Term.eval_subst_list I.function σ θ a.args)

end Atom

/-- Formula evaluation commutes with uniform substitution of first-order
    terms. This is the missing semantic bridge from version 2. -/
theorem eval_formula_subst
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D) (σ : Nat → D)
    (θ : Nat → Term Func) (φ : Formula (Atom Func Pred)) :
    Formula.eval (Atom.eval I σ)
        (Formula.mapAtoms (Atom.subst θ) φ) =
      Formula.eval
        (Atom.eval I (Term.substitutedEnv I.function σ θ)) φ := by
  induction φ with
  | lit sign a =>
      cases sign <;>
        simp [Formula.mapAtoms, Formula.eval, Formula.litTruth,
          Atom.eval_subst]
  | falsum =>
      rfl
  | verum =>
      rfl
  | conj x y ihx ihy =>
      simp only [Formula.mapAtoms, Formula.eval, ihx, ihy]
  | disj x y ihx ihy =>
      simp only [Formula.mapAtoms, Formula.eval, ihx, ihy]

/-- The semantic universal closure of a quantifier-free first-order formula.
    This is the intended interpretation of free variables at the MSEL
    inference stage (following Skolemization and standardization apart). -/
def UniversallyTrue
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (φ : Formula (Atom Func Pred)) : Prop :=
  ∀ σ : Nat → D, Formula.eval (Atom.eval I σ) φ

/-- Any uniform syntactic substitution of a universally true formula is
    universally true. No extra unification axiom is required. -/
theorem universal_instantiation
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (θ : Nat → Term Func) (φ : Formula (Atom Func Pred))
    (h : UniversallyTrue I φ) :
    UniversallyTrue I (Formula.mapAtoms (Atom.subst θ) φ) := by
  intro σ
  rw [eval_formula_subst I σ θ φ]
  exact h (Term.substitutedEnv I.function σ θ)

/-- First-order soundness of the UNMARKED MSEL step, deriving the
    universally closed substituted conclusion from the universally closed
    ORIGINAL premises. The unifier need not be most general. -/
theorem soundness_unmarked_universally_closed
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (θ : Nat → Term Func)
    (host visitor : Context (Atom Func Pred))
    (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b)
    (hHost : UniversallyTrue I (host.fill (.lit sign a)))
    (hVisitor : UniversallyTrue I (visitor.fill (.lit (!sign) b))) :
    UniversallyTrue I
      (Formula.mapAtoms (Atom.subst θ) (eliminate host visitor)) := by
  intro σ
  apply soundness_after_term_unification θ (Atom.eval I σ)
    host visitor sign a b hUnifier
  · exact universal_instantiation I θ
      (host.fill (.lit sign a)) hHost σ
  · exact universal_instantiation I θ
      (visitor.fill (.lit (!sign) b)) hVisitor σ

/-- The same universal-closure result for the marked EXPANSION stage.
    Marks are occurrence metadata and have no separate truth value.
    Contraction and reduction remain a distinct formalization obligation. -/
theorem soundness_marked_universally_closed
    {Func : Type u} {Pred : Type v} {D : Type w}
    (I : Interpretation Func Pred D)
    (θ : Nat → Term Func)
    (host visitor : Context (Atom Func Pred))
    (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b)
    (hHost : UniversallyTrue I (host.fill (.lit sign a)))
    (hVisitor : UniversallyTrue I (visitor.fill (.lit (!sign) b))) :
    UniversallyTrue I
      (Formula.mapAtoms (Atom.subst θ)
        (expandMarked host visitor sign a)) := by
  intro σ
  apply soundness_marked_after_term_unification θ (Atom.eval I σ)
    host visitor sign a b hUnifier
  · exact universal_instantiation I θ
      (host.fill (.lit sign a)) hHost σ
  · exact universal_instantiation I θ
      (visitor.fill (.lit (!sign) b)) hVisitor σ

end MSEL.FirstOrder
