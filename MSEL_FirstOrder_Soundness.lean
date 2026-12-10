import MSEL_Soundness

/-!
# MSEL: first-order schematic soundness of unmarked literal elimination

This file extends `MSEL_Soundness.lean` with explicit first-order term syntax,
atom syntax, substitutions of terms for variables, and a general theorem that
ANY unifier of the two selected atoms makes MSEL's inference semantically sound.

It does not assume the soundness of MSEL as an axiom. It uses a syntactic
substitution function and the already proved positive-context soundness lemma.

Scope: the conclusion is validity of the *substituted* inference for arbitrary
truth assignments to atoms. Connecting this directly to semantic consequence
from universally quantified original first-order premises requires the usual
substitution/valuation lemma; that additional theorem is not claimed here.

Not yet included: NNF correspondence (Theorem 6.1), full marked simplification,
existence/computation of MGUs, and a verified Prolog implementation.
-/

namespace MSEL

universe u v

namespace Formula

/-- Uniform replacement of atoms, preserving all Boolean structure. -/
def mapAtoms {A : Type u} {B : Type v} (f : A → B) : Formula A → Formula B
  | .lit sign a => .lit sign (f a)
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (mapAtoms f x) (mapAtoms f y)
  | .disj x y => .disj (mapAtoms f x) (mapAtoms f y)

end Formula

namespace Context

/-- The same atom replacement on a formula with a selected occurrence. -/
def mapAtoms {A : Type u} {B : Type v} (f : A → B) : Context A → Context B
  | .hole => .hole
  | .conjLeft c x => .conjLeft (mapAtoms f c) (Formula.mapAtoms f x)
  | .conjRight x c => .conjRight (Formula.mapAtoms f x) (mapAtoms f c)
  | .disjLeft c x => .disjLeft (mapAtoms f c) (Formula.mapAtoms f x)
  | .disjRight x c => .disjRight (Formula.mapAtoms f x) (mapAtoms f c)

/-- Replacing atoms commutes with plugging a formula in the selected place. -/
theorem map_fill {A : Type u} {B : Type v}
    (f : A → B) (c : Context A) (x : Formula A) :
    Formula.mapAtoms f (fill c x) =
      fill (mapAtoms f c) (Formula.mapAtoms f x) := by
  induction c with
  | hole =>
      rfl
  | conjLeft c other ih =>
      simp [fill, mapAtoms, Formula.mapAtoms, ih]
  | conjRight other c ih =>
      simp [fill, mapAtoms, Formula.mapAtoms, ih]
  | disjLeft c other ih =>
      simp [fill, mapAtoms, Formula.mapAtoms, ih]
  | disjRight other c ih =>
      simp [fill, mapAtoms, Formula.mapAtoms, ih]

end Context

/--
Soundness of MSEL under any uniform atom substitution that makes the two
selected atoms equal. Unification is captured by the explicit equality
`f a = f b`; there is no hidden assertion that the unifier can be found.
-/
theorem soundness_after_atom_substitution
    {A : Type u} {B : Type v}
    (f : A → B) (ρ : B → Prop)
    (host visitor : Context A) (sign : Bool) (a b : A)
    (hUnifier : f a = f b) :
    Formula.eval ρ
        (Formula.mapAtoms f (host.fill (.lit sign a))) →
    Formula.eval ρ
        (Formula.mapAtoms f (visitor.fill (.lit (!sign) b))) →
    Formula.eval ρ
        (Formula.mapAtoms f (eliminate host visitor)) := by
  intro hh hv
  have hh' :
      Formula.eval ρ
        ((Context.mapAtoms f host).fill (.lit sign (f a))) := by
    simpa only [Context.map_fill, Formula.mapAtoms] using hh
  have hv' :
      Formula.eval ρ
        ((Context.mapAtoms f visitor).fill (.lit (!sign) (f a))) := by
    have hv0 :
        Formula.eval ρ
          ((Context.mapAtoms f visitor).fill (.lit (!sign) (f b))) := by
      simpa only [Context.map_fill, Formula.mapAtoms] using hv
    simpa only [hUnifier] using hv0
  have hr := soundness_nnf ρ (Context.mapAtoms f host)
    (Context.mapAtoms f visitor) sign (f a) hh' hv'
  unfold eliminate at hr ⊢
  simpa only [Context.map_fill, Formula.mapAtoms] using hr


/-- The expanded host retains the selected literal as an ancestor mark.
The mark carries occurrence metadata but has the same truth value as the literal. -/
def expandMarked {A : Type u}
    (host visitor : Context A) (sign : Bool) (a : A) : Formula A :=
  host.fill (.conj (.lit sign a) (visitor.fill .falsum))

/-- Soundness of marked expansion, before contraction/reduction. -/
theorem soundness_marked_nnf {A : Type u}
    (ρ : A → Prop) (host visitor : Context A) (sign : Bool) (a : A) :
    Formula.eval ρ (host.fill (.lit sign a)) →
    Formula.eval ρ (visitor.fill (.lit (!sign) a)) →
    Formula.eval ρ (expandMarked host visitor sign a) := by
  classical
  intro hh hv
  by_cases hl : Formula.litTruth ρ sign a
  · have contra : Formula.litTruth ρ (!sign) a → False :=
      complementary_literals ρ sign a hl
    have reduced : Formula.eval ρ (visitor.fill .falsum) :=
      Context.monotone ρ visitor (.lit (!sign) a) .falsum contra hv
    exact Context.monotone ρ host (.lit sign a)
      (.conj (.lit sign a) (visitor.fill .falsum))
      (fun _ => ⟨hl, reduced⟩) hh
  · exact Context.monotone ρ host (.lit sign a)
      (.conj (.lit sign a) (visitor.fill .falsum))
      (fun h => False.elim (hl h)) hh

/-- Marked expansion is sound after any unifying atom substitution. -/
theorem soundness_marked_after_atom_substitution
    {A : Type u} {B : Type v}
    (f : A → B) (ρ : B → Prop)
    (host visitor : Context A) (sign : Bool) (a b : A)
    (hUnifier : f a = f b) :
    Formula.eval ρ
        (Formula.mapAtoms f (host.fill (.lit sign a))) →
    Formula.eval ρ
        (Formula.mapAtoms f (visitor.fill (.lit (!sign) b))) →
    Formula.eval ρ
        (Formula.mapAtoms f (expandMarked host visitor sign a)) := by
  intro hh hv
  have hh' :
      Formula.eval ρ
        ((Context.mapAtoms f host).fill (.lit sign (f a))) := by
    simpa only [Context.map_fill, Formula.mapAtoms] using hh
  have hv' :
      Formula.eval ρ
        ((Context.mapAtoms f visitor).fill (.lit (!sign) (f a))) := by
    have hv0 :
        Formula.eval ρ
          ((Context.mapAtoms f visitor).fill (.lit (!sign) (f b))) := by
      simpa only [Context.map_fill, Formula.mapAtoms] using hv
    simpa only [hUnifier] using hv0
  have hr := soundness_marked_nnf ρ (Context.mapAtoms f host)
    (Context.mapAtoms f visitor) sign (f a) hh' hv'
  unfold expandMarked at hr ⊢
  simpa only [Context.map_fill, Formula.mapAtoms] using hr

namespace FirstOrder

/-! An unsorted first-order signature: function and predicate symbols have
finite argument lists. Fixed-arity well-formedness is orthogonal to soundness. -/

/-- First-order terms with finite (possibly empty) argument lists. -/
inductive Term (Func : Type u) where
  | var : Nat → Term Func
  | app : Func → List (Term Func) → Term Func
  deriving Repr

namespace Term

/-- Simultaneous term substitution (capture avoidance is unnecessary in NNF
quantifier-free formulas, as in the post-Skolemization inference phase). -/
def subst {Func : Type u} (θ : Nat → Term Func) : Term Func → Term Func
  | .var x => θ x
  | .app f args => .app f (args.map (subst θ))

end Term

/-- First-order atoms, retaining predicate symbol and term arguments. -/
structure Atom (Func : Type u) (Pred : Type v) where
  pred : Pred
  args : List (Term Func)
  deriving Repr

namespace Atom

/-- Atom obtained by applying one term substitution to all arguments. -/
def subst {Func : Type u} {Pred : Type v}
    (θ : Nat → Term Func) (a : Atom Func Pred) : Atom Func Pred :=
  ⟨a.pred, a.args.map (Term.subst θ)⟩

end Atom

/--
First-order instance of the soundness theorem.

The equality hypothesis is precisely what the unification step must
establish. The proof needs only that θ is a unifier, not that it is most general.
Every valuation of the substituted atoms satisfies the conclusion when it
satisfies the substituted premises.
-/
theorem soundness_after_term_unification
    {Func : Type u} {Pred : Type v}
    (θ : Nat → Term Func)
    (ρ : Atom Func Pred → Prop)
    (host visitor : Context (Atom Func Pred))
    (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b) :
    Formula.eval ρ
        (Formula.mapAtoms (Atom.subst θ) (host.fill (.lit sign a))) →
    Formula.eval ρ
        (Formula.mapAtoms (Atom.subst θ) (visitor.fill (.lit (!sign) b))) →
    Formula.eval ρ
        (Formula.mapAtoms (Atom.subst θ) (eliminate host visitor)) := by
  exact soundness_after_atom_substitution (Atom.subst θ)
    ρ host visitor sign a b hUnifier


/-- First-order marked expansion under a term substitution that unifies the
selected occurrences. This does not yet certify all contraction rules. -/
theorem soundness_marked_after_term_unification
    {Func : Type u} {Pred : Type v}
    (θ : Nat → Term Func)
    (ρ : Atom Func Pred → Prop)
    (host visitor : Context (Atom Func Pred))
    (sign : Bool) (a b : Atom Func Pred)
    (hUnifier : Atom.subst θ a = Atom.subst θ b) :
    Formula.eval ρ
        (Formula.mapAtoms (Atom.subst θ) (host.fill (.lit sign a))) →
    Formula.eval ρ
        (Formula.mapAtoms (Atom.subst θ) (visitor.fill (.lit (!sign) b))) →
    Formula.eval ρ
        (Formula.mapAtoms (Atom.subst θ) (expandMarked host visitor sign a)) := by
  exact soundness_marked_after_atom_substitution (Atom.subst θ)
    ρ host visitor sign a b hUnifier

end FirstOrder
end MSEL
