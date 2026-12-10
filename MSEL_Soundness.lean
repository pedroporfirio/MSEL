/-!
# MSEL — soundness of literal elimination in negation normal form

A formalization of the propositional core of Theorem 6.2 (Chapter 6).
The host and visitor are formula contexts with a distinguished positive
literal occurrence. A valuation interprets atoms; the context constructors
preserve the positive occurrence through conjunctions and disjunctions.

This development does NOT yet formalize first-order terms, unification,
Skolemization, the NNF correspondence theorem, or the marked calculus.
-/

namespace MSEL

universe u

inductive Formula (Atom : Type u) where
  | lit : Bool → Atom → Formula Atom
  | falsum : Formula Atom
  | verum : Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom
  deriving Repr

namespace Formula

def litTruth {Atom : Type u} (ρ : Atom → Prop) (sign : Bool) (a : Atom) : Prop :=
  if sign then ρ a else ¬ ρ a

def eval {Atom : Type u} (ρ : Atom → Prop) : Formula Atom → Prop
  | .lit sign a => litTruth ρ sign a
  | .falsum => False
  | .verum => True
  | .conj x y => eval ρ x ∧ eval ρ y
  | .disj x y => eval ρ x ∨ eval ρ y

end Formula

/-- A formula with exactly one distinguished positive-position hole. -/
inductive Context (Atom : Type u) where
  | hole : Context Atom
  | conjLeft : Context Atom → Formula Atom → Context Atom
  | conjRight : Formula Atom → Context Atom → Context Atom
  | disjLeft : Context Atom → Formula Atom → Context Atom
  | disjRight : Formula Atom → Context Atom → Context Atom

namespace Context

def fill {Atom : Type u} : Context Atom → Formula Atom → Formula Atom
  | .hole, replacement => replacement
  | .conjLeft c other, replacement => .conj (fill c replacement) other
  | .conjRight other c, replacement => .conj other (fill c replacement)
  | .disjLeft c other, replacement => .disj (fill c replacement) other
  | .disjRight other c, replacement => .disj other (fill c replacement)

/-- Positive formula contexts preserve semantic implication. -/
theorem monotone {Atom : Type u} (ρ : Atom → Prop)
    (c : Context Atom) (x y : Formula Atom)
    (hxy : Formula.eval ρ x → Formula.eval ρ y) :
    Formula.eval ρ (fill c x) → Formula.eval ρ (fill c y) := by
  induction c with
  | hole =>
      exact hxy
  | conjLeft c other ih =>
      intro h
      exact ⟨ih h.1, h.2⟩
  | conjRight other c ih =>
      intro h
      exact ⟨h.1, ih h.2⟩
  | disjLeft c other ih =>
      intro h
      cases h with
      | inl hc => exact Or.inl (ih hc)
      | inr ho => exact Or.inr ho
  | disjRight other c ih =>
      intro h
      cases h with
      | inl ho => exact Or.inl ho
      | inr hc => exact Or.inr (ih hc)

end Context

/-- Opposite signs on the same atom cannot simultaneously be true. -/
theorem complementary_literals {Atom : Type u}
    (ρ : Atom → Prop) (sign : Bool) (a : Atom) :
    Formula.litTruth ρ sign a →
    Formula.litTruth ρ (!sign) a → False := by
  cases sign with
  | false =>
      intro hn hp
      exact hn hp
  | true =>
      intro hp hn
      exact hn hp

/-- Mathematical MSEL unmarked elimination at complementary selected occurrences. -/
def eliminate {Atom : Type u} (host visitor : Context Atom) : Formula Atom :=
  host.fill (visitor.fill .falsum)

/--
Propositional core of Theorem 6.2.

For ANY positive host and visitor occurrence contexts, either polarity,
and ANY valuation, the premises entail the unmarked MSEL conclusion.
No MSEL soundness axiom is assumed.
-/
theorem soundness_nnf {Atom : Type u} (ρ : Atom → Prop)
    (host visitor : Context Atom) (sign : Bool) (a : Atom) :
    Formula.eval ρ (host.fill (.lit sign a)) →
    Formula.eval ρ (visitor.fill (.lit (!sign) a)) →
    Formula.eval ρ (eliminate host visitor) := by
  classical
  intro hh hv
  by_cases hL : Formula.litTruth ρ sign a
  · have hn : Formula.litTruth ρ (!sign) a → False :=
      complementary_literals ρ sign a hL
    have hvReduced : Formula.eval ρ (visitor.fill .falsum) :=
      Context.monotone ρ visitor (.lit (!sign) a) .falsum hn hv
    exact Context.monotone ρ host (.lit sign a)
      (visitor.fill .falsum) (fun _ => hvReduced) hh
  · exact Context.monotone ρ host (.lit sign a)
      (visitor.fill .falsum) (fun hl => False.elim (hL hl)) hh

/-- The same statement as a universal semantic consequence. -/
theorem soundness_all_valuations {Atom : Type u}
    (host visitor : Context Atom) (sign : Bool) (a : Atom) :
    ∀ ρ : Atom → Prop,
      Formula.eval ρ (host.fill (.lit sign a)) →
      Formula.eval ρ (visitor.fill (.lit (!sign) a)) →
      Formula.eval ρ (eliminate host visitor) := by
  intro ρ
  exact soundness_nnf ρ host visitor sign a

end MSEL
