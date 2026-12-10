import MSEL_Raw_NNF
import MSEL_FirstOrder_Soundness

/-!
# MSEL - a first operational bridge for the marked [//] rule (Theorem 6.1)

This module models one IDENTIFIED literal occurrence in the original Boolean
syntax, with all possible paths through negation and implication.  The mark is
ERASED in this first bridge: the literal's Boolean value is retained, but mark
identities, nested continuations and proof annotations are not yet encoded.

The two identities proved below are STRUCTURAL equalities of NNF formulas,
not just equivalences of their truth values.  They follow Definition 4.3,
understood with local polarity adjustment for a selected occurrence.

This module does not assert that the complete MSEL Theorem 6.1 (including
mark annotations, contraction records and substitutions) has been formalized.
-/

namespace MSEL

universe u

/-- A one-hole context of the original (pre-NNF) syntax. Each constructor
    determines one unique selected occurrence. -/
inductive RawContext (A : Type u) where
  | hole : RawContext A
  | conjLeft : RawContext A → RawFormula A → RawContext A
  | conjRight : RawFormula A → RawContext A → RawContext A
  | disjLeft : RawContext A → RawFormula A → RawContext A
  | disjRight : RawFormula A → RawContext A → RawContext A
  | neg : RawContext A → RawContext A
  | implLeft : RawContext A → RawFormula A → RawContext A
  | implRight : RawFormula A → RawContext A → RawContext A

namespace RawContext

/-- Fill only the uniquely designated occurrence. -/
def fill {A : Type u} : RawContext A → RawFormula A → RawFormula A
  | .hole, replacement => replacement
  | .conjLeft c q, replacement => .conj (fill c replacement) q
  | .conjRight q c, replacement => .conj q (fill c replacement)
  | .disjLeft c q, replacement => .disj (fill c replacement) q
  | .disjRight q c, replacement => .disj q (fill c replacement)
  | .neg c, replacement => .neg (fill c replacement)
  | .implLeft c q, replacement => .impl (fill c replacement) q
  | .implRight q c, replacement => .impl q (fill c replacement)

/-- The effective *context* polarity on the designated occurrence.
    Negation and the antecedent of implication reverse polarity. -/
def polarity {A : Type u} : RawContext A → Bool → Bool
  | .hole, p => p
  | .conjLeft c _, p => polarity c p
  | .conjRight _ c, p => polarity c p
  | .disjLeft c _, p => polarity c p
  | .disjRight _ c, p => polarity c p
  | .neg c, p => polarity c (!p)
  | .implLeft c _, p => polarity c (!p)
  | .implRight _ c, p => polarity c p

/-- The effective sign of a selected literal: its written sign is reversed
    exactly when the enclosing context is negative. -/
def effectiveSign {A : Type u} (c : RawContext A) (p sign : Bool) : Bool :=
  if polarity c p then sign else !sign

/-- The one-hole NNF context corresponding to a source context.
    Both the order of subformulas and the selected occurrence are preserved. -/
def nnfContext {A : Type u} : RawContext A → Bool → Context A
  | .hole, _ => .hole
  | .conjLeft c q, p =>
      if p then .conjLeft (nnfContext c p) (RawFormula.nnf q p)
      else .disjLeft (nnfContext c p) (RawFormula.nnf q p)
  | .conjRight q c, p =>
      if p then .conjRight (RawFormula.nnf q p) (nnfContext c p)
      else .disjRight (RawFormula.nnf q p) (nnfContext c p)
  | .disjLeft c q, p =>
      if p then .disjLeft (nnfContext c p) (RawFormula.nnf q p)
      else .conjLeft (nnfContext c p) (RawFormula.nnf q p)
  | .disjRight q c, p =>
      if p then .disjRight (RawFormula.nnf q p) (nnfContext c p)
      else .conjRight (RawFormula.nnf q p) (nnfContext c p)
  | .neg c, p => nnfContext c (!p)
  | .implLeft c q, p =>
      if p then .disjLeft (nnfContext c false) (RawFormula.nnf q true)
      else .conjLeft (nnfContext c true) (RawFormula.nnf q false)
  | .implRight q c, p =>
      if p then .disjRight (RawFormula.nnf q false) (nnfContext c true)
      else .conjRight (RawFormula.nnf q true) (nnfContext c false)

/-- The basic occurrence preservation identity, for either polarity. -/
theorem nnf_fill {A : Type u} (c : RawContext A)
    (r : RawFormula A) (p : Bool) :
    RawFormula.nnf (fill c r) p =
      (nnfContext c p).fill (RawFormula.nnf r (polarity c p)) := by
  induction c generalizing p with
  | hole => rfl
  | conjLeft c q ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]
  | conjRight q c ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]
  | disjLeft c q ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]
  | disjRight q c ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]
  | neg c ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]
  | implLeft c q ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]
  | implRight q c ih =>
      cases p <;> simp [fill, nnfContext, polarity,
        RawFormula.nnf, Context.fill, ih]

/-- An occurrence's signed literal is preserved when passing to NNF. -/
theorem nnf_selected {A : Type u} (c : RawContext A)
    (sign : Bool) (a : A) :
    RawFormula.nnf (fill c (.lit sign a)) true =
      (nnfContext c true).fill (.lit (effectiveSign c true sign) a) := by
  rw [nnf_fill]
  cases h : polarity c true <;>
    simp [effectiveSign, RawFormula.nnf, h]

/-- Original unmarked //: substitute at the selected occurrence, negating
    the inserted text only in a negative context (Definition 2.15). -/
def unmarkedInsert {A : Type u} (c : RawContext A)
    (ω : RawFormula A) : RawFormula A :=
  fill c (if polarity c true then ω else .neg ω)

/-- Operational // commutes with NNF for the identified occurrence.
    This is equality of formula syntax, not just semantic equivalence. -/
theorem nnf_unmarked_insert {A : Type u} (c : RawContext A)
    (ω : RawFormula A) :
    RawFormula.nnf (unmarkedInsert c ω) true =
      (nnfContext c true).fill (RawFormula.nnf ω true) := by
  unfold unmarkedInsert
  rw [nnf_fill]
  cases h : polarity c true <;> simp [RawFormula.nnf, h]

/-- Boolean erasure of the marked [//] rule in Definition 4.3. The raw
    literal is retained as an ancestor.  Its mark *metadata* is not yet
    represented; only the original location and Boolean expression are. -/
def markedInsert {A : Type u} (c : RawContext A)
    (sign : Bool) (a : A) (ω : RawFormula A) : RawFormula A :=
  fill c (if polarity c true
    then .conj (.lit sign a) ω
    else .disj (.lit sign a) (.neg ω))

/-- Structural NNF correspondence for a single [//] occurrence, with the
    required change of connective and literal sign in a negative context. -/
theorem nnf_marked_insert {A : Type u} (c : RawContext A)
    (sign : Bool) (a : A) (ω : RawFormula A) :
    RawFormula.nnf (markedInsert c sign a ω) true =
      (nnfContext c true).fill
        (.conj (.lit (effectiveSign c true sign) a)
          (RawFormula.nnf ω true)) := by
  unfold markedInsert
  rw [nnf_fill]
  cases h : polarity c true <;>
    simp [effectiveSign, RawFormula.nnf, Context.fill, h]

/-- A single marked MSEL inference before contraction/reduction, with an
    explicitly chosen host occurrence and visitor occurrence. -/
def markedInference {A : Type u}
    (host visitor : RawContext A) (hostSign : Bool) (a : A) :
    RawFormula A :=
  markedInsert host hostSign a (unmarkedInsert visitor .falsum)

/-- Theorem 6.1, one-step marked expansion, Boolean-erased version.
    The equation connects the *original [//] operation* to the marked NNF
    expansion used by the independently proved soundness theorem. -/
theorem nnf_marked_inference {A : Type u}
    (host visitor : RawContext A) (sign : Bool) (a : A) :
    RawFormula.nnf (markedInference host visitor sign a) true =
      expandMarked (nnfContext host true) (nnfContext visitor true)
        (effectiveSign host true sign) a := by
  unfold markedInference
  rw [nnf_marked_insert, nnf_unmarked_insert]
  rfl

end RawContext

/-- Consequence for the source syntax of one marked inference: no soundness
    axiom is assumed.  The selected visitor and host occurrences must be
    complementary *after accounting for their source polarities*. -/
theorem raw_marked_sound
    {A : Type u} (ρ : A → Prop)
    (host visitor : RawContext A)
    (hostSign visitorSign : Bool) (a : A)
    (hComp : RawContext.effectiveSign visitor true visitorSign =
      !(RawContext.effectiveSign host true hostSign))
    (hh : RawFormula.eval ρ (host.fill (.lit hostSign a)))
    (hv : RawFormula.eval ρ (visitor.fill (.lit visitorSign a))) :
    RawFormula.eval ρ
      (RawContext.markedInference host visitor hostSign a) := by
  have hhNNF : Formula.eval ρ
      ((RawContext.nnfContext host true).fill
        (.lit (RawContext.effectiveSign host true hostSign) a)) := by
    rw [← RawContext.nnf_selected]
    exact (RawFormula.nnf_equivalent ρ _).2 hh
  have hvNNF0 : Formula.eval ρ
      ((RawContext.nnfContext visitor true).fill
        (.lit (RawContext.effectiveSign visitor true visitorSign) a)) := by
    rw [← RawContext.nnf_selected]
    exact (RawFormula.nnf_equivalent ρ _).2 hv
  have hvNNF : Formula.eval ρ
      ((RawContext.nnfContext visitor true).fill
        (.lit (!(RawContext.effectiveSign host true hostSign)) a)) := by
    simpa only [hComp] using hvNNF0
  have hResult : Formula.eval ρ
      (RawFormula.nnf
        (RawContext.markedInference host visitor hostSign a) true) := by
    rw [RawContext.nnf_marked_inference]
    exact soundness_marked_nnf ρ
      (RawContext.nnfContext host true)
      (RawContext.nnfContext visitor true)
      (RawContext.effectiveSign host true hostSign) a hhNNF hvNNF
  exact (RawFormula.nnf_equivalent ρ _).1 hResult

end MSEL
