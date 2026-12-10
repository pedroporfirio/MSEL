import MSEL_Operational_NNF
import MSEL_Marked_Contraction

/-!
# MSEL v7: explicit mark identities and structurally delimited scopes

A `ScopedFormula.mark id sign atom body` associates one ancestor literal with
exactly the subtree `body`. The tag carries an identity, while its logical
meaning is the conjunction `literal ∧ body` in negation normal form.

A `ScopedContext` is an inductively defined path to one occurrence, possibly
passing through the continuation of another mark. Thus contraction may only
act inside the body of the specifically selected mark; the rules do not permit
looking up a matching atom elsewhere in a formula.

This file is a PROPOSITIONAL marked calculus over abstract atoms, with an
exact one-step bridge to the Boolean-erased original-syntax rule of v6.
First-order unification, renaming, marks on original pre-NNF syntax, and the
full collection of Boolean simplifications remain separate obligations.
-/

namespace MSEL
universe u

inductive ScopedFormula (A : Type u) where
  | lit : Bool → A → ScopedFormula A
  | falsum : ScopedFormula A
  | verum : ScopedFormula A
  | conj : ScopedFormula A → ScopedFormula A → ScopedFormula A
  | disj : ScopedFormula A → ScopedFormula A → ScopedFormula A
  | mark : Nat → Bool → A → ScopedFormula A → ScopedFormula A
  deriving Repr

namespace ScopedFormula

/-- Erasing all mark identifiers preserves the Boolean meaning of the syntax. -/
def erase {A : Type u} : ScopedFormula A → Formula A
  | .lit s a => .lit s a
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (erase x) (erase y)
  | .disj x y => .disj (erase x) (erase y)
  | .mark _ s a body => .conj (.lit s a) (erase body)

/-- The semantics of a marked formula is exactly the semantics of its erasure. -/
def eval {A : Type u} (ρ : A → Prop) (f : ScopedFormula A) : Prop :=
  Formula.eval ρ (erase f)

/-- Embed an NNF formula, introducing no marks. -/
def ofFormula {A : Type u} : Formula A → ScopedFormula A
  | .lit s a => .lit s a
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (ofFormula x) (ofFormula y)
  | .disj x y => .disj (ofFormula x) (ofFormula y)

theorem erase_ofFormula {A : Type u} (f : Formula A) :
    erase (ofFormula f) = f := by
  induction f with
  | lit _ _ => rfl
  | falsum => rfl
  | verum => rfl
  | conj x y ihx ihy => simp [ofFormula, erase, ihx, ihy]
  | disj x y ihx ihy => simp [ofFormula, erase, ihx, ihy]

/-- All mark identities, including those in nested continuations. -/
def ids {A : Type u} : ScopedFormula A → List Nat
  | .lit _ _ => []
  | .falsum => []
  | .verum => []
  | .conj x y => ids x ++ ids y
  | .disj x y => ids x ++ ids y
  | .mark id _ _ body => id :: ids body

theorem ids_ofFormula {A : Type u} (f : Formula A) :
    ids (ofFormula f) = [] := by
  induction f with
  | lit _ _ => rfl
  | falsum => rfl
  | verum => rfl
  | conj x y ihx ihy => simp [ofFormula, ids, ihx, ihy]
  | disj x y ihx ihy => simp [ofFormula, ids, ihx, ihy]

end ScopedFormula

/-- A UNIQUE structural path to an occurrence, including continuation edges
    of existing marks. Unlike a search by matching literal text, the selected
    occurrence has an explicit location and cannot escape its enclosing mark. -/
inductive ScopedContext (A : Type u) where
  | hole : ScopedContext A
  | conjLeft : ScopedContext A → ScopedFormula A → ScopedContext A
  | conjRight : ScopedFormula A → ScopedContext A → ScopedContext A
  | disjLeft : ScopedContext A → ScopedFormula A → ScopedContext A
  | disjRight : ScopedFormula A → ScopedContext A → ScopedContext A
  | markBody : Nat → Bool → A → ScopedContext A → ScopedContext A

namespace ScopedContext

/-- Replacing exactly one subtree, preserving all enclosing marks. -/
def fill {A : Type u} : ScopedContext A → ScopedFormula A → ScopedFormula A
  | .hole, x => x
  | .conjLeft c y, x => .conj (fill c x) y
  | .conjRight y c, x => .conj y (fill c x)
  | .disjLeft c y, x => .disj (fill c x) y
  | .disjRight y c, x => .disj y (fill c x)
  | .markBody id sign a c, x => .mark id sign a (fill c x)

/-- Erase a context to a positive NNF context, retaining its exact hole. -/
def erase {A : Type u} : ScopedContext A → Context A
  | .hole => .hole
  | .conjLeft c y => .conjLeft (erase c) (ScopedFormula.erase y)
  | .conjRight y c => .conjRight (ScopedFormula.erase y) (erase c)
  | .disjLeft c y => .disjLeft (erase c) (ScopedFormula.erase y)
  | .disjRight y c => .disjRight (ScopedFormula.erase y) (erase c)
  | .markBody _ sign a c => .conjRight (.lit sign a) (erase c)

/-- Erasing tags commutes with replacement at the same designated position. -/
theorem erase_fill {A : Type u} (c : ScopedContext A)
    (x : ScopedFormula A) :
    ScopedFormula.erase (fill c x) =
      (erase c).fill (ScopedFormula.erase x) := by
  induction c with
  | hole => rfl
  | conjLeft c y ih => simp [fill, erase, ScopedFormula.erase, Context.fill, ih]
  | conjRight y c ih => simp [fill, erase, ScopedFormula.erase, Context.fill, ih]
  | disjLeft c y ih => simp [fill, erase, ScopedFormula.erase, Context.fill, ih]
  | disjRight y c ih => simp [fill, erase, ScopedFormula.erase, Context.fill, ih]
  | markBody id sign a c ih =>
      simp [fill, erase, ScopedFormula.erase, Context.fill, ih]

/-- An arbitrary original NNF context has a tag-free embedding. -/
def ofContext {A : Type u} : Context A → ScopedContext A
  | .hole => .hole
  | .conjLeft c y => .conjLeft (ofContext c) (ScopedFormula.ofFormula y)
  | .conjRight y c => .conjRight (ScopedFormula.ofFormula y) (ofContext c)
  | .disjLeft c y => .disjLeft (ofContext c) (ScopedFormula.ofFormula y)
  | .disjRight y c => .disjRight (ScopedFormula.ofFormula y) (ofContext c)

theorem erase_ofContext {A : Type u} (c : Context A) :
    erase (ofContext c) = c := by
  induction c with
  | hole => rfl
  | conjLeft c y ih => simp [ofContext, erase, ScopedFormula.erase_ofFormula, ih]
  | conjRight y c ih => simp [ofContext, erase, ScopedFormula.erase_ofFormula, ih]
  | disjLeft c y ih => simp [ofContext, erase, ScopedFormula.erase_ofFormula, ih]
  | disjRight y c ih => simp [ofContext, erase, ScopedFormula.erase_ofFormula, ih]

/-- All our structural contexts are monotone in the truth of their hole. -/
theorem monotone {A : Type u} (ρ : A → Prop)
    (c : ScopedContext A) (x y : ScopedFormula A)
    (hxy : ScopedFormula.eval ρ x → ScopedFormula.eval ρ y) :
    ScopedFormula.eval ρ (fill c x) →
    ScopedFormula.eval ρ (fill c y) := by
  have h := Context.monotone ρ (erase c)
    (ScopedFormula.erase x) (ScopedFormula.erase y) hxy
  simpa only [ScopedFormula.eval, erase_fill] using h

/-- Replacing a hole by expressions with the same mark IDs preserves the
    complete ordered identity list, even across nested marked continuations. -/
theorem ids_fill_congr {A : Type u} (c : ScopedContext A)
    (x y : ScopedFormula A)
    (hxy : ScopedFormula.ids x = ScopedFormula.ids y) :
    ScopedFormula.ids (fill c x) = ScopedFormula.ids (fill c y) := by
  induction c with
  | hole => exact hxy
  | conjLeft c z ih => simp [fill, ScopedFormula.ids, ih]
  | conjRight z c ih => simp [fill, ScopedFormula.ids, ih]
  | disjLeft c z ih => simp [fill, ScopedFormula.ids, ih]
  | disjRight z c ih => simp [fill, ScopedFormula.ids, ih]
  | markBody id sign a c ih => simp [fill, ScopedFormula.ids, ih]

/-- A mark-free surrounding context does not add mark identities. -/
theorem ids_ofContext_fill {A : Type u} (c : Context A)
    (x : ScopedFormula A) :
    ScopedFormula.ids (fill (ofContext c) x) = ScopedFormula.ids x := by
  induction c with
  | hole => rfl
  | conjLeft c y ih =>
      simp [ofContext, fill, ScopedFormula.ids, ScopedFormula.ids_ofFormula, ih]
  | conjRight y c ih =>
      simp [ofContext, fill, ScopedFormula.ids, ScopedFormula.ids_ofFormula, ih]
  | disjLeft c y ih =>
      simp [ofContext, fill, ScopedFormula.ids, ScopedFormula.ids_ofFormula, ih]
  | disjRight y c ih =>
      simp [ofContext, fill, ScopedFormula.ids, ScopedFormula.ids_ofFormula, ih]

end ScopedContext

namespace ScopedFormula

/-- The single-step marked expansion, with the actual mark identity retained. -/
def introduce {A : Type u} (id : Nat) (host visitor : Context A)
    (sign : Bool) (a : A) : ScopedFormula A :=
  (ScopedContext.ofContext host).fill
    (.mark id sign a (ofFormula (visitor.fill .falsum)))

/-- The labelled form erases EXACTLY to the previously verified NNF rule. -/
theorem erase_introduce {A : Type u} (id : Nat)
    (host visitor : Context A) (sign : Bool) (a : A) :
    erase (introduce id host visitor sign a) =
      expandMarked host visitor sign a := by
  unfold introduce expandMarked
  rw [ScopedContext.erase_fill, ScopedContext.erase_ofContext]
  simp only [erase, erase_ofFormula]

/-- Exactly the newly introduced ID occurs in a fresh marked expansion. -/
theorem ids_introduce {A : Type u} (id : Nat)
    (host visitor : Context A) (sign : Bool) (a : A) :
    ids (introduce id host visitor sign a) = [id] := by
  unfold introduce
  rw [ScopedContext.ids_ofContext_fill]
  simp [ids, ids_ofFormula]

/-- Soundness of the labelled expansion, without assuming mark soundness. -/
theorem introduce_sound {A : Type u} (ρ : A → Prop)
    (id : Nat) (host visitor : Context A) (sign : Bool) (a : A)
    (hh : Formula.eval ρ (host.fill (.lit sign a)))
    (hv : Formula.eval ρ (visitor.fill (.lit (!sign) a))) :
    eval ρ (introduce id host visitor sign a) := by
  change Formula.eval ρ (erase (introduce id host visitor sign a))
  rw [erase_introduce]
  exact soundness_marked_nnf ρ host visitor sign a hh hv

end ScopedFormula

/-- An explicit particular mark and a chosen complementary occurrence INSIDE
    that mark's body. `outer` may contain other marked continuations;
    `within` may contain nested marks, but its hole is inside this body. -/
def scopedContractionSource {A : Type u} (outer within : ScopedContext A)
    (id : Nat) (sign : Bool) (a : A) : ScopedFormula A :=
  outer.fill (.mark id sign a (within.fill (.lit (!sign) a)))

def scopedContractionTarget {A : Type u} (outer within : ScopedContext A)
    (id : Nat) (sign : Bool) (a : A) : ScopedFormula A :=
  outer.fill (.mark id sign a (within.fill .falsum))

/-- Soundness of contraction WITH a structural scope witness. -/
theorem scoped_contraction_equiv {A : Type u} (ρ : A → Prop)
    (outer within : ScopedContext A) (id : Nat)
    (sign : Bool) (a : A) :
    ScopedFormula.eval ρ (scopedContractionSource outer within id sign a) ↔
    ScopedFormula.eval ρ (scopedContractionTarget outer within id sign a) := by
  have h := contraction_in_outer_context ρ (ScopedContext.erase outer)
    (ScopedContext.erase within) sign a
  simpa only [ScopedFormula.eval, scopedContractionSource,
    scopedContractionTarget, ScopedContext.erase_fill, ScopedFormula.erase]
    using h

/-- Contraction neither introduces nor deletes ANY mark identity (including
    the selected mark's ID and all marks in other branches). -/
theorem scoped_contraction_preserves_ids {A : Type u}
    (outer within : ScopedContext A) (id : Nat)
    (sign : Bool) (a : A) :
    ScopedFormula.ids (scopedContractionSource outer within id sign a) =
    ScopedFormula.ids (scopedContractionTarget outer within id sign a) := by
  unfold scopedContractionSource scopedContractionTarget
  apply ScopedContext.ids_fill_congr outer
  have hInside :
      ScopedFormula.ids (within.fill (.lit (!sign) a)) =
      ScopedFormula.ids (within.fill .falsum) :=
    ScopedContext.ids_fill_congr within _ _ rfl
  simpa only [ScopedFormula.ids] using congrArg (List.cons id) hInside

/-- In particular, uniqueness of mark IDs is preserved by contraction. -/
theorem scoped_contraction_preserves_unique_ids {A : Type u}
    (outer within : ScopedContext A) (id : Nat)
    (sign : Bool) (a : A)
    (hUnique : (ScopedFormula.ids
      (scopedContractionSource outer within id sign a)).Nodup) :
    (ScopedFormula.ids
      (scopedContractionTarget outer within id sign a)).Nodup := by
  rw [← scoped_contraction_preserves_ids]
  exact hUnique

/-- Reduction discharges the enclosing marked block only if its WHOLE
    continuation has become false. Other marks outside this block survive. -/
theorem scoped_reduction_equiv {A : Type u} (ρ : A → Prop)
    (outer : ScopedContext A) (id : Nat) (sign : Bool) (a : A) :
    ScopedFormula.eval ρ (outer.fill (.mark id sign a .falsum)) ↔
    ScopedFormula.eval ρ (outer.fill .falsum) := by
  have h := marked_false_reduction ρ (ScopedContext.erase outer) sign a
  simpa only [ScopedFormula.eval, ScopedContext.erase_fill,
    ScopedFormula.erase] using h

/-- Bridge from v6's original syntax: the NNF erasure of the labelled
    expansion is EXACTLY the NNF of the raw [//] inference. -/
def labelledRawNNF {A : Type u} (id : Nat)
    (host visitor : RawContext A) (sign : Bool) (a : A) : ScopedFormula A :=
  ScopedFormula.introduce id (host.nnfContext true)
    (visitor.nnfContext true) (host.effectiveSign true sign) a

theorem labelled_raw_nnf_erasure {A : Type u} (id : Nat)
    (host visitor : RawContext A) (sign : Bool) (a : A) :
    ScopedFormula.erase (labelledRawNNF id host visitor sign a) =
      RawFormula.nnf (host.markedInference visitor sign a) true := by
  rw [labelledRawNNF, ScopedFormula.erase_introduce]
  exact (RawContext.nnf_marked_inference host visitor sign a).symm

theorem labelled_raw_nnf_has_id {A : Type u} (id : Nat)
    (host visitor : RawContext A) (sign : Bool) (a : A) :
    ScopedFormula.ids (labelledRawNNF id host visitor sign a) = [id] := by
  exact ScopedFormula.ids_introduce id (host.nnfContext true)
    (visitor.nnfContext true) (host.effectiveSign true sign) a

/-- Soundness transported from the ORIGINAL marked [//] rule to the
    corresponding labelled NNF step; no assumption about MSEL soundness. -/
theorem labelled_raw_nnf_sound {A : Type u} (ρ : A → Prop)
    (id : Nat) (host visitor : RawContext A)
    (hostSign visitorSign : Bool) (a : A)
    (hComp : visitor.effectiveSign true visitorSign =
      !(host.effectiveSign true hostSign))
    (hh : RawFormula.eval ρ (host.fill (.lit hostSign a)))
    (hv : RawFormula.eval ρ (visitor.fill (.lit visitorSign a))) :
    ScopedFormula.eval ρ (labelledRawNNF id host visitor hostSign a) := by
  have hRaw := raw_marked_sound ρ host visitor
    hostSign visitorSign a hComp hh hv
  have hNNF := (RawFormula.nnf_equivalent ρ
    (host.markedInference visitor hostSign a)).2 hRaw
  change Formula.eval ρ
    (ScopedFormula.erase (labelledRawNNF id host visitor hostSign a))
  rw [labelled_raw_nnf_erasure]
  exact hNNF

end MSEL
