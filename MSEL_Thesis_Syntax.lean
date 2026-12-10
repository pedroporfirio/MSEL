import MSEL_Scoped_FirstOrder

/-!
v10 correspondence for Definitions 4.3 and 4.4, English translation,
printed pp. 46–47 (PDF pp. 54–55). This is an annotated SOURCE syntax:
`block id s a q w` abbreviates [L] ∧ w if q, [L] ∨ ¬w otherwise.
The continuation is stored BEFORE adjustment, exactly as in Definition 4.4.
It is not a constructor of the target calculus. Its Boolean expansion and
translation are defined independently below, and their equality is proved.
No Boolean simplification rule is silently included in the source relation.
-/
namespace MSEL.Thesis
universe u v w

inductive Source (A : Type u) where
  | lit : Bool → A → Source A
  | falsum : Source A
  | verum : Source A
  | conj : Source A → Source A → Source A
  | disj : Source A → Source A → Source A
  | neg : Source A → Source A
  | impl : Source A → Source A → Source A
  | block : Nat → Bool → A → Bool → Source A → Source A

namespace Source
def erase {A : Type u} : Source A → RawFormula A
  | .lit s a => .lit s a
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (erase x) (erase y)
  | .disj x y => .disj (erase x) (erase y)
  | .neg x => .neg (erase x)
  | .impl x y => .impl (erase x) (erase y)
  | .block _ s a q x => if q then .conj (.lit s a) (erase x)
      else .disj (.lit s a) (.neg (erase x))

def nnf {A : Type u} : Source A → Bool → ScopedFormula A
  | .lit s a, p => .lit (if p then s else !s) a
  | .falsum, p => if p then .falsum else .verum
  | .verum, p => if p then .verum else .falsum
  | .conj x y, p => if p then .conj (nnf x true) (nnf y true)
      else .disj (nnf x false) (nnf y false)
  | .disj x y, p => if p then .disj (nnf x true) (nnf y true)
      else .conj (nnf x false) (nnf y false)
  | .neg x, p => nnf x (!p)
  | .impl x y, p => if p then .disj (nnf x false) (nnf y true)
      else .conj (nnf x true) (nnf y false)
  | .block id s a q x, p => if p == q then
      .mark id (if p then s else !s) a (nnf x true)
      else .disj (.lit (if p then s else !s) a) (nnf x false)

theorem erase_nnf {A : Type u} (f : Source A) (p : Bool) :
    ScopedFormula.erase (nnf f p) = RawFormula.nnf (erase f) p := by
  induction f generalizing p with
  | lit s a => rfl
  | falsum => cases p <;> rfl
  | verum => cases p <;> rfl
  | conj x y hx hy => cases p <;> simp [nnf, erase, ScopedFormula.erase, RawFormula.nnf, hx, hy]
  | disj x y hx hy => cases p <;> simp [nnf, erase, ScopedFormula.erase, RawFormula.nnf, hx, hy]
  | neg x hx => exact hx (!p)
  | impl x y hx hy => cases p <;> simp [nnf, erase, ScopedFormula.erase, RawFormula.nnf, hx, hy]
  | block id s a q x hx => cases p <;> cases q <;>
      simp [nnf, erase, ScopedFormula.erase, RawFormula.nnf, hx]

-- Ill-oriented annotations still have a total Boolean translation, but lose
-- their tag. The orientation predicate excludes them from source proofs.
def Oriented {A : Type u} : Source A → Bool → Prop
  | .lit _ _, _ | .falsum, _ | .verum, _ => True
  | .conj x y, p | .disj x y, p => Oriented x p ∧ Oriented y p
  | .neg x, p => Oriented x (!p)
  | .impl x y, p => Oriented x (!p) ∧ Oriented y p
  | .block _ _ _ q x, p => p = q ∧ Oriented x true

def ids {A : Type u} : Source A → List Nat
  | .lit _ _ | .falsum | .verum => []
  | .conj x y | .disj x y | .impl x y => ids x ++ ids y
  | .neg x => ids x
  | .block id _ _ _ x => id :: ids x

theorem nnf_ids {A : Type u} (f : Source A) (p : Bool)
    (h : Oriented f p) : ScopedFormula.ids (nnf f p) = ids f := by
  induction f generalizing p with
  | lit s a => rfl
  | falsum => cases p <;> rfl
  | verum => cases p <;> rfl
  | conj x y hx hy => cases p <;> simp_all [Oriented, nnf, ids, ScopedFormula.ids]
  | disj x y hx hy => cases p <;> simp_all [Oriented, nnf, ids, ScopedFormula.ids]
  | neg x hx => exact hx (!p) h
  | impl x y hx hy => cases p <;> simp_all [Oriented, nnf, ids, ScopedFormula.ids]
  | block id s a q x hx =>
      obtain ⟨rfl, hw⟩ := h
      cases p <;> simp [nnf, ids, ScopedFormula.ids, hx true hw]
end Source

inductive Path (A : Type u) where
  | hole : Path A
  | conjLeft : Path A → Source A → Path A
  | conjRight : Source A → Path A → Path A
  | disjLeft : Path A → Source A → Path A
  | disjRight : Source A → Path A → Path A
  | neg : Path A → Path A
  | implLeft : Path A → Source A → Path A
  | implRight : Source A → Path A → Path A
  | body : Nat → Bool → A → Bool → Path A → Path A

namespace Path
def fill {A : Type u} : Path A → Source A → Source A
  | .hole, x => x
  | .conjLeft c y, x => .conj (fill c x) y
  | .conjRight y c, x => .conj y (fill c x)
  | .disjLeft c y, x => .disj (fill c x) y
  | .disjRight y c, x => .disj y (fill c x)
  | .neg c, x => .neg (fill c x)
  | .implLeft c y, x => .impl (fill c x) y
  | .implRight y c, x => .impl y (fill c x)
  | .body id s a q c, x => .block id s a q (fill c x)

def polarity {A : Type u} : Path A → Bool → Bool
  | .hole, p => p
  | .conjLeft c _, p | .conjRight _ c, p
  | .disjLeft c _, p | .disjRight _ c, p => polarity c p
  | .neg c, p | .implLeft c _, p => polarity c (!p)
  | .implRight _ c, p => polarity c p
  | .body _ _ _ q c, p => polarity c (p == q)

def effectiveSign {A : Type u} (c : Path A) (s : Bool) :=
  if polarity c true then s else !s

def nnf {A : Type u} : Path A → Bool → ScopedContext A
  | .hole, _ => .hole
  | .conjLeft c y, p => if p then .conjLeft (nnf c true) (y.nnf true)
      else .disjLeft (nnf c false) (y.nnf false)
  | .conjRight y c, p => if p then .conjRight (y.nnf true) (nnf c true)
      else .disjRight (y.nnf false) (nnf c false)
  | .disjLeft c y, p => if p then .disjLeft (nnf c true) (y.nnf true)
      else .conjLeft (nnf c false) (y.nnf false)
  | .disjRight y c, p => if p then .disjRight (y.nnf true) (nnf c true)
      else .conjRight (y.nnf false) (nnf c false)
  | .neg c, p => nnf c (!p)
  | .implLeft c y, p => if p then .disjLeft (nnf c false) (y.nnf true)
      else .conjLeft (nnf c true) (y.nnf false)
  | .implRight y c, p => if p then .disjRight (y.nnf false) (nnf c true)
      else .conjRight (y.nnf true) (nnf c false)
  | .body id s a q c, p => if p == q then
      .markBody id (if p then s else !s) a (nnf c true)
      else .disjRight (.lit (if p then s else !s) a) (nnf c false)

theorem nnf_fill {A : Type u} (c : Path A) (x : Source A) (p : Bool) :
    (fill c x).nnf p = (nnf c p).fill (x.nnf (polarity c p)) := by
  induction c generalizing p with
  | hole => rfl
  | conjLeft c y ih => cases p <;> simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]
  | conjRight y c ih => cases p <;> simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]
  | disjLeft c y ih => cases p <;> simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]
  | disjRight y c ih => cases p <;> simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]
  | neg c ih => exact ih (!p)
  | implLeft c y ih => cases p <;> simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]
  | implRight y c ih => cases p <;> simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]
  | body id s a q c ih => cases p <;> cases q <;>
      simp [fill, nnf, polarity, Source.nnf, ScopedContext.fill, ih]

def insert {A : Type u} (c : Path A) (x : Source A) : Source A :=
  c.fill (if c.polarity true then x else .neg x)

def markedInsert {A : Type u} (c : Path A) (id : Nat)
    (s : Bool) (a : A) (x : Source A) : Source A :=
  c.fill (.block id s a (c.polarity true) x)

theorem nnf_insert {A : Type u} (c : Path A) (x : Source A) :
    (c.insert x).nnf true = (c.nnf true).fill (x.nnf true) := by
  unfold insert
  rw [nnf_fill]
  cases h : c.polarity true <;> simp [Source.nnf]

theorem nnf_selected {A : Type u} (c : Path A) (s : Bool) (a : A) :
    (c.fill (.lit s a)).nnf true =
      (c.nnf true).fill (.lit (c.effectiveSign s) a) := by
  rw [nnf_fill]
  rfl

theorem nnf_markedInsert {A : Type u} (c : Path A) (id : Nat)
    (s : Bool) (a : A) (x : Source A) :
    (c.markedInsert id s a x).nnf true =
      (c.nnf true).fill (.mark id (c.effectiveSign s) a (x.nnf true)) := by
  unfold markedInsert
  rw [nnf_fill]
  cases h : c.polarity true <;> simp [h, Source.nnf, effectiveSign]

-- The reduction target is polarity-adjusted false, not raw false at every path.
def erase {A : Type u} : Path A → RawContext A
  | .hole => .hole
  | .conjLeft c y => .conjLeft c.erase y.erase
  | .conjRight y c => .conjRight y.erase c.erase
  | .disjLeft c y => .disjLeft c.erase y.erase
  | .disjRight y c => .disjRight y.erase c.erase
  | .neg c => .neg c.erase
  | .implLeft c y => .implLeft c.erase y.erase
  | .implRight y c => .implRight y.erase c.erase
  | .body _ s a q c => if q then .conjRight (.lit s a) c.erase
      else .disjRight (.lit s a) (.neg c.erase)

theorem erase_fill {A : Type u} (c : Path A) (x : Source A) :
    (c.fill x).erase = c.erase.fill x.erase := by
  induction c with
  | hole => rfl
  | conjLeft c y ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | conjRight y c ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | disjLeft c y ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | disjRight y c ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | neg c ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | implLeft c y ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | implRight y c ih => simp [fill, erase, Source.erase, RawContext.fill, ih]
  | body id s a q c ih => cases q <;>
      simp [fill, erase, Source.erase, RawContext.fill, ih]

theorem erase_polarity {A : Type u} (c : Path A) (p : Bool) :
    c.erase.polarity p = c.polarity p := by
  induction c generalizing p with
  | hole => rfl
  | conjLeft c y ih => exact ih p
  | conjRight y c ih => exact ih p
  | disjLeft c y ih => exact ih p
  | disjRight y c ih => exact ih p
  | neg c ih => exact ih (!p)
  | implLeft c y ih => exact ih (!p)
  | implRight y c ih => exact ih p
  | body id s a q c ih => cases p <;> cases q <;>
      simp [erase, polarity, RawContext.polarity, ih]

theorem erase_insert {A : Type u} (c : Path A) (x : Source A) :
    (c.insert x).erase = c.erase.unmarkedInsert x.erase := by
  unfold insert RawContext.unmarkedInsert
  rw [erase_fill, erase_polarity]
  cases h : c.polarity true <;> simp [Source.erase]

/-- Exact source-level agreement with the two cases of Definition 4.3,
not an equality assumed as part of rule admissibility. -/
theorem erase_markedInsert {A : Type u} (c : Path A) (id : Nat)
    (s : Bool) (a : A) (x : Source A) :
    (c.markedInsert id s a x).erase = c.erase.markedInsert s a x.erase := by
  unfold markedInsert RawContext.markedInsert
  rw [erase_fill, erase_polarity]
  cases h : c.polarity true <;> simp [Source.erase]

theorem oriented_fill {A : Type u} (c : Path A) (x : Source A) (p : Bool) :
    (c.fill x).Oriented p ↔
      (c.fill .verum).Oriented p ∧ x.Oriented (c.polarity p) := by
  induction c generalizing p with
  | hole => simp [fill, polarity, Source.Oriented]
  | conjLeft c y ih => simp [fill, polarity, Source.Oriented, ih, and_left_comm, and_comm]
  | conjRight y c ih => simp [fill, polarity, Source.Oriented, ih, and_left_comm, and_comm]
  | disjLeft c y ih => simp [fill, polarity, Source.Oriented, ih, and_left_comm, and_comm]
  | disjRight y c ih => simp [fill, polarity, Source.Oriented, ih, and_left_comm, and_comm]
  | neg c ih => exact ih (!p)
  | implLeft c y ih => simp [fill, polarity, Source.Oriented, ih, and_left_comm, and_comm]
  | implRight y c ih => simp [fill, polarity, Source.Oriented, ih, and_left_comm, and_comm]
  | body id s a q c ih => cases p <;> cases q <;>
      simp [fill, polarity, Source.Oriented, ih]

theorem oriented_insert {A : Type u} (c : Path A) (x : Source A) :
    (c.insert x).Oriented true ↔ (c.fill .verum).Oriented true ∧ x.Oriented true := by
  unfold insert
  rw [oriented_fill]
  cases h : c.polarity true <;> simp [Source.Oriented]

theorem oriented_markedInsert {A : Type u} (c : Path A) (id : Nat)
    (s : Bool) (a : A) (x : Source A) :
    (c.markedInsert id s a x).Oriented true ↔
      (c.fill .verum).Oriented true ∧ x.Oriented true := by
  unfold markedInsert
  rw [oriented_fill]
  simp [Source.Oriented]
end Path
namespace Source
def mapAtoms {A : Type u} {B : Type v} (f : A → B) : Source A → Source B
  | .lit s a => .lit s (f a)
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (mapAtoms f x) (mapAtoms f y)
  | .disj x y => .disj (mapAtoms f x) (mapAtoms f y)
  | .neg x => .neg (mapAtoms f x)
  | .impl x y => .impl (mapAtoms f x) (mapAtoms f y)
  | .block id s a q x => .block id s (f a) q (mapAtoms f x)

theorem nnf_mapAtoms {A : Type u} {B : Type v} (f : A → B)
    (x : Source A) (p : Bool) :
    (mapAtoms f x).nnf p = ScopedFormula.mapAtoms f (x.nnf p) := by
  induction x generalizing p with
  | lit s a => rfl
  | falsum => cases p <;> rfl
  | verum => cases p <;> rfl
  | conj x y hx hy => cases p <;> simp [nnf, mapAtoms, ScopedFormula.mapAtoms, hx, hy]
  | disj x y hx hy => cases p <;> simp [nnf, mapAtoms, ScopedFormula.mapAtoms, hx, hy]
  | neg x hx => exact hx (!p)
  | impl x y hx hy => cases p <;> simp [nnf, mapAtoms, ScopedFormula.mapAtoms, hx, hy]
  | block id s a q x hx => cases p <;> cases q <;>
      simp [nnf, mapAtoms, ScopedFormula.mapAtoms, hx]

theorem oriented_mapAtoms {A : Type u} {B : Type v} (f : A → B)
    (x : Source A) (p : Bool) : (mapAtoms f x).Oriented p ↔ x.Oriented p := by
  induction x generalizing p with
  | lit s a => rfl
  | falsum => rfl
  | verum => rfl
  | conj x y hx hy => simp [mapAtoms, Oriented, hx, hy]
  | disj x y hx hy => simp [mapAtoms, Oriented, hx, hy]
  | neg x hx => exact hx (!p)
  | impl x y hx hy => simp [mapAtoms, Oriented, hx, hy]
  | block id s a q x hx => simp [mapAtoms, Oriented, hx]
end Source
end MSEL.Thesis

