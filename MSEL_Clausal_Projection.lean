import MSEL_Boolean_Simplification

/-!
Structural clausal projection with occurrence witnesses (Definition 6.4).
Lists retain every selected literal occurrence; set-valued clause comparison
is a separate membership predicate. Witnesses are DATA, not proof-irrelevant
propositions. A resolved ancestor can be projected semantically, but it cannot
be selected in an unmarked witness used by the completeness construction.
-/
namespace MSEL.Clausal
universe u

abbrev Literal (A : Type u) := Bool × A
abbrev Clause (A : Type u) := Literal A → Prop

def asSet {A : Type u} (xs : List (Literal A)) : Clause A := fun l => l ∈ xs
def empty {A : Type u} : Clause A := fun _ => False
def union {A : Type u} (C D : Clause A) : Clause A := fun l => C l ∨ D l
def literalTruth {A : Type u} (ρ : A → Prop) (l : Literal A) := Formula.litTruth ρ l.1 l.2
def listHolds {A : Type u} (ρ : A → Prop) (xs : List (Literal A)) :=
  ∃ l, l ∈ xs ∧ literalTruth ρ l

theorem listHolds_append {A : Type u} (ρ : A → Prop) (xs ys : List (Literal A)) :
    listHolds ρ (xs ++ ys) ↔ listHolds ρ xs ∨ listHolds ρ ys := by
  simp only [listHolds, List.mem_append, or_and_right, exists_or]

inductive Edge where
  | left | right | body | ancestor
  deriving DecidableEq, Repr

abbrev Occurrence (A : Type u) := List Edge × Literal A
def prependEdge {A : Type u} (e : Edge) (o : Occurrence A) : Occurrence A := (e :: o.1, o.2)

inductive Witness {A : Type u} : ScopedFormula A → Type u where
  | lit (s : Bool) (a : A) : Witness (.lit s a)
  | falsum : Witness .falsum
  | conjLeft {x} (w : Witness x) (y) : Witness (.conj x y)
  | conjRight (x) {y} (w : Witness y) : Witness (.conj x y)
  | disj {x y} (wx : Witness x) (wy : Witness y) : Witness (.disj x y)
  | markAncestor (id : Nat) (s : Bool) (a : A) (body) : Witness (.mark id s a body)
  | markBody (id : Nat) (s : Bool) (a : A) {body}
      (w : Witness body) : Witness (.mark id s a body)

namespace Witness
def literals {A : Type u} {f : ScopedFormula A} : Witness f → List (Literal A)
  | .lit s a => [(s,a)]
  | .falsum => []
  | .conjLeft w _ => literals w
  | .conjRight _ w => literals w
  | .disj wx wy => literals wx ++ literals wy
  | .markAncestor _ s a _ => [(s,a)]
  | .markBody _ _ _ w => literals w

def occurrences {A : Type u} {f : ScopedFormula A} : Witness f → List (Occurrence A)
  | .lit s a => [([], (s,a))]
  | .falsum => []
  | .conjLeft w _ => (occurrences w).map (prependEdge .left)
  | .conjRight _ w => (occurrences w).map (prependEdge .right)
  | .disj wx wy => (occurrences wx).map (prependEdge .left) ++ (occurrences wy).map (prependEdge .right)
  | .markAncestor _ s a _ => [([.ancestor], (s,a))]
  | .markBody _ _ _ w => (occurrences w).map (prependEdge .body)

def Unmarked {A : Type u} {f : ScopedFormula A} : Witness f → Prop
  | .lit _ _ | .falsum => True
  | .conjLeft w _ | .conjRight _ w | .markBody _ _ _ w => Unmarked w
  | .disj wx wy => Unmarked wx ∧ Unmarked wy
  | .markAncestor _ _ _ _ => False

theorem occurrence_literals {A : Type u} {f : ScopedFormula A} (w : Witness f) :
    (occurrences w).map Prod.snd = literals w := by
  induction w with
  | lit s a => rfl
  | falsum => rfl
  | conjLeft w y ih => simpa [occurrences, literals, List.map_map, Function.comp_def, prependEdge] using ih
  | conjRight x w ih => simpa [occurrences, literals, List.map_map, Function.comp_def, prependEdge] using ih
  | disj wx wy ihx ihy => simp [occurrences, literals, List.map_append, List.map_map, Function.comp_def, prependEdge, ihx, ihy]
  | markAncestor id s a body => rfl
  | markBody id s a w ih => simpa [occurrences, literals, List.map_map, Function.comp_def, prependEdge] using ih

theorem literals_nil_iff_set_empty {A : Type u} {f : ScopedFormula A} (w : Witness f) :
    w.literals = [] ↔ asSet w.literals = empty := by
  constructor
  · intro h; rw [h]; funext l; exact propext (by simp [asSet, empty])
  · intro h
    cases he : w.literals with
    | nil => rfl
    | cons l ls =>
      have hl : asSet w.literals l := by simp [asSet, he]
      rw [h] at hl
      exact hl.elim

theorem unmarked_of_ids_empty {A : Type u} {f : ScopedFormula A}
    (w : Witness f) (h : ScopedFormula.ids f = []) : w.Unmarked := by
  induction w with
  | lit s a => trivial
  | falsum => trivial
  | conjLeft w y ih =>
      simp only [ScopedFormula.ids, List.append_eq_nil_iff] at h
      exact ih h.1
  | conjRight x w ih =>
      simp only [ScopedFormula.ids, List.append_eq_nil_iff] at h
      exact ih h.2
  | disj wx wy ihx ihy =>
      simp only [ScopedFormula.ids, List.append_eq_nil_iff] at h
      exact ⟨ihx h.1, ihy h.2⟩
  | markAncestor id s a body => cases h
  | markBody id s a w ih => cases h
end Witness

def Projected {A : Type u} (f : ScopedFormula A) (C : Clause A) : Prop :=
  ∃ w : Witness f, asSet w.literals = C
def UnmarkedProjected {A : Type u} (f : ScopedFormula A) (C : Clause A) : Prop :=
  ∃ w : Witness f, w.Unmarked ∧ asSet w.literals = C

theorem projected_finite {A : Type u} {f : ScopedFormula A} {C : Clause A}
    (h : Projected f C) : ∃ xs : List (Literal A), C = asSet xs := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.literals, rfl⟩

theorem unmarked_projection_iff_of_ids_empty {A : Type u} (f : ScopedFormula A)
    (h : ScopedFormula.ids f = []) (C : Clause A) :
    UnmarkedProjected f C ↔ Projected f C := by
  constructor
  · rintro ⟨w, hw, he⟩; exact ⟨w, he⟩
  · rintro ⟨w, he⟩; exact ⟨w, w.unmarked_of_ids_empty h, he⟩

theorem evaluation_implies_all_clauses {A : Type u} (ρ : A → Prop)
    {f : ScopedFormula A} (hf : ScopedFormula.eval ρ f) (w : Witness f) :
    listHolds ρ w.literals := by
  induction w with
  | lit s a => exact ⟨(s,a), by simp [Witness.literals], hf⟩
  | falsum => exact hf.elim
  | conjLeft w y ih => exact ih hf.1
  | conjRight x w ih => exact ih hf.2
  | disj wx wy ihx ihy =>
      apply (listHolds_append ρ _ _).mpr
      rcases hf with hx | hy
      · exact Or.inl (ihx hx)
      · exact Or.inr (ihy hy)
  | markAncestor id s a body => exact ⟨(s,a), by simp [Witness.literals], hf.1⟩
  | markBody id s a w ih => exact ih hf.2

/-- Exact CNF semantics of the FULL projection. The unmarked subfamily alone
does not have this equivalence for arbitrary already-marked formulas. -/
theorem all_clauses_implies_evaluation {A : Type u} (ρ : A → Prop)
    (f : ScopedFormula A) (h : ∀ w : Witness f, listHolds ρ w.literals) :
    ScopedFormula.eval ρ f := by
  classical
  induction f with
  | lit s a =>
      have hp := h (.lit s a)
      simpa [listHolds, Witness.literals, literalTruth, ScopedFormula.eval, ScopedFormula.erase, Formula.eval] using hp
  | falsum =>
      have hp := h .falsum
      simpa [listHolds, Witness.literals] using hp
  | verum => trivial
  | conj x y ihx ihy => exact ⟨ihx (fun w => h (.conjLeft w y)), ihy (fun w => h (.conjRight x w))⟩
  | disj x y ihx ihy =>
      by_cases hx : ∀ wx : Witness x, listHolds ρ wx.literals
      · exact Or.inl (ihx hx)
      · obtain ⟨wx, hwx⟩ := Classical.not_forall.mp hx
        apply Or.inr
        apply ihy
        intro wy
        have hd := (listHolds_append ρ _ _).mp (h (.disj wx wy))
        exact hd.resolve_left hwx
  | mark id s a body ih =>
      constructor
      · have hp := h (.markAncestor id s a body)
        simpa [listHolds, Witness.literals, literalTruth, ScopedFormula.eval, ScopedFormula.erase, Formula.eval] using hp
      · exact ih (fun w => h (.markBody id s a w))

theorem projection_semantics {A : Type u} (ρ : A → Prop) (f : ScopedFormula A) :
    ScopedFormula.eval ρ f ↔ ∀ w : Witness f, listHolds ρ w.literals :=
  ⟨fun h w => evaluation_implies_all_clauses ρ h w, all_clauses_implies_evaluation ρ f⟩

end MSEL.Clausal
