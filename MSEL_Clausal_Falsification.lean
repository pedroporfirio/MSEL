import MSEL_Clausal_Reduction

namespace MSEL.Clausal
universe u

def without {A : Type u} [DecidableEq A] (L : Literal A) (xs : List (Literal A)) :=
  xs.filter (fun l => decide (l ≠ L))

theorem without_append {A : Type u} [DecidableEq A] (L : Literal A)
    (xs ys : List (Literal A)) : without L (xs ++ ys) = without L xs ++ without L ys := by
  simp [without, List.filter_append]

/-- Only ordinary eligible literal occurrences are falsified. Existing
ancestral annotations remain unchanged; recursion enters their continuations. -/
def falsify {A : Type u} [DecidableEq A] (L : Literal A) : ScopedFormula A → ScopedFormula A
  | .lit s a => if (s,a) = L then .falsum else .lit s a
  | .falsum => .falsum
  | .verum => .verum
  | .conj x y => .conj (falsify L x) (falsify L y)
  | .disj x y => .disj (falsify L x) (falsify L y)
  | .mark id s a body => .mark id s a (falsify L body)

theorem falsification_witness {A : Type u} [DecidableEq A]
    (L : Literal A) {f : ScopedFormula A} (w : Witness f) (hu : w.Unmarked) :
    ∃ v : Witness (falsify L f), v.Unmarked ∧ v.literals = without L w.literals := by
  induction w with
  | lit s a =>
      by_cases he : (s,a) = L
      · simp only [falsify]
        rw [ite_eq_left he]
        exact ⟨.falsum, True.intro, by simp [Witness.literals, without, he]⟩
      · simp only [falsify]
        rw [ite_eq_right he]
        exact ⟨.lit s a, True.intro, by simp [Witness.literals, without, he]⟩
  | falsum => exact ⟨.falsum, True.intro, rfl⟩
  | conjLeft w y ih =>
      obtain ⟨v, hv, he⟩ := ih hu
      exact ⟨.conjLeft v (falsify L y), hv, he⟩
  | conjRight x w ih =>
      obtain ⟨v, hv, he⟩ := ih hu
      exact ⟨.conjRight (falsify L x) v, hv, he⟩
  | disj wx wy ihx ihy =>
      obtain ⟨vx, hx, hex⟩ := ihx hu.1
      obtain ⟨vy, hy, hey⟩ := ihy hu.2
      refine ⟨.disj vx vy, ⟨hx,hy⟩, ?_⟩
      change vx.literals ++ vy.literals = without L (wx.literals ++ wy.literals)
      rw [without_append, hex, hey]
  | markAncestor id s a body => exact hu.elim
  | markBody id s a w ih =>
      obtain ⟨v, hv, he⟩ := ih hu
      exact ⟨.markBody id s a v, hv, he⟩

/-- The robust subclause statement of Lemma A.3, now proved for arbitrary
finite certified reductions, including deletion of whole false marked blocks. -/
theorem falsification_reduction_subclause {A : Type u} [DecidableEq A]
    (L : Literal A) {f g : ScopedFormula A} (w : Witness f) (hu : w.Unmarked)
    (r : Reduces (falsify L f) g) :
    ∃ v : Witness g, v.Unmarked ∧
      ∀ l, l ∈ v.literals → l ∈ w.literals ∧ l ≠ L := by
  obtain ⟨v, hv, he⟩ := falsification_witness L w hu
  obtain ⟨z, hz, hs⟩ := reduction_witness r v hv
  refine ⟨z, hz, ?_⟩
  intro l hl
  have hm := hs.subset hl
  rw [he] at hm
  simpa [without] using hm

theorem witness_literal_context {A : Type u} {f : ScopedFormula A}
    (w : Witness f) (hu : w.Unmarked) (L : Literal A) (hl : L ∈ w.literals) :
    ∃ c : ScopedContext A, f = c.fill (.lit L.1 L.2) := by
  induction w with
  | lit s a =>
      have he : L = (s,a) := by simpa [Witness.literals] using hl
      subst L
      exact ⟨.hole, rfl⟩
  | falsum => simp [Witness.literals] at hl
  | conjLeft w y ih =>
      obtain ⟨c, rfl⟩ := ih hu hl
      exact ⟨.conjLeft c y, rfl⟩
  | conjRight x w ih =>
      obtain ⟨c, rfl⟩ := ih hu hl
      exact ⟨.conjRight x c, rfl⟩
  | disj wx wy ihx ihy =>
      have hm : L ∈ wx.literals ∨ L ∈ wy.literals := List.mem_append.mp hl
      rcases hm with hx | hy
      · obtain ⟨c, rfl⟩ := ihx hu.1 hx
        exact ⟨.disjLeft c _, rfl⟩
      · obtain ⟨c, rfl⟩ := ihy hu.2 hy
        exact ⟨.disjRight _ c, rfl⟩
  | markAncestor id s a body => exact hu.elim
  | markBody id s a w ih =>
      obtain ⟨c, rfl⟩ := ih hu hl
      exact ⟨.markBody id s a c, rfl⟩

theorem falsify_selected {A : Type u} [DecidableEq A] (L : Literal A) (c : ScopedContext A) :
    falsify L (c.fill (.lit L.1 L.2)) = falsify L (c.fill .falsum) := by
  induction c with
  | hole => simp [ScopedContext.fill, falsify]
  | conjLeft c y ih => simp [ScopedContext.fill, falsify, ih]
  | conjRight y c ih => simp [ScopedContext.fill, falsify, ih]
  | disjLeft c y ih => simp [ScopedContext.fill, falsify, ih]
  | disjRight y c ih => simp [ScopedContext.fill, falsify, ih]
  | markBody id s a c ih => simp [ScopedContext.fill, falsify, ih]

end MSEL.Clausal
