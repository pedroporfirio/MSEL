import MSEL_Clausal_Contraction

namespace MSEL.Clausal
universe u v
open FirstOrder

def complement {A : Type u} (L : Literal A) : Literal A := (!L.1,L.2)

/-- Ancestors on the actual path to the hole, nearest first. Side-formula
marks are excluded: they cannot be borrowed by a different alternative. -/
def ancestors {A : Type u} : ScopedContext A → List (Literal A)
  | .hole => []
  | .conjLeft c _ | .conjRight _ c | .disjLeft c _ | .disjRight _ c => ancestors c
  | .markBody _ s a c => ancestors c ++ [(s,a)]

theorem ancestors_compose {A : Type u} (c d : ScopedContext A) :
    ancestors (composeContext c d) = ancestors d ++ ancestors c := by
  induction c with
  | hole => simp [composeContext, ancestors]
  | conjLeft c y ih => exact ih
  | conjRight y c ih => exact ih
  | disjLeft c y ih => exact ih
  | disjRight y c ih => exact ih
  | markBody id s a c ih => simp [composeContext, ancestors, ih, List.append_assoc]

theorem ancestor_decomposition {A : Type u} (c : ScopedContext A) (L : Literal A)
    (h : L ∈ ancestors c) : ∃ outer within id,
    c = composeContext outer (.markBody id L.1 L.2 within) := by
  induction c with
  | hole => simp [ancestors] at h
  | conjLeft c y ih =>
      obtain ⟨o, i, id, he⟩ := ih h
      exact ⟨.conjLeft o y, i, id, by rw [he]; rfl⟩
  | conjRight y c ih =>
      obtain ⟨o, i, id, he⟩ := ih h
      exact ⟨.conjRight y o, i, id, by rw [he]; rfl⟩
  | disjLeft c y ih =>
      obtain ⟨o, i, id, he⟩ := ih h
      exact ⟨.disjLeft o y, i, id, by rw [he]; rfl⟩
  | disjRight y c ih =>
      obtain ⟨o, i, id, he⟩ := ih h
      exact ⟨.disjRight y o, i, id, by rw [he]; rfl⟩
  | markBody id s a c ih =>
      have hm : L ∈ ancestors c ∨ L = (s,a) := by simpa [ancestors] using h
      rcases hm with hi | rfl
      · obtain ⟨o, i, other, he⟩ := ih hi
        exact ⟨.markBody id s a o, i, other, by rw [he]; rfl⟩
      · exact ⟨.hole, c, id, rfl⟩

theorem close_against_ancestor
    {Func : Type u} {Pred : Type v}
    {Γ : ScopedFormula (Atom Func Pred) → Prop}
    (c : ScopedContext (Atom Func Pred)) (L : Literal (Atom Func Pred))
    (hm : complement L ∈ ancestors c)
    (h : ScopedFOPlus.Derives Γ (c.fill (.lit L.1 L.2))) :
    ScopedFOPlus.Derives Γ (c.fill .falsum) := by
  rcases L with ⟨s,a⟩
  obtain ⟨outer, within, id, hc⟩ := ancestor_decomposition c (!s,a) hm
  rw [hc, fill_compose, ScopedContext.fill] at h ⊢
  have hr := ScopedFOPlus.Derives.contract Term.var outer within id (!s) a a rfl
    (by simpa only [scoped_subst_identity, Bool.not_not] using h)
  simpa only [scoped_subst_identity] using hr

/-- This is a bounded, ground/syntactic clausal connection proof. It contains
no MSEL derivations or assumptions of correspondence. The supplied visitor
is a formula with an unmarked projected clause, not a materialized clause.
The height is a finite upper bound on extensions; ancestor closure needs none.
-/
inductive Connection {A : Type u} (B : ScopedFormula A → Prop) :
    Nat → List (Literal A) → Literal A → Prop where
  | ancestor (height : Nat) {P L} (available : complement L ∈ P) :
      Connection B height P L
  | extension (height : Nat) {P L V} (input : B V)
      (w : Witness V) (unmarked : w.Unmarked) (pivot : complement L ∈ w.literals)
      (children : ∀ K, K ∈ w.literals → K ≠ complement L →
        Connection B height (L :: P) K) : Connection B (height+1) P L

theorem Connection.weaken {A : Type u} {B : ScopedFormula A → Prop}
    {height P L} (h : Connection B height P L) (Q : List (Literal A))
    (hp : ∀ l, l ∈ P → l ∈ Q) : Connection B height Q L := by
  induction h generalizing Q with
  | ancestor height available => exact .ancestor height (hp _ available)
  | extension height input w unmarked pivot children ih =>
      apply Connection.extension height input w unmarked pivot
      intro K hK hne
      apply ih K hK hne (_ :: Q)
      intro l hl
      rcases List.mem_cons.mp hl with he | hm
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (hp l hm))

theorem Connection.add_height {A : Type u} {B : ScopedFormula A → Prop}
    {height P L} (h : Connection B height P L) (k : Nat) :
    Connection B (height+k) P L := by
  induction h with
  | ancestor height available => exact .ancestor _ available
  | extension height input w unmarked pivot children ih =>
      have he := Connection.extension (height+k) input w unmarked pivot ih
      simpa only [Nat.add_right_comm] using he

theorem Connection.raise {A : Type u} {B : ScopedFormula A → Prop}
    {height P L} (h : Connection B height P L) (bound : Nat) (hb : height ≤ bound) :
    Connection B bound P L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact h.add_height k

theorem fresh_mark_id (xs : List Nat) : ∃ n, n ∉ xs := by
  have above : ∃ n : Nat, ∀ m, m ∈ xs → m < n := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n+a+1, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have hh := hn m hm
          omega
  obtain ⟨n, hn⟩ := above
  exact ⟨n, fun h => Nat.lt_irrefl n (hn n h)⟩

end MSEL.Clausal
