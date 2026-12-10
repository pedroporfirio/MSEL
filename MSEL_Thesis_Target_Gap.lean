import MSEL_Thesis_Correspondence

/-!
A proved obstruction to a full simulation into the UNCHANGED v9 calculus:
Boolean simplification of `⊤ ∧ ⊤` to `⊤` cannot be derived from that premise.
Thus omission of general constant simplifications is a real target limitation,
not merely a missing case in the simulation proof.
-/
namespace MSEL.Thesis.TargetGap
universe u v
open FirstOrder

def Free {A : Type u} : ScopedFormula A → Prop
  | .lit _ _ | .mark _ _ _ _ => False
  | .falsum | .verum => True
  | .conj x y | .disj x y => Free x ∧ Free y

theorem free_hole {A : Type u} (c : ScopedContext A) (x : ScopedFormula A)
    (h : Free (c.fill x)) : Free x := by
  induction c with
  | hole => exact h
  | conjLeft c y ih => exact ih h.1
  | conjRight y c ih => exact ih h.2
  | disjLeft c y ih => exact ih h.1
  | disjRight y c ih => exact ih h.2
  | markBody id s a c ih => exact h.elim

theorem free_map {A : Type u} {B : Type v} (f : A → B) (x : ScopedFormula A) :
    Free (ScopedFormula.mapAtoms f x) ↔ Free x := by
  induction x with
  | lit s a => rfl
  | falsum => rfl
  | verum => rfl
  | conj x y hx hy => simp [ScopedFormula.mapAtoms, Free, hx, hy]
  | disj x y hx hy => simp [ScopedFormula.mapAtoms, Free, hx, hy]
  | mark id s a x hx => rfl

def Only {Func : Type u} {Pred : Type v}
    (f : ScopedFormula (Atom Func Pred)) : Prop := f = .conj .verum .verum

theorem only_original {Func : Type u} {Pred : Type v}
    {f : ScopedFormula (Atom Func Pred)} (h : ScopedFO.Derives Only f) :
    f = .conj .verum .verum := by
  induction h with
  | given f hf => exact hf
  | instantiate θ f h ih => rw [ih]; rfl
  | unmarked θ host visitor s a b unifies hh hv ihh ihv =>
      have hf : Free (host.fill (.lit s a)) := by rw [ihh]; exact ⟨True.intro, True.intro⟩
      exact (free_hole host _ hf).elim
  | marked θ id host visitor s a b unifies fresh hh hv ihh ihv =>
      have hf : Free (host.fill (.lit s a)) := by rw [ihh]; exact ⟨True.intro, True.intro⟩
      exact (free_hole host _ hf).elim
  | contract θ outer within id s a b unifies h ih =>
      have hf : Free (ScopedFO.subst θ
          (outer.fill (.mark id s a (within.fill (.lit (!s) b))))) := by
        rw [ih]; exact ⟨True.intro, True.intro⟩
      have hg := (free_map (Atom.subst θ) _).mp hf
      exact (free_hole outer _ hg).elim
  | reduce outer id s a h ih =>
      have hf : Free (outer.fill (.mark id s a .falsum)) := by
        rw [ih]; exact ⟨True.intro, True.intro⟩
      exact (free_hole outer _ hf).elim

theorem constant_simplification_not_derivable {Func : Type u} {Pred : Type v} :
    ¬ ScopedFO.Derives (@Only Func Pred) .verum := by
  intro h
  have impossible := only_original h
  cases impossible
end MSEL.Thesis.TargetGap
