import MSEL_Local_Instance_Lifting
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

def shift {Func : Type u} (offset : Nat) : Nat → Term Func := fun n => .var (n + offset)

mutual
  theorem term_shift_vars {Func : Type u} (offset : Nat) (t : Term Func) :
      Variables.term (Term.subst (shift offset) t) = (Variables.term t).map (fun n => n + offset) := by
    match t with
    | .var n => simp only [Term.subst, shift, Variables.term, List.map_cons, List.map_nil]
    | .app f ts => simpa only [Term.subst, Variables.term] using terms_shift_vars offset ts
  theorem terms_shift_vars {Func : Type u} (offset : Nat) (ts : List (Term Func)) :
      (ts.map (Term.subst (shift offset))).flatMap Variables.term =
        (ts.flatMap Variables.term).map (fun n => n + offset) := by
    match ts with
    | [] => rfl
    | t :: ts => simp only [List.map_cons, List.flatMap_cons, List.map_append,
        term_shift_vars offset t, terms_shift_vars offset ts]
end

theorem atom_shift_vars {Func : Type u} {Pred : Type v} (offset : Nat) (a : Atom Func Pred) :
    Variables.atom (Atom.subst (shift offset) a) = (Variables.atom a).map (fun n => n + offset) := by
  cases a
  exact terms_shift_vars offset _

theorem source_shift_vars {Func : Type u} {Pred : Type v} (offset : Nat)
    (x : Source (Atom Func Pred)) :
    Variables.source (substitute (shift offset) x) = (Variables.source x).map (fun n => n + offset) := by
  induction x <;> simp_all [substitute, Source.mapAtoms, Variables.source, atom_shift_vars, List.map_append]

def bound (avoid : List Nat) := avoid.foldr Nat.max 0

theorem member_le_bound (avoid : List Nat) {n : Nat} (h : n ∈ avoid) : n ≤ bound avoid := by
  induction avoid with
  | nil => simp at h
  | cons a xs ih =>
      rcases List.mem_cons.mp h with rfl | hn
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hn) (Nat.le_max_right _ _)

theorem shift_fresh (avoid : List Nat) (n : Nat) : n + (bound avoid + 1) ∉ avoid := by
  intro h
  have hb := member_le_bound avoid h
  omega

/-- A real fresh-copy step of the original source calculus. Every variable
of the annotated formula, including ancestor metadata, is renamed. -/
theorem fresh_copy_derivable {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x : Source (Atom Func Pred)}
    (h : Full.Proof Γ x) (avoid : List Nat) :
    Full.Proof Γ (substitute (shift (bound avoid + 1)) x) := by
  have r := Full.Step.freshCopy x (fun n => n + (bound avoid + 1))
    (by intro a b he; exact Nat.add_right_cancel he) avoid (fun n _ => shift_fresh avoid n)
  apply Full.Proof.step r
  intro y hy
  simp only [List.mem_singleton] at hy
  subst y
  exact h

theorem shift_apart {Func : Type u} {Pred : Type v} (x y : Source (Atom Func Pred)) :
    Apart (substitute (shift (bound (Variables.source y) + 1)) x) y := by
  intro n hn
  rw [source_shift_vars] at hn
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
  exact shift_fresh (Variables.source y) m

/-- Standardization apart is constructed, not requested as a global axiom. -/
theorem standardize_apart {Func : Type u} {Pred : Type v}
    {Γ : Source (Atom Func Pred) → Prop} {x : Source (Atom Func Pred)}
    (h : Full.Proof Γ x) (y : Source (Atom Func Pred)) :
    ∃ z, Full.Proof Γ z ∧ Apart z y ∧ z.ids = x.ids := by
  refine ⟨substitute (shift (bound (Variables.source y) + 1)) x,
    fresh_copy_derivable h _, shift_apart x y, ?_⟩
  exact source_map_ids _ x

end MSEL.Thesis.Lifting

