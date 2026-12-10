import MSEL_Source_Complete_Deduction
import MSEL_Simplification_Transport

namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder
private theorem congrTwo {A B C : Sort _} (f : A → B → C) {a a' : A} {b b' : B}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by cases ha; cases hb; rfl

/-- Composition applies sigma first, then tau. -/
def compose {Func : Type u} (tau sigma : Nat → Term Func) : Nat → Term Func :=
  fun n => Term.subst tau (sigma n)

mutual
  theorem term_compose {Func : Type u} (tau sigma : Nat → Term Func) (t : Term Func) :
      Term.subst tau (Term.subst sigma t) = Term.subst (compose tau sigma) t := by
    match t with
    | .var n => simp only [Term.subst, compose]
    | .app f ts => simpa only [Term.subst] using congrArg (Term.app f) (terms_compose tau sigma ts)
  theorem terms_compose {Func : Type u} (tau sigma : Nat → Term Func) (ts : List (Term Func)) :
      (ts.map (Term.subst sigma)).map (Term.subst tau) = ts.map (Term.subst (compose tau sigma)) := by
    match ts with
    | [] => rfl
    | t :: ts => simp only [List.map_cons, term_compose, terms_compose tau sigma ts]
end

theorem atom_compose {Func : Type u} {Pred : Type v} (tau sigma : Nat → Term Func)
    (a : Atom Func Pred) : Atom.subst tau (Atom.subst sigma a) = Atom.subst (compose tau sigma) a := by
  cases a
  simp only [Atom.subst, terms_compose]

theorem source_compose {Func : Type u} {Pred : Type v} (tau sigma : Nat → Term Func)
    (x : Source (Atom Func Pred)) : substitute tau (substitute sigma x) = substitute (compose tau sigma) x := by
  induction x <;> simp_all [substitute, Source.mapAtoms, atom_compose]

mutual
  theorem term_congr {Func : Type u} (sigma tau : Nat → Term Func) (t : Term Func)
      (h : ∀ n, n ∈ Variables.term t → sigma n = tau n) : Term.subst sigma t = Term.subst tau t := by
    match t with
    | .var n => simpa only [Term.subst] using h n (by simp [Variables.term])
    | .app f ts => simpa only [Term.subst] using congrArg (Term.app f) (terms_congr sigma tau ts (by simpa [Variables.term] using h))
  theorem terms_congr {Func : Type u} (sigma tau : Nat → Term Func) (ts : List (Term Func))
      (h : ∀ n, n ∈ ts.flatMap Variables.term → sigma n = tau n) :
      ts.map (Term.subst sigma) = ts.map (Term.subst tau) := by
    match ts with
    | [] => rfl
    | t :: ts =>
      simp only [List.map_cons]
      rw [term_congr sigma tau t (fun n hn => h n (by simp [hn]))]
      rw [terms_congr sigma tau ts (fun n hn => h n (by simp [hn]))]
end

theorem atom_congr {Func : Type u} {Pred : Type v} (sigma tau : Nat → Term Func)
    (a : Atom Func Pred) (h : ∀ n, n ∈ Variables.atom a → sigma n = tau n) :
    Atom.subst sigma a = Atom.subst tau a := by
  cases a
  exact congrArg (Atom.mk _) (terms_congr sigma tau _ h)

theorem source_congr {Func : Type u} {Pred : Type v} (sigma tau : Nat → Term Func)
    (x : Source (Atom Func Pred)) (h : ∀ n, n ∈ Variables.source x → sigma n = tau n) :
    substitute sigma x = substitute tau x := by
  induction x with
  | lit s a => exact congrArg (Source.lit s) (atom_congr sigma tau a h)
  | falsum => rfl
  | verum => rfl
  | conj x y hx hy =>
      have ex := hx (fun n hn => h n (List.mem_append_left _ hn))
      have ey := hy (fun n hn => h n (List.mem_append_right _ hn))
      simp only [substitute, Source.mapAtoms] at ex ey ⊢
      rw [ex,ey]
  | disj x y hx hy =>
      have ex := hx (fun n hn => h n (List.mem_append_left _ hn))
      have ey := hy (fun n hn => h n (List.mem_append_right _ hn))
      simp only [substitute, Source.mapAtoms] at ex ey ⊢
      rw [ex,ey]
  | neg x hx => exact congrArg Source.neg (hx h)
  | impl x y hx hy =>
      have ex := hx (fun n hn => h n (List.mem_append_left _ hn))
      have ey := hy (fun n hn => h n (List.mem_append_right _ hn))
      simp only [substitute, Source.mapAtoms] at ex ey ⊢
      rw [ex,ey]
  | block id s a q x hx =>
      have ea := atom_congr sigma tau a (fun n hn => h n (List.mem_append_left _ hn))
      have ex := hx (fun n hn => h n (List.mem_append_right _ hn))
      simp only [substitute, Source.mapAtoms] at ex ⊢
      rw [ea,ex]

def pathVars {Func : Type u} {Pred : Type v} : Path (Atom Func Pred) → List Nat
  | .hole => []
  | .conjLeft c y | .disjLeft c y | .implLeft c y => pathVars c ++ Variables.source y
  | .conjRight y c | .disjRight y c | .implRight y c => Variables.source y ++ pathVars c
  | .neg c => pathVars c
  | .body _ _ a _ c => Variables.atom a ++ pathVars c

theorem vars_fill {Func : Type u} {Pred : Type v} (c : Path (Atom Func Pred))
    (x : Source (Atom Func Pred)) (n : Nat) :
    n ∈ Variables.source (c.fill x) ↔ n ∈ pathVars c ∨ n ∈ Variables.source x := by
  induction c <;> simp_all [pathVars, Path.fill, Variables.source, List.mem_append,
    or_assoc, or_left_comm, or_comm]

def pathSubst {Func : Type u} {Pred : Type v} (sigma : Nat → Term Func)
    (c : Path (Atom Func Pred)) := c.mapAtoms (Atom.subst sigma)

theorem path_congr {Func : Type u} {Pred : Type v} (sigma tau : Nat → Term Func)
    (c : Path (Atom Func Pred)) (h : ∀ n, n ∈ pathVars c → sigma n = tau n) :
    pathSubst sigma c = pathSubst tau c := by
  induction c with
  | hole => rfl
  | conjLeft c y ih =>
      have ec := ih (fun n hn => h n (List.mem_append_left _ hn))
      have ey := source_congr sigma tau y (fun n hn => h n (List.mem_append_right _ hn))
      exact congrTwo Path.conjLeft ec ey
  | conjRight y c ih =>
      have ey := source_congr sigma tau y (fun n hn => h n (List.mem_append_left _ hn))
      have ec := ih (fun n hn => h n (List.mem_append_right _ hn))
      exact congrTwo Path.conjRight ey ec
  | disjLeft c y ih =>
      exact congrTwo Path.disjLeft (ih (fun n hn => h n (List.mem_append_left _ hn)))
        (source_congr sigma tau y (fun n hn => h n (List.mem_append_right _ hn)))
  | disjRight y c ih =>
      exact congrTwo Path.disjRight (source_congr sigma tau y (fun n hn => h n (List.mem_append_left _ hn)))
        (ih (fun n hn => h n (List.mem_append_right _ hn)))
  | neg c ih => exact congrArg Path.neg (ih h)
  | implLeft c y ih =>
      exact congrTwo Path.implLeft (ih (fun n hn => h n (List.mem_append_left _ hn)))
        (source_congr sigma tau y (fun n hn => h n (List.mem_append_right _ hn)))
  | implRight y c ih =>
      exact congrTwo Path.implRight (source_congr sigma tau y (fun n hn => h n (List.mem_append_left _ hn)))
        (ih (fun n hn => h n (List.mem_append_right _ hn)))
  | body id s a q c ih =>
      exact congrTwo (Path.body id s · q ·)
        (atom_congr sigma tau a (fun n hn => h n (List.mem_append_left _ hn)))
        (ih (fun n hn => h n (List.mem_append_right _ hn)))

end MSEL.Thesis.Lifting

