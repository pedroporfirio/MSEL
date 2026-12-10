import Mathlib.Data.Finset.Card
import MSEL_Variable_Binding_MGU

/-! Infrastructure for the classical first-order unification theorem.
This is not an MSEL-specific mathematical contribution. Existing substitution
composition and variable-support lemmas are reused. -/
namespace MSEL.ClassicalUnification
universe u
open FirstOrder Thesis Thesis.Lifting

mutual
  def weight {Func : Type u} : Term Func → Nat
    | .var _ => 1
    | .app _ args => 1 + weights args
  def weights {Func : Type u} : List (Term Func) → Nat
    | [] => 0
    | t :: ts => weight t + weights ts
end

abbrev vars {Func : Type u} (ts : List (Term Func)) := ts.flatMap Thesis.Variables.term
abbrev both {Func : Type u} (xs ys : List (Term Func)) := vars xs ++ vars ys

mutual
  theorem occurs_weight {Func : Type u} (sigma : Nat → Term Func) (n : Nat) (t : Term Func)
      (h : n ∈ Thesis.Variables.term t) : weight (sigma n) ≤ weight (Term.subst sigma t) := by
    match t with
    | .var m =>
        have he : n = m := by simpa [Thesis.Variables.term] using h
        subst m
        simp only [Term.subst]
        exact Nat.le_refl _
    | .app f ts =>
        have hb := occurs_weights sigma n ts (by simpa only [Thesis.Variables.term] using h)
        simp only [Term.subst,weight]
        omega
  theorem occurs_weights {Func : Type u} (sigma : Nat → Term Func) (n : Nat) (ts : List (Term Func))
      (h : n ∈ vars ts) : weight (sigma n) ≤ weights (ts.map (Term.subst sigma)) := by
    match ts with
    | [] => simp [vars] at h
    | t :: ts =>
        have hm : n ∈ Thesis.Variables.term t ∨ n ∈ vars ts := by simpa [vars] using h
        simp only [List.map_cons,weights]
        rcases hm with ht | hts
        · have hb := occurs_weight sigma n t ht; omega
        · have hb := occurs_weights sigma n ts hts; omega
end

theorem occurs_check {Func : Type u} (sigma : Nat → Term Func) (n : Nat) (t : Term Func)
    (different : t ≠ .var n) (unifies : sigma n = Term.subst sigma t) :
    n ∉ Thesis.Variables.term t := by
  intro occurs
  cases t with
  | var m =>
      have he : n = m := by simpa [Thesis.Variables.term] using occurs
      exact different (he ▸ rfl)
  | app f ts =>
      have hb := occurs_weights sigma n ts (by simpa only [Thesis.Variables.term] using occurs)
      have hw := congrArg weight unifies
      simp only [Term.subst,weight] at hw
      omega

mutual
  theorem vars_subst {Func : Type u} (sigma : Nat → Term Func) (t : Term Func) (k : Nat)
      (h : k ∈ Thesis.Variables.term (Term.subst sigma t)) :
      ∃ n, n ∈ Thesis.Variables.term t ∧ k ∈ Thesis.Variables.term (sigma n) := by
    match t with
    | .var n => exact ⟨n,by simp [Thesis.Variables.term],by simpa only [Term.subst] using h⟩
    | .app f ts =>
        have hl : k ∈ vars (ts.map (Term.subst sigma)) := by simpa only [Term.subst,Thesis.Variables.term] using h
        simpa only [Thesis.Variables.term] using vars_subst_list sigma ts k hl
  theorem vars_subst_list {Func : Type u} (sigma : Nat → Term Func) (ts : List (Term Func)) (k : Nat)
      (h : k ∈ vars (ts.map (Term.subst sigma))) :
      ∃ n, n ∈ vars ts ∧ k ∈ Thesis.Variables.term (sigma n) := by
    match ts with
    | [] => simp [vars] at h
    | t :: ts =>
        have hm : k ∈ Thesis.Variables.term (Term.subst sigma t) ∨ k ∈ vars (ts.map (Term.subst sigma)) := by
          simpa [vars] using h
        rcases hm with ht | hts
        · obtain ⟨n,hn,hk⟩ := vars_subst sigma t k ht
          exact ⟨n,by simp [vars,hn],hk⟩
        · obtain ⟨n,hn,hk⟩ := vars_subst_list sigma ts k hts
          exact ⟨n,by simp [vars,hn],hk⟩
end

/-- A disagreement is a variable/term equation forced by EVERY unifier of
the original problem. This predicate contains no MSEL derivability claim. -/
def Disagreement {Func : Type u} (support : List Nat)
    (equation : (Nat → Term Func) → Prop) : Prop :=
  ∃ n t, n ∈ support ∧ (∀ k, k ∈ Thesis.Variables.term t → k ∈ support) ∧
    t ≠ .var n ∧ ∀ sigma, equation sigma → sigma n = Term.subst sigma t

theorem lift_disagreement {Func : Type u} {small large : List Nat}
    {p q : (Nat → Term Func) → Prop} (included : ∀ n, n ∈ small → n ∈ large)
    (forced : ∀ sigma, q sigma → p sigma) (h : Disagreement small p) : Disagreement large q := by
  obtain ⟨n,t,hn,ht,he,hf⟩ := h
  exact ⟨n,t,included n hn,fun k hk => included k (ht k hk),he,fun sigma hs => hf sigma (forced sigma hs)⟩

mutual
  theorem term_disagreement {Func : Type u} (x y : Term Func) (sigma : Nat → Term Func)
      (unifies : Term.subst sigma x = Term.subst sigma y) (different : x ≠ y) :
      Disagreement (Thesis.Variables.term x ++ Thesis.Variables.term y)
        (fun rho => Term.subst rho x = Term.subst rho y) := by
    match x,y with
    | .var n,y =>
        refine ⟨n,y,by simp [Thesis.Variables.term],?_,Ne.symm different,?_⟩
        · intro k hk; exact List.mem_append_right _ hk
        · intro rho hr; simpa only [Term.subst] using hr
    | .app f xs,.var n =>
        refine ⟨n,.app f xs,by simp [Thesis.Variables.term],?_,by simp,?_⟩
        · intro k hk; exact List.mem_append_left _ hk
        · intro rho hr; simpa only [Term.subst] using hr.symm
    | .app f xs,.app g ys =>
        have hu : f = g ∧ xs.map (Term.subst sigma) = ys.map (Term.subst sigma) := by
          simpa only [Term.subst,Term.app.injEq] using unifies
        obtain ⟨rfl,hu⟩ := hu
        have hd : xs ≠ ys := by intro he; exact different (congrArg (Term.app f) he)
        have h := list_disagreement xs ys sigma hu hd
        exact lift_disagreement (small := both xs ys) (fun _ hn => by simpa only [Thesis.Variables.term] using hn)
          (fun rho hr => by simpa only [Term.subst,Term.app.injEq,true_and] using hr) h
  theorem list_disagreement {Func : Type u} (xs ys : List (Term Func)) (sigma : Nat → Term Func)
      (unifies : xs.map (Term.subst sigma) = ys.map (Term.subst sigma)) (different : xs ≠ ys) :
      Disagreement (both xs ys) (fun rho => xs.map (Term.subst rho) = ys.map (Term.subst rho)) := by
    match xs,ys with
    | [],[] => exact (different rfl).elim
    | [],_::_ => simp at unifies
    | _::_,[] => simp at unifies
    | x::xs,y::ys =>
        have hu : Term.subst sigma x = Term.subst sigma y ∧ xs.map (Term.subst sigma) = ys.map (Term.subst sigma) := by
          simpa only [List.map_cons,List.cons.injEq] using unifies
        by_cases he : x = y
        · subst y
          have hd : xs ≠ ys := by intro ht; exact different (congrArg (List.cons x) ht)
          have h := list_disagreement xs ys sigma hu.2 hd
          apply lift_disagreement (p := fun rho => xs.map (Term.subst rho) = ys.map (Term.subst rho))
            (small := both xs ys) _ _ h
          · intro k hk
            rcases List.mem_append.mp hk with hl | hr
            · exact List.mem_append_left _ (by simp [vars,hl])
            · exact List.mem_append_right _ (by simp [vars,hr])
          · intro rho hr
            exact (List.cons.inj (by simpa only [List.map_cons] using hr)).2
        · have h := term_disagreement x y sigma hu.1 he
          apply lift_disagreement (p := fun rho => Term.subst rho x = Term.subst rho y)
            (small := Thesis.Variables.term x ++ Thesis.Variables.term y) _ _ h
          · intro k hk
            rcases List.mem_append.mp hk with hl | hr
            · exact List.mem_append_left _ (by simp [vars,hl])
            · exact List.mem_append_right _ (by simp [vars,hr])
          · intro rho hr
            exact (List.cons.inj (by simpa only [List.map_cons] using hr)).1
end

end MSEL.ClassicalUnification


