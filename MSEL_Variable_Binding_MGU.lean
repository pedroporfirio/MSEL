import MSEL_Global_Unification
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

def bind {Func : Type u} (index : Nat) (value : Term Func) : Nat → Term Func :=
  fun n => if n = index then value else .var n

def unary {Func : Type u} {Pred : Type v} (predicate : Pred) (t : Term Func) : Atom Func Pred :=
  ⟨predicate,[t]⟩

theorem bind_fixes_value {Func : Type u} (n : Nat) (t : Term Func)
    (occurs : n ∉ Variables.term t) : Term.subst (bind n t) t = t := by
  have h := term_congr (bind n t) Term.var t (by
    intro k hk
    have hn : k ≠ n := by intro he; subst k; exact occurs hk
    simp [bind,hn])
  exact h.trans (Clausal.term_subst_identity t)

/-- A checked MGU for a variable/term binding, with its occurs condition.
The factorization holds on all variables, including ones outside the atom. -/
theorem binding_most_general {Func : Type u} {Pred : Type v}
    (predicate : Pred) (n : Nat) (t : Term Func) (occurs : n ∉ Variables.term t) :
    MostGeneral (bind n t) (unary predicate (.var n)) (unary predicate t) := by
  constructor
  · have ht := bind_fixes_value n t occurs
    simp only [Atom.subst,unary,List.map_cons,List.map_nil,Term.subst]
    rw [show bind n t n = t by simp [bind]]
    exact congrArg (Atom.mk predicate) (congrArg (fun z => [z]) ht.symm)
  · intro sigma unified
    have args := congrArg Atom.args unified
    have he : sigma n = Term.subst sigma t := by
      simpa only [Atom.subst,unary,List.map_cons,List.map_nil,Term.subst,List.cons.injEq,and_true] using args
    refine ⟨sigma, ?_⟩
    funext k
    by_cases hn : k = n
    · subst k
      simpa only [compose,bind,ite_true,Term.subst] using he.symm
    · simp [compose,bind,hn,Term.subst]

end MSEL.Thesis.Lifting

