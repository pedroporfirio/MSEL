import MSEL_Global_Unification
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

theorem map_equations_compose {Func : Type u} {Pred : Type v}
    (nu mu : Nat → Term Func) (equations : Equations Func Pred) :
    mapEquations nu (mapEquations mu equations) = mapEquations (compose nu mu) equations := by
  induction equations with
  | nil => rfl
  | cons e es ih =>
      simp only [mapEquations,List.map_cons] at ih ⊢
      rw [atom_compose,atom_compose,ih]

@[simp] theorem map_equations_identity {Func : Type u} {Pred : Type v}
    (equations : Equations Func Pred) : mapEquations Term.var equations = equations := by
  induction equations with
  | nil => rfl
  | cons e es ih =>
      simp only [mapEquations,List.map_cons,Clausal.atom_subst_identity] at ih ⊢
      rw [ih]

theorem unification_run_append {Func : Type u} {Pred : Type v}
    {initial rest : Equations Func Pred} {mu nu : Nat → Term Func}
    (first : UnificationRun initial mu)
    (second : UnificationRun (mapEquations mu rest) nu) :
    UnificationRun (initial ++ rest) (compose nu mu) := by
  induction first generalizing rest nu with
  | nil => simpa only [List.nil_append,map_equations_identity,compose_identity_right] using second
  | @cons a b initial mu mid head tail ih =>
      have remainder : UnificationRun (mapEquations mid (mapEquations mu rest)) nu := by
        rw [map_equations_compose]
        exact second
      have combined := ih remainder
      have combined' : UnificationRun (mapEquations mu (initial ++ rest)) (compose nu mid) := by
        simpa only [mapEquations,List.map_append] using combined
      have result := UnificationRun.cons head combined'
      simpa only [mapEquations,List.map_append,List.cons_append,compose_assoc] using result

/-- Prefix/suffix compatibility. The initial residual rho and final residual
 delta satisfy rho = delta after the suffix's cumulative MGU. Consequently
all marked states are related by the same substitutions at each phase. -/
theorem prefix_residual_compatibility {Func : Type u} {Pred : Type v}
    {initial rest : Equations Func Pred} {mu nu : Nat → Term Func}
    (first : UnificationRun initial mu)
    (second : UnificationRun (mapEquations mu rest) nu)
    (sigma : Nat → Term Func) (solves : Solves sigma (initial ++ rest)) :
    ∃ rho delta, compose rho mu = sigma ∧ compose delta nu = rho ∧
      ∀ x : Source (Atom Func Pred),
        substitute rho (substitute mu x) = substitute sigma x ∧
        substitute delta (substitute nu (substitute mu x)) = substitute sigma x := by
  obtain ⟨rho,hfirst⟩ := (unification_run_most_general first).2 sigma
    (fun e he => solves e (List.mem_append_left _ he))
  have remaining : Solves rho (mapEquations mu rest) := by
    intro e he
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp he
    have hu := solves original (List.mem_append_right _ ho)
    simpa only [atom_compose,hfirst] using hu
  obtain ⟨delta,hsecond⟩ := (unification_run_most_general second).2 rho remaining
  refine ⟨rho,delta,hfirst,hsecond,?_⟩
  intro x
  constructor
  · exact factor_entire_state mu rho sigma hfirst x
  · rw [source_compose,hsecond]
    exact factor_entire_state mu rho sigma hfirst x

end MSEL.Thesis.Lifting


