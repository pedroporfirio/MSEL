import MSEL_MGU_Local_Lifting
namespace MSEL.Thesis.Lifting
universe u v
open FirstOrder

theorem compose_assoc {Func : Type u} (alpha beta gamma : Nat → Term Func) :
    compose alpha (compose beta gamma) = compose (compose alpha beta) gamma := by
  funext n
  exact term_compose alpha beta (gamma n)

@[simp] theorem compose_identity_right {Func : Type u} (sigma : Nat → Term Func) :
    compose sigma Term.var = sigma := by
  funext n
  simp only [compose, Term.subst]

@[simp] theorem compose_identity_left {Func : Type u} (sigma : Nat → Term Func) :
    compose Term.var sigma = sigma := by
  funext n
  exact Clausal.term_subst_identity (sigma n)

abbrev Equations (Func : Type u) (Pred : Type v) := List (Atom Func Pred × Atom Func Pred)

def Solves {Func : Type u} {Pred : Type v} (sigma : Nat → Term Func)
    (equations : Equations Func Pred) : Prop :=
  ∀ e, e ∈ equations → Atom.subst sigma e.1 = Atom.subst sigma e.2

def mapEquations {Func : Type u} {Pred : Type v} (mu : Nat → Term Func)
    (equations : Equations Func Pred) : Equations Func Pred :=
  equations.map (fun e => (Atom.subst mu e.1, Atom.subst mu e.2))

/-- A finite sequence of actual unification problems. Each later problem is
substituted by the preceding MGU, so choices cannot ignore earlier bindings.
This is an auxiliary certificate about equations, not a new MSEL rule. -/
inductive UnificationRun {Func : Type u} {Pred : Type v} :
    Equations Func Pred → (Nat → Term Func) → Prop where
  | nil : UnificationRun [] Term.var
  | cons {a b rest mu nu} (head : MostGeneral mu a b)
      (tail : UnificationRun (mapEquations mu rest) nu) :
      UnificationRun ((a,b)::rest) (compose nu mu)

def SystemMostGeneral {Func : Type u} {Pred : Type v} (mu : Nat → Term Func)
    (equations : Equations Func Pred) : Prop :=
  Solves mu equations ∧ ∀ sigma, Solves sigma equations → ∃ delta, compose delta mu = sigma

/-- Global factorization for an arbitrary finite unification run. The ONE
residual delta factors the cumulative substitution on all variables. -/
theorem unification_run_most_general {Func : Type u} {Pred : Type v}
    {equations : Equations Func Pred} {mu : Nat → Term Func}
    (run : UnificationRun equations mu) : SystemMostGeneral mu equations := by
  induction run with
  | nil =>
      refine ⟨by intro e he; simp at he, ?_⟩
      intro sigma _
      exact ⟨sigma,compose_identity_right sigma⟩
  | @cons a b rest mu nu head tail ih =>
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · simpa only [← atom_compose] using congrArg (Atom.subst nu) head.1
        · have ht := ih.1 (Atom.subst mu e.1,Atom.subst mu e.2)
            (List.mem_map.mpr ⟨e,he,rfl⟩)
          simpa only [← atom_compose] using ht
      · intro sigma hs
        have hh := hs (a,b) (by simp)
        obtain ⟨rho,hfactor⟩ := head.2 sigma hh
        have ht : Solves rho (mapEquations mu rest) := by
          intro e he
          obtain ⟨original,ho,rfl⟩ := List.mem_map.mp he
          have hu := hs original (List.mem_cons_of_mem _ ho)
          simpa only [atom_compose,hfactor] using hu
        obtain ⟨delta,htail⟩ := ih.2 rho ht
        refine ⟨delta, ?_⟩
        rw [compose_assoc, htail, hfactor]

/-- The global residual acts uniformly on any annotated state, including
side formulas and every ancestor. No per-branch residual is selected. -/
theorem unification_run_state_factorization {Func : Type u} {Pred : Type v}
    {equations : Equations Func Pred} {mu : Nat → Term Func}
    (run : UnificationRun equations mu) (sigma : Nat → Term Func)
    (solves : Solves sigma equations) :
    ∃ delta, ∀ x : Source (Atom Func Pred),
      substitute delta (substitute mu x) = substitute sigma x := by
  obtain ⟨delta,factor⟩ := (unification_run_most_general run).2 sigma solves
  exact ⟨delta,fun x => factor_entire_state mu delta sigma factor x⟩

end MSEL.Thesis.Lifting
