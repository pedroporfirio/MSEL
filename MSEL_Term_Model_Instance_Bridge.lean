import MSEL_Finite_Instance_Refutation
namespace MSEL.Thesis.InstanceReflection
universe u v
open FirstOrder Reflection Lifting

/-- A term model with variable symbols as generators. The domain is always
nonempty, even without constant symbols. No signature extension is required. -/
def termModel {Func : Type u} {Pred : Type v} (rho : Atom Func Pred → Prop) :
    Interpretation Func Pred (Term Func) where
  function := Term.app
  predicate := fun p args => rho ⟨p,args⟩

mutual
  theorem term_model_eval {Func : Type u} (sigma : Nat → Term Func) (t : Term Func) :
      Term.eval Term.app sigma t = Term.subst sigma t := by
    match t with
    | .var n => simp only [Term.eval,Term.subst]
    | .app f ts => simpa only [Term.eval,Term.subst] using congrArg (Term.app f) (terms_model_eval sigma ts)
  theorem terms_model_eval {Func : Type u} (sigma : Nat → Term Func) (ts : List (Term Func)) :
      ts.map (Term.eval Term.app sigma) = ts.map (Term.subst sigma) := by
    match ts with
    | [] => rfl
    | t :: ts => simp only [List.map_cons,term_model_eval,terms_model_eval sigma ts]
end

theorem atom_term_model_eval {Func : Type u} {Pred : Type v}
    (rho : Atom Func Pred → Prop) (sigma : Nat → Term Func) (a : Atom Func Pred) :
    Atom.eval (termModel rho) sigma a = rho (Atom.subst sigma a) := by
  cases a
  simp only [Atom.eval,termModel,Atom.subst,terms_model_eval]

theorem scoped_term_model_eval {Func : Type u} {Pred : Type v}
    (rho : Atom Func Pred → Prop) (sigma : Nat → Term Func) (f : ScopedFormula (Atom Func Pred)) :
    ScopedFormula.eval (Atom.eval (termModel rho) sigma) f ↔
      ScopedFormula.eval rho (ScopedFO.subst sigma f) := by
  induction f <;> simp_all [ScopedFO.subst,ScopedFormula.mapAtoms,ScopedFormula.eval,
    ScopedFormula.erase,Formula.eval,Formula.litTruth,atom_term_model_eval]

/-- A propositional model of ALL syntactic instances constructs an actual
first-order model of the universally closed original NNF premises. -/
theorem model_of_all_instances {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (rho : Atom Func Pred → Prop)
    (model : ∀ f, Instances Γ f → ScopedFormula.eval rho f) :
    ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval (termModel rho) sigma) x.erase := by
  intro x hx sigma
  have original : Γ (embed (x.nnf true)) := by rw [input_reconstruction (nnf x hx)]; exact hx
  have hi := model (ScopedFO.subst sigma (x.nnf true)) ⟨x.nnf true,sigma,original,rfl⟩
  have he := (scoped_term_model_eval rho sigma (x.nnf true)).mpr hi
  change Formula.eval (Atom.eval (termModel rho) sigma) (ScopedFormula.erase (x.nnf true)) at he
  rw [Source.erase_nnf] at he
  exact (RawFormula.nnf_correct _ x.erase).1.mp he

theorem all_instances_unsatisfiable {Func : Type u} {Pred : Type v}
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    ¬ ∃ rho, ∀ f, Instances Γ f → ScopedFormula.eval rho f := by
  rintro ⟨rho,model⟩
  exact noModel ⟨termModel rho,model_of_all_instances Γ nnf rho model⟩

/-- Explicit boundary to a CLASSICAL propositional compactness theorem.
This statement has no reference to MSEL derivations or its correctness. -/
def PropositionalCompactness (A : Type u) : Prop :=
  ∀ B : ScopedFormula A → Prop,
    (¬ ∃ rho, ∀ f, B f → ScopedFormula.eval rho f) →
    ∃ Fs : List (ScopedFormula A), (∀ f, f ∈ Fs → B f) ∧
      (¬ ∃ rho, ∀ f, f ∈ Fs → ScopedFormula.eval rho f)

/-- Conditional first-order completeness of the EXISTING any-unifier source
relation. Compactness is an explicit external obligation, not an axiom or a
claim of certified MGU-restricted completeness. -/
theorem first_order_refutation_of_compactness {Func : Type u} {Pred : Type v}
    (compactness : PropositionalCompactness (Atom Func Pred))
    (Γ : Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    Full.Proof Γ .falsum := by
  obtain ⟨Fs,inputs,unsat⟩ := compactness (Instances Γ) (all_instances_unsatisfiable Γ nnf noModel)
  apply finite_instances_refute Γ Fs inputs _ unsat
  intro f hf
  obtain ⟨schema,sigma,hp,rfl⟩ := inputs f hf
  have hm := input_unmarked (nnf (embed schema) hp)
  rw [embed_nnf] at hm
  simpa only [ScopedFO.subst,ScopedFormula.ids_mapAtoms] using hm

end MSEL.Thesis.InstanceReflection
