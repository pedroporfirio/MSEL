import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import MSEL_MGU_Completeness_Assembly

/-! Adapter to Mathlib's existing compactness theorem. No new proof of
Tychonoff, propositional compactness, or a MSEL completeness axiom is added.
The code only interprets finite MSEL Boolean formulas as closed model sets. -/
namespace MSEL.ClassicalReuse
universe u v
open Set Topology
open FirstOrder Thesis Thesis.Reflection Thesis.InstanceReflection

local instance : TopologicalSpace Bool := ⊥

def models {A : Type u} (f : ScopedFormula A) : Set (A → Bool) :=
  {valuation | ScopedFormula.eval (fun a => valuation a = true) f}

theorem literal_models_clopen {A : Type u} (s : Bool) (a : A) :
    IsClopen (models (.lit s a)) := by
  have hp : IsClopen {valuation : A → Bool | valuation a = true} :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a)
  have hn : IsClopen {valuation : A → Bool | valuation a = false} :=
    (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply a)
  cases s
  · simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval,Formula.litTruth] using hn
  · simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval,Formula.litTruth] using hp

theorem models_clopen {A : Type u} (f : ScopedFormula A) : IsClopen (models f) := by
  induction f with
  | lit s a => exact literal_models_clopen s a
  | falsum => simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval] using (isClopen_empty : IsClopen (∅ : Set (A → Bool)))
  | verum => simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval] using (isClopen_univ : IsClopen (Set.univ : Set (A → Bool)))
  | conj x y ihx ihy =>
      simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval,Set.inter_def] using ihx.inter ihy
  | disj x y ihx ihy =>
      simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval,Set.union_def] using ihx.union ihy
  | mark id s a body ih =>
      simpa [models,ScopedFormula.eval,ScopedFormula.erase,Formula.eval,Set.inter_def] using
        (literal_models_clopen s a).inter ih

/-- Discharges v18's compactness parameter with the existing Mathlib theorem
`IsCompact.elim_finite_subfamily_closed` and the compact Boolean product. -/
theorem propositional_compactness (A : Type u) : PropositionalCompactness A := by
  classical
  intro B noModel
  let family : {f : ScopedFormula A // B f} → Set (A → Bool) := fun f => models f.val
  have closed : ∀ f, IsClosed (family f) := fun f => (models_clopen f.val).isClosed
  have allDisjoint : Disjoint (Set.univ : Set (A → Bool)) (⋂ f, family f) := by
    apply Set.disjoint_left.mpr
    intro valuation _ hval
    apply noModel
    refine ⟨fun a => valuation a = true, ?_⟩
    intro f hf
    exact Set.mem_iInter.mp hval ⟨f,hf⟩
  obtain ⟨finite,hfinite⟩ := isCompact_univ.elim_finite_subfamily_closed family closed allDisjoint
  let Fs : List (ScopedFormula A) := finite.toList.map Subtype.val
  refine ⟨Fs, ?_, ?_⟩
  · intro f hf
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp hf
    exact original.property
  · rintro ⟨rho,hmodel⟩
    let valuation : A → Bool := fun a => decide (rho a)
    have valuation_eq : (fun a => valuation a = true) = rho := by
      funext a
      exact propext (by simp [valuation])
    have hval : valuation ∈ ⋂ f ∈ finite, family f := by
      simp only [Set.mem_iInter]
      intro f hf
      have hm : f.val ∈ Fs := List.mem_map.mpr ⟨f,Finset.mem_toList.mpr hf,rfl⟩
      change ScopedFormula.eval (fun a => valuation a = true) f.val
      rw [valuation_eq]
      exact hmodel f.val hm
    exact Set.disjoint_left.mp hfinite (Set.mem_univ valuation) hval

/-- Closed first-order completeness for the pre-existing source relation
that admits arbitrary unifiers. No compactness or MGU-existence parameter
is required here. This does not identify arbitrary unifiers with MGUs. -/
theorem first_order_refutation_any_unifier {Func : Type u} {Pred : Type v}
    (Γ : Thesis.Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    Thesis.Full.Proof Γ .falsum :=
  Thesis.InstanceReflection.first_order_refutation_of_compactness
    (propositional_compactness _) Γ nnf noModel

/-- The general compactness parameter is now supplied by Mathlib. The sole
remaining classical input is the general theorem of MGU existence. -/
theorem first_order_refutation {Func : Type u} {Pred : Type v}
    (existence : Thesis.MGU.Existence Func Pred)
    (Γ : Thesis.Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    Thesis.MGU.Proof Γ .falsum :=
  Thesis.MGUReflection.first_order_refutation existence (propositional_compactness _) Γ nnf noModel

theorem first_order_deduction {Func : Type u} {Pred : Type v}
    (existence : Thesis.MGU.Existence Func Pred)
    (Γ : Thesis.Source (Atom Func Pred) → Prop) (nnf : ∀ x, Γ x → InputNNF x)
    (noModel : ¬ ∃ I : Interpretation Func Pred (Term Func),
      ∀ x, Γ x → ∀ sigma, RawFormula.eval (Atom.eval I sigma) x.erase) :
    ∃ ds, Thesis.Full.Deduction Γ ds ∧ Thesis.Source.falsum ∈ ds :=
  Thesis.Full.proof_to_deduction (first_order_refutation existence Γ nnf noModel).forget

end MSEL.ClassicalReuse




