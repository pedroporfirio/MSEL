import MSEL_Raw_NNF

/-!
Example of the semantic NNF bridge: original syntactic negation and a
first-order unifier lead to an MSEL conclusion from universally closed
original premises. This is mathematical inference, not Prolog execution.
-/

namespace MSEL.RawNNFExamples

inductive FSymbol where
  | c
  deriving Repr

inductive PSymbol where
  | p | q | r
  deriving Repr

abbrev FA := FirstOrder.Atom FSymbol PSymbol

def constant : FirstOrder.Term FSymbol := .app .c []
def px : FA := ⟨.p, [.var 0]⟩
def pc : FA := ⟨.p, [constant]⟩
def qc : FA := ⟨.q, [constant]⟩
def rc : FA := ⟨.r, [constant]⟩

def substitution : Nat → FirstOrder.Term FSymbol := fun _ => constant

def rawHost : RawFormula FA := .disj (.lit true px) (.lit true qc)
def rawVisitor : RawFormula FA := .disj (.neg (.lit true pc)) (.lit true rc)

def H : Context FA := .disjLeft .hole (.lit true qc)
def V : Context FA := .disjLeft .hole (.lit true rc)

example : RawFormula.nnf rawHost true = H.fill (.lit true px) := by rfl
example : RawFormula.nnf rawVisitor true = V.fill (.lit false pc) := by rfl
private theorem unifier_example :
    FirstOrder.Atom.subst substitution px =
      FirstOrder.Atom.subst substitution pc := by
  simp [substitution, px, pc, constant, FirstOrder.Atom.subst,
    FirstOrder.Term.subst]

/-- Application of the abstract first-order theorem directly to source
    formulas, not to pre-substituted premises. -/
theorem from_raw_premises
    {D : Type} (I : FirstOrder.Interpretation FSymbol PSymbol D)
    (hHost : ∀ σ : Nat → D,
      RawFormula.eval (FirstOrder.Atom.eval I σ) rawHost)
    (hVisitor : ∀ σ : Nat → D,
      RawFormula.eval (FirstOrder.Atom.eval I σ) rawVisitor) :
    FirstOrder.UniversallyTrue I
      (Formula.mapAtoms (FirstOrder.Atom.subst substitution)
        (eliminate H V)) := by
  exact soundness_raw_first_order I substitution rawHost rawVisitor
    H V true px pc unifier_example (by rfl) (by rfl) hHost hVisitor

/-- Boolean reduction of the non-clausal MSEL result yields Q(c) ∨ R(c). -/
theorem familiar_resolvent
    {D : Type} (I : FirstOrder.Interpretation FSymbol PSymbol D)
    (hHost : ∀ σ : Nat → D,
      RawFormula.eval (FirstOrder.Atom.eval I σ) rawHost)
    (hVisitor : ∀ σ : Nat → D,
      RawFormula.eval (FirstOrder.Atom.eval I σ) rawVisitor) :
    ∀ σ : Nat → D,
      FirstOrder.Atom.eval I σ qc ∨ FirstOrder.Atom.eval I σ rc := by
  intro σ
  have h := from_raw_premises I hHost hVisitor σ
  have hNormalized :
      FirstOrder.Atom.eval I σ rc ∨ FirstOrder.Atom.eval I σ qc := by
    simpa [H, V, eliminate, Context.fill, Formula.mapAtoms,
      Formula.eval, Formula.litTruth, substitution, qc, rc, constant,
      FirstOrder.Atom.subst, FirstOrder.Term.subst] using h
  rcases hNormalized with hr | hq
  · exact Or.inr hr
  · exact Or.inl hq

end MSEL.RawNNFExamples
