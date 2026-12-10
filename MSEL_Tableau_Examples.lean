import MSEL_Tableau_Proof

/-!
# Examples of the first MSEL soundness proof, via partial tableaux
The examples are consequences of the three checked tableau operations.
-/

namespace MSEL.TableauProof.Examples

inductive Symbol where
  | p | q | r
  deriving Repr

def host : Context Symbol := .disjLeft .hole (.lit true .q)
def visitor : Context Symbol := .disjLeft .hole (.lit true .r)

/-- Starting with `P ∨ Q` and `¬P ∨ R`, obtain the MSEL output
whose Boolean simplification is `Q ∨ R`. -/
theorem sample_tableau_resolution (ρ : Symbol → Prop)
    (hh : Formula.eval ρ (host.fill (.lit true .p)))
    (hv : Formula.eval ρ (visitor.fill (.lit false .p))) :
    Formula.eval ρ (.disj (.lit true .q) (.lit true .r)) := by
  have hm := soundness_via_tableaux ρ host visitor true .p hh hv
  have hs : ρ .r ∨ ρ .q := by
    simpa [host, visitor, eliminate, Context.fill,
      Formula.eval, Formula.litTruth] using hm
  rcases hs with hr | hq
  · exact Or.inr hr
  · exact Or.inl hq

end MSEL.TableauProof.Examples
