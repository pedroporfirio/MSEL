import MSEL_Tableau_Examples
import MSEL_Derivation_Soundness
import MSEL_Raw_NNF_Examples
import MSEL_Universal_Examples
import MSEL_Marked_Contraction
import MSEL_Examples
import MSEL_Operational_NNF
import MSEL_Operational_NNF_Examples
import MSEL_Scoped_Examples
import MSEL_Scoped_FirstOrder

/-!
After the project compiles, these commands display kernel axiom
dependencies. They do not claim successful verification in advance.
-/

#print axioms MSEL.soundness_nnf
#print axioms MSEL.FirstOrder.soundness_unmarked_universally_closed
#print axioms MSEL.FirstOrder.soundness_marked_universally_closed
#print axioms MSEL.contraction_inside_mark
#print axioms MSEL.RawFormula.nnf_correct
#print axioms MSEL.soundness_raw_first_order
#print axioms MSEL.RawNNFExamples.familiar_resolvent

#print axioms MSEL.FirstOrder.derives_sound
#print axioms MSEL.FirstOrder.refutation_excludes_model

#print axioms MSEL.RawContext.nnf_fill
#print axioms MSEL.RawContext.nnf_marked_insert
#print axioms MSEL.RawContext.nnf_marked_inference
#print axioms MSEL.raw_marked_sound

/-! Additional v7 obligations: explicit mark identities and scoped proof rules. -/
#print axioms MSEL.ScopedContext.erase_fill
#print axioms MSEL.ScopedFormula.ids_introduce
#print axioms MSEL.scoped_contraction_equiv
#print axioms MSEL.scoped_contraction_preserves_ids
#print axioms MSEL.scoped_reduction_equiv
#print axioms MSEL.labelled_raw_nnf_erasure
#print axioms MSEL.labelled_raw_nnf_sound
#print axioms MSEL.Scoped.derives_sound
#print axioms MSEL.Scoped.refutation_excludes_model
#print axioms MSEL.ScopedExamples.unit_refutation

/-! v8: explicit uniform first-order substitution in marked states. -/
#print axioms MSEL.ScopedFormula.ids_mapAtoms
#print axioms MSEL.ScopedFormula.erase_mapAtoms
#print axioms MSEL.ScopedContext.map_fill
#print axioms MSEL.map_scopedContractionSource
#print axioms MSEL.ScopedFO.eval_subst
#print axioms MSEL.ScopedFO.universal_instantiation
#print axioms MSEL.ScopedFO.subst_ids
#print axioms MSEL.ScopedFO.marked_after_unification
#print axioms MSEL.ScopedFO.contraction_after_unification
#print axioms MSEL.ScopedFO.derives_sound
#print axioms MSEL.ScopedFO.refutation_excludes_model

/-! V9: independent tableaux route to MSEL soundness. -/
#print axioms MSEL.TableauProof.plug_leaf_interp
#print axioms MSEL.TableauProof.graft_sound
#print axioms MSEL.TableauProof.closing_equiv
#print axioms MSEL.TableauProof.elimination_sound
#print axioms MSEL.TableauProof.three_steps_sound
#print axioms MSEL.TableauProof.result_corresponds
#print axioms MSEL.TableauProof.soundness_via_tableaux
#print axioms MSEL.TableauProof.soundness_marked_via_tableaux
#print axioms MSEL.TableauProof.soundness_via_tableaux_after_unification
#print axioms MSEL.TableauProof.soundness_via_tableaux_universally_closed
#print axioms MSEL.TableauProof.Examples.sample_tableau_resolution
