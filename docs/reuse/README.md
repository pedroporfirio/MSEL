# Reusing the MSEL Lean formalization

This expanded companion to Appendices B and C gives reading routes, checked interfaces, and adaptation exercises. The book text explains the mathematical arguments. This guide helps a reader locate the exact implementation and reuse only the relevant layer.

The reference mathematical snapshot is **v20**, Lean **4.35.0**, with Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The v9 baseline is commit `98664375d703521315e97c6c70b0d9ad41289bd4`. The 78 top-level mathematical Lean modules are preserved in this documentation edition. [The v20 manifest](../../verification-v20/manifest.json) records their hashes and the historical checks. The new [PartialReuse.lean](PartialReuse.lean) file is an additional documentation example, checked separately.

## Choose an entry point

| Reader's objective | First module | Result or concept |
| --- | --- | --- |
| Understand the elementary soundness proof | `MSEL_Soundness` | `MSEL.soundness_nnf`, context monotonicity |
| Compare the tableau argument | `MSEL_Tableau_Proof` | unmarked and marked expansion via grafting, closure, elimination |
| Interpret first-order substitutions | `MSEL_FirstOrder_Semantics` | terms, atoms, evaluation under substitution |
| Define or adapt scoped marks | `MSEL_Scoped_Marks` | retained ancestor, body, scoped paths |
| Inspect the original mathematical rules | `MSEL_Thesis_Syntax`, `MSEL_Thesis_Correspondence` | source paths, polarity, orientation, `rule_simulation` |
| Reuse full source soundness | `MSEL_Scoped_Boolean_Calculus` | `Thesis.Full.proof_sound` |
| Reuse Boolean simplification | `MSEL_Boolean_Simplification`, `MSEL_Simplification_Transport` | explicit left/right rules and contextual transport |
| Keep clause occurrences | `MSEL_Clausal_Projection` | `Witness`, addresses, `projection_semantics` |
| Study the method-specific transfer | `MSEL_Clausal_Transfer`, `MSEL_Clausal_Resolution` | connections and scoped reconstruction |
| Reuse finite classical resolution | `MSEL_Resolution_Completeness` | Davis–Putnam elimination |
| Reuse substitution algebra | `MSEL_Substitution_Algebra`, `MSEL_Standardize_Apart` | composition and fresh copies |
| Prove a global lifting variant | `MSEL_MGU_Instance_Invariant`, `MSEL_MGU_Refutation_Reflection` | schematic proof and residual substitution |
| Reuse MGU existence | `MSEL_Classical_MGU_Existence` | `ClassicalUnification.atom_mgu_existence` |
| Apply existing compactness | `MSEL_Classical_Compactness` | clopen models in the Boolean valuation space |
| Apply the final theorem | `MSEL_Completeness` | `Completeness.refutable_iff_unsatisfiable` |

The table lists conceptual entry points. Lean imports are transitive: a file may import more of the development than its immediate subject suggests. To extract a small independent library, follow the import headers and retain the applicable licensing and attribution information. This documentation does not grant additional redistribution permissions.

## Reproduce the checked interfaces

Clone the repository and select the documentation edition containing this guide. Preserve the toolchain and manifest files. With Lean's toolchain manager available:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib/Topology/Compactness/Compact.lean Mathlib/Topology/Clopen.lean
lake build
lake env lean docs/reuse/PartialReuse.lean
lake check
```

In PowerShell, set `$env:MATHLIB_NO_CACHE_ON_UPDATE = '1'` before `lake update`. The historical additional kernel check ran on Linux; `lake check` can require Linux facilities such as Bubblewrap. Use the CI workflow or the preserved Linux procedure for that check rather than interpreting a platform setup failure as a failed mathematical proof.

The final public interface is small:

```lean
import MSEL_Completeness
open MSEL MSEL.FirstOrder MSEL.Thesis MSEL.Thesis.Reflection

example {Func Pred : Type}
    (Γ : Source (Atom Func Pred) → Prop)
    (prepared : ∀ x, Γ x → InputNNF x) :
    MGU.Proof Γ .falsum ↔ Completeness.Unsatisfiable Γ :=
  Completeness.refutable_iff_unsatisfiable Γ prepared
```

`PartialReuse.lean` includes the universe-polymorphic version, source soundness, source-to-target simulation, and MGU existence. The examples invoke established theorems and add no new axiom.

## Understand the two target relations

The source inference relation is defined independently of target derivability. `Thesis.rule_simulation` maps its unmarked expansion, marked expansion, scoped contraction, and reduction rules into the preserved v9 `ScopedFO.Derives` relation.

The complete source proof language additionally includes explicit Boolean simplification and fresh copies. Its simulation target is `ScopedFOPlus.Derives`. The extension has a proved embedding of v9, explicit Boolean rewrite constructors, and its own soundness theorem. When stating a reuse theorem, name the actual target. Do not silently attribute the Boolean extension to the unmodified v9 relation.

For soundness, any unifier suffices. For the completeness result matching the thesis's MGU requirement, `Thesis.MGU.Proof` checks `MostGeneral` at every unifying inference. Its `forget` map produces a `Thesis.Full.Proof`. This direction of inclusion is why general source soundness also applies to MGU proofs.

## Follow the completeness dependencies

The import structure contains more supporting modules than the following mathematical dependency outline:

1. Original source syntax and scoped target, with soundness and simulation.
2. Occurrence-aware clausal projection, falsification, contraction, and Boolean reduction.
3. Clausal connections and resolution-to-MSEL transfer.
4. Classical finite resolution completeness and finite scoped completeness.
5. Source reflection and reconstruction of finite deductions.
6. Global instance lifting, fresh variable copies, and MGU-checked invariants.
7. Term-model bridge from satisfaction of all syntactic instances to a model.
8. Mathlib compactness adapter selecting finitely many instances.
9. Classical MGU existence in the project's term syntax.
10. Final assembly in `MSEL_Completeness`.

Steps 2, 3, and 6 carry the main method-specific obligations. Steps 4, 8, and 9 supply classical infrastructure. The final assembly has no external compactness, resolution-completeness, MGU-existence, or MSEL-simulation parameter.

## Adaptation exercises

**Polarity.** Select a positive literal underneath a negation. Compute the effective sign and the inserted formula, then compare `nnf_insert` with ordinary positive-context insertion. A correct adaptation must reverse the sign and adjust the insertion. Merely normalizing the outer formula without relating the selected path leaves a gap.

**Symmetric constants.** Inspect the constructors for α ∧ true → α and true ∧ α → α. Instantiate α with true. Then repeat the rewrite inside a marked continuation using `simplification_in_marked_continuation`. This checks both the special case raised by repeated constants and the transport of an actual rule through a scope.

**Repeated occurrences.** Compute the witness for A ∨ A as a list and as a set-clause. Compare the one-step unmarked result from A ∨ A and ¬A ∨ ¬A with the empty set-resolvent. Follow `contract_all_complements` and `connection_transfer` to see where the full reconstruction handles the additional occurrences.

**Global factorization.** In a selected atom unification, add a side formula containing a variable absent from those atoms. Check why `MostGeneral` requires equality of the composed substitution on every variable. The relevant residual substitution must reproduce the side formula too.

**Scope.** Put a mark in one disjunct and a complementary occurrence in its sibling. Try to build the required outer/within contraction paths. The paths should fail to exhibit the mark as an ancestor; accepting that contraction would change the calculus.

**Semantic instances.** Use a signature with no constant. Read the term-model interpretation and identify its inhabitant `.var 0`. Explain why the instance family ranges over syntactic terms rather than only closed terms of the original signature.

These exercises are reading tasks, not additional hypotheses of the final theorem. Existing audit modules provide concrete proof objects and examples; start with `MSEL_Completeness_Final_Audit.lean`.

## Audit assumptions as well as axioms

Use `#check` to inspect a full theorem type, and `#print axioms` to inspect its logical dependencies. Both are necessary. A theorem accepting a compactness proposition or a simulation function as an argument can have the same standard axiom list as one that supplies those ingredients internally.

The v20 kernel log ends with acceptance and the dependencies `propext`, `Quot.sound`, and `Classical.choice`. These are the standard foundations used by this classical development. A custom axiom asserting MSEL completeness, or an admitted proof with `sorryAx`, would be a different dependency and is not reported for the audited result.

The manifest is a historical record. Its `remote_changes: false` field describes the v20 verification session before this documentation publication. Its hashes continue to identify the preserved mathematical files; new book documents and the updated landing README are later editorial additions. The documentation edition's Git commit identifies those additions.

## Certification boundary

The final theorem covers universally closed, initially unmarked `InputNNF` premises and finite mathematical proofs with certified MGUs. It covers the classical compactness and unification interfaces used by that theorem. It does not certify an arbitrary-input parser and complete skolemization/NNF pipeline, a Prolog implementation, or a search scheduler. Skolemization is classical equisatisfiability in an expanded signature; it need not be reproved as a new logical discovery, but an executable frontend still needs a checked connection to its specification.

An end-to-end prover can reuse the completed calculus result and concentrate on those interfaces. A reader interested only in semantic soundness, projection, substitution, or unification can stop at the corresponding earlier layer.
