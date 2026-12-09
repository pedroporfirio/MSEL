# Provenance and adaptation of thesis tests

`thesis_tests.pl` contains eight checks from Figure 4.1 and Examples 4.18–4.19 and loads chapter4_examples_tests.pl, containing 23 checks from Examples 4.1–4.17. The combined runner executes 31 instances. Cases created during implementation audits are kept in other files and are not described as thesis examples.

The source used in the preceding validation was recovered passages from `MSEL_English_Translation.pdf`, consolidated on 12 September 2026 against `tese40.doc`. That stage did not have local access to the complete thesis. The numbering below follows those recovered passages. This English code edition preserves those data and the stated limits of their attribution.

## Figure 4.1 — Section 4.1

Recovered formulas:

- Host: `A → ((B → C) ∧ ¬D)`.
- Visitor: `E ∧ (¬C ∨ F)`.
- Visitor after removing `¬C`: `E ∧ F`.
- Result of basic replacement: `A → ((B → (E ∧ F)) ∧ ¬D)`.

Uppercase mathematical propositions become lowercase Prolog atoms. `f_prop` is retained for proposition F, originally chosen to avoid confusion with the Portuguese false constant `f`.

| Test | Check |
|---|---|
| `figure_4_1_visitor_residue` | Visitor replacement and simplification yield `e and f_prop`. |
| `figure_4_1_basic_unmarked_replacement` | Basic replacement reproduces the displayed result. |
| `figure_4_1_program_marked_operation` | The program's marked extension retains `c`, producing `c and (e and f_prop)` at the host occurrence. |

The third result applies the program's marked operation to the figure's data; it is not attributed to the basic replacement displayed in the passage. The first two tests exercise replacement components; the third calls `proof_step/5`.

## Example 4.18 — Section 4.5

Recovered premises:

1. `¬E`.
2. `A → (C ∧ B)`.
3. `A → E`.

The line `D → A goal` is the host used by the derivation. The sequence expands A, records failures, and returns to visitor `A → E`. Its final portion reduces to `D → ⊥`, or `¬D`, and indicates failure.

Base `thesis_4_18` supports three tests: first expansion, reduction through the alternative visitor, and absence of refutation of the initial host. To start precisely from `D → A`, the adaptation calls `start_refutation(not (d implies a),...)`, compensating for the entry's negation of its argument. Passing `d implies a` directly would change the initial host.

The local checks establish the indicated transformations without requiring every line of the heuristic trace to occur in the thesis's typographical order.

## Example 4.19 — Section 4.6

Recovered data:

- Initial host: `¬q(a,b)`.
- `q(a,X) ∨ r(b,X)`.
- `(s(b) ∧ r(b,b)) → p(a)`.
- `(s(X) ∧ r(b,X)) → p(X)`.
- `s(a)`.
- `s(b)`.
- `¬p(b)`.

The first displayed extension is `[¬q(a,b)] ∧ r(b,b)`. `example_4_19_first_extension` checks this with X=b and retention of the host literal. Bracket marking is represented through preservation in the conjunction structure.

Base `thesis_4_19` explicitly uses `all(X,...)` in the two variable-containing premises, consistently with their universal interpretation after preparation for inference.

At the time the original checks were written, the final part of this example had not yet been recovered. The integration test `example_4_19_consequence_of_premises` is therefore identified as a deductive adaptation of the available data. It checks `prove(q(a,b),thesis_4_19,2,Outcome)` with outcome `proved`, The complete chapter now available also ends in contradiction. This test remains a consequence check, rather than a replay of all displayed backtracking steps.

An independent justification is available: s(b), not p(b), and the third premise instantiated at X=b imply not r(b,b). The first premise at X=b then yields q(a,b). Its refutation accordingly starts from not q(a,b), as in the recovered extension.

## Scope

All 31 thesis checks passed in both language editions. They check operations and consequences of these identified data, without claiming reproduction of all thesis examples or a general completeness proof. The accepted satisfiable-base assumption is compatible with the bases in these tests.

## Examples 4.1–4.17: integrated supplement

The current edition was checked against the complete chapter and the stable English thesis of 13 September 2026. The checks below use only examples already present in that chapter. Figure 4.1 is not Example 4.1. A test instance may check several steps; forall options also generate multiple instances. File: chapter4_examples_tests.pl; separate runner: run_chapter4_tests/0. The thesis runner now executes 31 checks, combining these 23 with the eight original checks.

| Example | Check | Instances |
|---|---|---:|
| 4.1 | Modus ponens: residue and basic replacement. | 1 |
| 4.2 | Replacement within a compound formula. | 1 |
| 4.3 | Modus tollens. | 1 |
| 4.4 | Hypothetical syllogism. | 1 |
| 4.5 | Disjunctive syllogism. | 1 |
| 4.6 | Constructive dilemma in two replacements. | 1 |
| 4.7 | Destructive dilemma in two replacements. | 1 |
| 4.8 | Implication and a negative residue. | 1 |
| 4.9 | Replacement in an antecedent. | 1 |
| 4.10 | Residue of a compound visitor. | 1 |
| 4.11 | Reversed host and visitor roles. | 1 |
| 4.12 | Self-replacement: result not (b implies a). | 1 |
| 4.13 | Unmarked cycle and marked refutation in both orientations. | 3 |
| 4.14 | First-order refutation in both orientations; distinct universal variables. | 2 |
| 4.15 | Marked sequence, reduction, and search for this case. | 2 |
| 4.16 | Ancestor retention, internal reduction, and search for this case. | 2 |
| 4.17 | Corrected negative context and paths to the occurrence and continuation. | 2 |
| **Integrated total** | | **23** |

Example 4.12 checks the self-replacement result, not closure. Example 4.14 preserves distinct universal variables in the two formulas. Example 4.17 uses the consolidated correction with [C] or (E and A) in the antecedent; its tests check the operation and paths, not a complete backtracking trace. The external bases in the refutation tests for Examples 4.13–4.16 are satisfiable. Coverage is exactly as listed; inclusion does not imply replay of every line of each derivation. All 31 thesis checks passed in both language editions.
