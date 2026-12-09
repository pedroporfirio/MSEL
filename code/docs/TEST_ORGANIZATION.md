# Test organization and traceability

The core does not depend on these files. Each suite can be loaded and run separately; `tests/run_all.pl` assembles them. Loading the core or examples does not run tests automatically.

| File | Purpose | Executed instances |
|---|---|---:|
| `tests/test_portability.pl` | Sorting, ties, indexes, base reconstruction, sandbox analysis. | 6 |
| `tests/test_first_order.pl` | Skolemization, scope, polarity, unification, answers, universal copies. | 16 |
| `tests/test_simplification.pl` | Paths, size, constants, term and variable preservation. | 11 |
| `tests/test_search.pl` | Backtracking, support, alternatives, local reduction, truth simplification, deepening. | 24 |
| `tests/test_contract.pl` | Outcome semantics and behavior outside the satisfiable-base precondition. | 6 |
| `tests/test_semantics.pl` | Independent Boolean evaluation and differential search. | 3 |
| `tests/test_examples.pl` | The 13 historical catalogue cases. | 13 |
| `thesis_tests.pl` | Figure 4.1 and Examples 4.18–4.19 (this unit’s own checks). | 8 |
| `chapter4_examples_tests.pl` | Operations and searches from Examples 4.1–4.17. | 23 |
| **Total** | | **110** |

There are 80 test definitions. `forall` generates extra instances: three usage limits in one first-order case, six premise permutations in a non-Horn case, and thirteen historical examples.

The preceding organization retained 59 earlier definitions (78 instances), added eight thesis tests, and integrated the existing 568-case differential comparison as one suite test. This English edition preserves those definitions, expected outcomes, and separation, translating their identifiers and comments.

## Infrastructure

| File | Function |
|---|---|
| `tests/execution_support.pl` | Captures traces and distinguishes inference exhaustion, exceptions, and proof outcomes. |
| `tests/test_bases.pl` | Named technical bases, independent of loading every historical example. |
| `tests/boolean_oracle.pl` | Independent evaluator and propositional formula generator. |
| `tests/check_propositional.pl` | Search/oracle comparison on 568 satisfiable-base/goal pairs. |
| `tests/quick_regressions.pl` | Seven textual regression cases, without PLUnit. |
| `tests/run_all.pl` | Suite loader and run_all_tests/0 entry. |

Technical cases formerly using historical bases 12, 3, and 2 use `t_instance`, `t_implication`, and `t_chaining`, preserving the corresponding premises. Historical bases remain in `examples.pl` and are checked by their own suite.

## Semantic checks

- Constant normalization: 1,152 comparisons over four valuations of p,q.
- Internal reductions: 1,204 formulas with at most three leaves; 1,544 simplification outputs; 6,176 equivalence comparisons.
- Differential search: 568 cases with satisfiable bases of at most three premises, including entailed and nonentailed goals. Expected summary: `summary(568,0)` and an empty problem list.

These counts are internal to the three semantic suite tests; they are not added again to 110. Finite tests are regression evidence, not a general soundness or completeness proof.

## Accepted precondition

The base outside support must be satisfiable. Inconsistent-base tests record behavior outside this domain rather than requirements for a completeness guarantee within it. Historical example base 1 is likewise identified as inconsistent.

## Validation of this edition

See `VALIDATION.md`. All translated suites passed, and a separate structural comparison confirmed the complete mapping of the 20 Prolog files, preserving clause structure and variable sharing. The consolidated SWISH file is generated exclusively from core sources.

## Integration validation

The 12 declarations in chapter4_examples_tests.pl generate 23 instances. They are now loaded transitively by thesis_tests.pl and tests/run_all.pl. All nine units passed together in both languages: 110 instances in each, with no failures. Loading thesis_tests.pl independently and invoking run_thesis_tests/0 passed with 31 instances. The core and its consolidation are unchanged. CHAPTER4_COVERAGE.json records coverage by existing thesis example.
