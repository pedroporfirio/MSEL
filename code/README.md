# MSEL — English edition of the Arity Prolog conversion

Original author: **Pedro Porfirio Muniz Farias**.

This package is an English edition of the organized SWI-Prolog/SWISH port dated 13 September 2026. The program was originally developed in **Arity Prolog**. The current port includes the corrections and search-control checks documented in the Portuguese technical annex. This edition translates names and explanations while preserving the port's executable clause structure and variable sharing.

The knowledge base outside the set of support must be satisfiable. Support starts from the negation of the goal. This is an accepted usage precondition; the program does not automatically check it.

## Files

| File | Purpose |
|---|---|
| `msel.pl` | Main SWI-Prolog program; includes only the three core source files. |
| `msel_swish.pl` | Standalone SWISH core, generated from the same sources. |
| `src/formula_store.pl` | Dynamic formula/literal storage and counters. |
| `src/base_initialization.pl` | Quantifier elimination and literal indexing. |
| `src/skolem.pl` | Variable substitution and Skolem terms. |
| `examples.pl` | The author's 13 historical examples. |
| `thesis_tests.pl` | Eight checks from Figure 4.1 and Examples 4.18–4.19; loads chapter4_examples_tests.pl and runs 31 checks. |
| `chapter4_examples_tests.pl` | 23 checks from Examples 4.1–4.17, integrated into the thesis and full-suite runners. |
| `tests/` | Technical suites, isolated test bases, and independent Boolean checks. |
| `docs/NAME_MAP.csv` | All 142 Portuguese/English predicate correspondences. |
| `docs/translation_map.json` | Identifier, variable, data-symbol, filename, and message maps. |
| `docs/THESIS_EXAMPLES.md` | Thesis example provenance and adaptations. |
| `docs/TEST_ORGANIZATION.md` | Suite purpose and coverage. |
| `docs/VALIDATION.md` | Validation of this English edition. |
| `tools/build_swish.py` | Regenerates the consolidated core. |

## Quick start

From this directory in SWI-Prolog:

```prolog
?- [msel].
?- prove(true,empty_base,2,Outcome).
% Outcome = proved.
```

Create `my_base.pl`:

```prolog
:- multifile input_formula/3.
input_formula(1,my_base,p(a)).
input_formula(2,my_base,all(X,p(X) implies q(X))).
```

Load the core before loading the base, so the formula operators are available:

```prolog
?- [my_base].
?- prove(q(a),my_base,2,Outcome).
% Outcome = proved.
?- prove(q(X),my_base,2,Outcome).
% X = a, Outcome = proved.
```

`prove/4` returns `proved` or `not_proved` at a fixed usage limit. `prove_iterative(Goal,Base,Maximum,Outcome)` tries increasing limits, returning `proved(Limit)` or `usage_limit_exhausted(Maximum)`. Its three-argument variant has no maximum and returns the first successful limit; it may run indefinitely. Neither an unsuccessful bounded search nor limit exhaustion establishes falsity.

Historical `prove/3` prints an outcome but may succeed as a Prolog call even when it prints “NOT proved”. Use `prove/4` to inspect the result programmatically.

## English notation and compatibility

| Portuguese port | English edition | Meaning |
|---|---|---|
| `fq/3` | `input_formula/3` | Input premise relation |
| `f/3` | `formula/3` | Operational formula relation/wrapper |
| `l/6`, `l/7` | `literal/6`, `literal/7` | Occurrence descriptors and index |
| `nao F` | `not F` | Object-language negation |
| `F imp G` | `F implies G` | Implication |
| `v`, `f` | `true`, `false` | Logical constants |
| `e(Op)`, `d(Op)` | `left(Op)`, `right(Op)` | Path directions |
| `suporte` | `support` | Reserved support base |
| `fun(N,...)` | `skolem_fn(N,...)` | Generated Skolem terms |
| `av(X,V)` | `variable_binding(X,V)` | Variable environment association |
| `c(L1,L2)` | `literal_pair(L1,L2)` | Internal candidate pair |

The signs `p` and `n` still mean positive and negative; `neg` remains the path step through negation. `and`, `or`, `all`, and `some` already have English names. Single-letter mathematical variables and proposition symbols are retained. Descriptive Portuguese variables and the vocabulary of the historical first-order examples are translated.

An object-language function such as `f(a)` remains `f(a)`; it is different from the old false constant `f` and the old formula wrapper `f/3`. Existing Portuguese input files and direct calls must be adapted using the correspondence table. Load this edition and the Portuguese port in separate sessions: they share `prove/3`, `prove/4`, and other names. No compatibility alias layer is inserted into the proof engine.

All object-language predicates and connectives are formula data. Their occurrence in an input formula does not execute them as Prolog goals.

## Examples and tests

```prolog
?- [examples].
?- run_examples.
?- [thesis_tests].
?- run_thesis_tests.
?- ['tests/run_all.pl'].
?- run_all_tests.
```

Command line:

```sh
swipl -q -s tests/run_all.pl -g run_all_tests -t halt
swipl -q -s tests/test_search.pl -g run_tests -t halt
swipl -q -s tests/quick_regressions.pl -g run_regressions -t halt
```

For the independent differential check:

```prolog
?- ['tests/check_propositional.pl'].
?- check_propositional(Summary,Problems).
% Summary = summary(568,0), Problems = [].
```

Base 1 in the historical examples is inconsistent and is retained explicitly outside the normal-use precondition. Technical tests and thesis-derived tests remain in separate files.

## SWISH

Paste `msel_swish.pl` into the editor and append the required `input_formula/3` facts. For historical examples, append `examples.pl`; its conditional loader detects the existing core. For quick regressions, append `tests/execution_support.pl` followed by `tests/quick_regressions.pl`, and query `run_regressions.`

Validation used SWI-Prolog's sandboxed module loading, without interacting with a public SWISH server. The full PLUnit suites can be run locally as above.

## Maintenance

Edit the split sources and regenerate the consolidation:

```sh
python3 tools/build_swish.py
```

Retain formula/index correspondence, path validity after structural changes, universal copies of initial support, full visitor retrieval, all permitted backtracking alternatives, and exact identity-based removal of derived formulas. The appendix explains every predicate and the distinction between literal and subformula replacement.

## Integrated chapter 4 coverage

No examples have been added to the thesis text. The 23 checks previously supplied as a supplement are now in `chapter4_examples_tests.pl`. After loading `thesis_tests.pl`, `run_chapter4_tests/0` runs those 23 checks and `run_thesis_tests/0` runs all 31 thesis checks. Both language editions pass **110 tests in nine suites**, including 31 thesis checks. Structural comparison confirms variant equivalence of **579 terms in 20 files** under the documented naming map. See `docs/THESIS_EXAMPLES.md` for coverage and limits.
