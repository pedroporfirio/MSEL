# Validation of the English conversion

Date: 13 September 2026.

Reference: the organized Portuguese SWI-Prolog/SWISH port and its technical annex, including the section on structural references to literals. This English edition is a conversion of the naming and explanatory layer of that port, whose original implementation was written in Arity Prolog.

## Executed checks

| Check | Result |
|---|---|
| Complete translated PLUnit suite | **110 passed, 0 failed in both language editions** |
| Previous eight suites loaded and run separately | **6, 16, 11, 24, 6, 3, 13, 8 passed**, respectively |
| Structural comparison of all split Prolog sources | **20 files, 579 terms, all equivalent under the declared mapping** |
| Thesis entry point loaded and run separately | **31 passed, 0 failed in each language** |
| Core-only load (previous validation; core unchanged) | No compilation diagnostics; input facts empty; examples and test runners absent |
| SWISH core under sandboxed module loading | Passed |
| SWISH core plus historical examples | Passed |
| SWISH core plus seven quick regressions | Passed |
| Documentation path, atom-retrieval, and replacement examples | Passed |
| Documentation Skolem dependency example | Passed |

Runtime: SWI-Prolog 10.1.14 in WebAssembly using swipl-wasm 8.1.2. Sandbox checks used an isolated module with `sandboxed_load=true`; they did not operate the public SWISH web interface.

PLUnit report retention was explicitly enabled with `set_test_options([cleanup(false)])` when recording the 110/0 counts. The normal public execution command remains:

```sh
swipl -q -s tests/run_all.pl -g run_all_tests -t halt
```

## Structural comparison method

Each corresponding source file was parsed as Prolog terms, so comments, whitespace, and variable spelling did not affect comparison. The mapping translated user-defined predicate functors, data constructors, operator names, status atoms, trace messages, and referenced filenames. Arity-sensitive cases distinguished the old formula wrapper `f/3`, old false constant `f/0`, and object-language functions such as `f/1` and `f/2`. Directions `e/1` and `d/1` and pairs `c/2` were likewise distinguished from proposition atoms.

For every term, the mapped Portuguese term was checked against the English term with variant equivalence (`=@=/2`). All 579 terms matched across 20 files. This checks clause/control structure and repeated-variable sharing; it would detect accidental identification of distinct variables during renaming. Original comments were translated, with obsolete heuristic suggestions explicitly marked as historical.

## Semantic regression coverage

The three semantic suite tests include 1,152 constant-normalization comparisons, 6,176 internal-reduction comparisons over 1,544 outputs from 1,204 generated formulas, and 568 satisfiable-base/goal search comparisons with an independent Boolean oracle. These checks are included in the 110 suite instances, not additional PLUnit counts.

The 31 thesis checks comprise eight original checks and the integrated supplement of 23 checks from Examples 4.1–4.17. Their provenance and adaptations are recorded in THESIS_EXAMPLES.md. Both thesis entry points passed separately with 31 tests. The author's examples and technical test cases remain separate.

## Scope

The accepted precondition is a satisfiable knowledge base outside support, with support initially containing the negated goal. Finite tests support regression checking; they are not a general completeness proof. Unsuccessful bounded search does not establish a false goal. The English edition preserves the predecessor's restrictions, operational state behavior, and documented limitations.
