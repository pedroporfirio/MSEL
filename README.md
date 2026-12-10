# MSEL Lean — v20 (0.20.0), public book companion

Author: Pedro Porfírio Muniz Farias.

This branch is a separate, frozen source snapshot accompanying *Automated Reasoning by Literal Elimination: The MSEL Method: Theory, Implementation and Formalization*, first book edition. It contains the 78 mathematical Lean modules of v20, pinned build configuration, historical v20 verification logs and manifest, the v20 technical report, the finite sanity-test files and the technical reuse guide and example. It does not publish the private development repository, its history, or the copyrighted book manuscript.

The historical Prolog implementation (v1.0) remains on the default branch of this repository.

## Provenance and scope

The mathematical files are copied without edits from v20 documentation commit `ba8d6b1bcefd95d70ea36fe043a8e706bbfaeeec`. The archived verification manifest describes the original full development package; historical reports and book manuscripts outside the selected source snapshot are intentionally not included. The verification logs are historical evidence, not a new verification run for this public snapshot.

The final theorem is `MSEL.Completeness.refutable_iff_unsatisfiable`: for universally closed, initially unmarked inputs in the specified NNF representation, the MGU-checked source calculus has a refutation iff the premises are unsatisfiable under the stated semantics. The recorded audits report successful Windows and Linux builds and Linux kernel acceptance, with the classical axioms propext, Quot.sound and Classical.choice. This does not verify the executable Prolog program, its search/pruning strategies, arbitrary-input preprocessing, or the stronger designated-start/input-visitor restriction of the book's Theorem A.2. The archived Linux logs also contain dependency-local-change warnings; a fresh clean build against the pinned dependency revisions is recommended for independent reproduction.

## Reproduce

Install elan and the pinned Lean 4.35.0 toolchain. The checked-in lake-manifest.json pins Mathlib and other dependencies. From the root of this branch, use:

```sh
lake exe cache get Mathlib/Topology/Compactness/Compact.lean Mathlib/Topology/Clopen.lean
lake build
lake env lean docs/reuse/PartialReuse.lean
lake check
```

Retain the committed manifest to reproduce the pinned revisions. For details, see V20_REPORT.md, docs/reuse/ and verification-v20/. No third-party dependency source or build cache is distributed here; dependencies retain their own licences.

## Licence

The MSEL software and formalization source in this snapshot is licensed under MIT (see LICENSE). The book, its literary text, figures and appendices as editorial works remain all rights reserved; their inclusion of MIT software does not change the software licence. Third-party material retains its own rights.
