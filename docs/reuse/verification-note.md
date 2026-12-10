# Documentation verification note

Editorial edition: 13 November 2026. Mathematical reference: v20.

`lake env lean docs/reuse/PartialReuse.lean` completed successfully with Lean 4.35.0. It checked the reuse of source soundness, source simulation, MGU existence, and final completeness. The printed soundness and completeness dependencies were `propext`, `Classical.choice`, and `Quot.sound`.

No top-level mathematical Lean module was edited for the book appendices. The v20 proof records are preserved as historical evidence; this documentation task did not repeat the complete Linux build or independent kernel check. New prose was checked against the declarations and those records.

The combined Word manuscript was exported using Microsoft Word and all 11 resulting pages were visually reviewed. The usual LibreOffice renderer was unavailable in this environment. The reading PDF is this Word export. The LaTeX files are integration sources and were not independently compiled for this edition.

The original translation and technical appendix PDFs remain unchanged. The v9 mathematical baseline remains available through its original commit.
