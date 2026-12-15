# The Füredi–Kahn–Seymour conjecture on weighted hypergraph matchings

Lide Su · Xinjiang University · Preprint v1

The article is distributed separately as FKS-Preprint-v1.pdf. Its SHA-256 is c77c10a93067b497b6926b3b2ef9c874f5a55fdf44c5323c26309839860e6024. The manuscript has not been peer reviewed.

## Contents

- FKS-Preprint-v1.tex is the source of this public edition. Compile using XeLaTeX twice, or use Tectonic.
- Lean4/ contains the proof sources and logs of the earlier formalization. The hash in Lean4/README.md identifies the earlier working draft. The public edition keeps the same statements of the main results and equation numbering (1) to (12). The supplementary sources and logs in Lean4/ are preserved byte for byte.
- Arithmetic/ contains two exact-arithmetic checks, a check of Table 1 and the examples, and the outputs of a fresh run.
- SHA256SUMS.txt lists the checksums of the other files in this archive.

## Reading the proof

Section 1 gives the exact marginal statement and its weighted equivalent. Sections 2–4 use Lemmas 1 and 2 to prove Theorem 1. Sections 5–7 prove Lemma 1. Sections 8–9 prove Lemma 2. Section 10 compares the two optima with the same weights. Appendix A gives the projection argument. Appendix B specifies the scope of the formalization.

| Manuscript | Declaration in Lean4/FKS.lean |
| --- | --- |
| Theorem 1, radial support | FKS.radial_fks |
| Theorem 1, projection | FKS.fks |
| Corollary 1, pointwise and maximum forms | FKS.weighted_fks and FKS.maximum_fks |
| Corollary 2, upper bound | FKS.additive_gap |

The two proofs share mathematical estimates. The Fano equality construction and the deduction for simplicial complexes are given in the paper. Neither is included among these five formal declarations. The arithmetic scripts check the table and examples separately. The universal polynomial inequalities are proved in Lean without reading those computations.

## Reproduction

Run the following commands in Arithmetic/ using Python 3.9 or newer.

    python check_polynomials.py
    python check_newton.py
    python check_table.py

For a clean Lean build, run these commands in Lean4/ with elan, Git and PowerShell 7. The first run needs an internet connection for dependencies. The package pins Lean 4.19.0 and mathlib v4.19.0. The compiler, mathlib checkout and compiled objects are not included.

    lake update
    lake exe cache get
    lake env pwsh -NoProfile -File ./Verify.ps1 -Rebuild -Replay

The preserved logs are Audit.log, Certificates.log and KernelReplay.log. They record a run in the original local environment. The kernel replay covers 40 proof modules and 362 declarations, including compiler-generated auxiliary declarations. Only the explicit results in FKS.lean are presented as the five principal formal statements. An audit of formal statements cannot certify the word-for-word text, the bibliographic record, publication status or priority.

## Verification tools

OpenAI Codex assisted with Lean formalization and verification scripts. The formal statements and proof dependencies can be inspected directly in the included source and audit files.
