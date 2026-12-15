# The Füredi–Kahn–Seymour conjecture on weighted hypergraph matchings

Lide Su · Xinjiang University · Preprint v1

The article is distributed separately as FKS-Preprint-v1-integrated.pdf. Its SHA-256 is 3d863f76f3c75f410b72b76a16ce06af2f638e05ec53e19ffc19411e9b8e80f5. The manuscript has not been peer reviewed.

## Contents

- FKS-Preprint-v1.tex is the source of this public edition. Compile using XeLaTeX twice, or use Tectonic.
- Lean4/ contains the verification source, the pinned toolchain, the build script, archived logs and a Chinese verification guide. No compiler, dependency cache or compiled proof is bundled.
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

The two proofs share mathematical estimates. Lean proves the universal polynomial inequalities without reading the Python computations. The added declarations below use the namespace `SectionTen` in [SectionTen.lean](Lean4/SectionTen.lean).

| Section 10 | Declarations |
| --- | --- |
| Minimal nonfaces of the complex avoiding a family of triples | `minimal_triples` |
| Optima on disjoint Fano planes and the sharp real bound | `fano_copies`, `sharp_real` |
| Three copies and the integer bound | `three_copies`, `floor_gap` |
| Reciprocal threshold, partition number and their matching interpretation | `level_exact`, `partition_exact`, `from_opt` |
| Bounds on the gap and its ratio to the number of vertices | `complex_bound` |
| Equality on 21 vertices and the orders attaining the ratio | `sharp_complex`, `orders` |

For positive n, some complex on n vertices attains the ratio 4/21 exactly when 21 divides n. The rounded upper bound may also be attained on other orders. A single Fano plane on seven vertices gives gap 1 and ratio 1/7. The script check_table.py enumerates all edge subsets for one, two and three copies.

## Reproduction

Run the following commands in Arithmetic/ using Python 3.9 or newer.

    python check_polynomials.py
    python check_newton.py
    python check_table.py

For a clean Lean build, run these commands in Lean4/ with elan, Git and PowerShell 7. The first run needs an internet connection for dependencies. The package pins Lean 4.19.0 and mathlib v4.19.0. The compiler, mathlib checkout and compiled objects are not included.

    lake update
    lake exe cache get
    lake env pwsh -NoProfile -File ./Verify.ps1 -Rebuild -Replay

The archived run reused 40 previously rebuilt objects after checking source and object hashes, compiled SectionTen and replayed all 41 proof modules. Lean4/Audit.log reports the dependencies of 29 declarations, including all 11 listed above. Lean4/KernelReplay.log covers 415 declarations, including 343 theorem declarations. These totals include generated auxiliaries. Lean4/Certificates.log records the certificate audits. Arithmetic/Rerun.txt records the three Python outputs. Formal verification applies to the stated Lean propositions. It cannot establish publication priority or peer review.

## AI assistance

OpenAI Codex assisted with developing and checking parts of the mathematical argument, the Lean 4 formalization, verification scripts, and manuscript preparation.
