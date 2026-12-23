# Simultaneous Galois Images from Rank Three to Spin and Octonions (Four-Paper Series & Lean 4 Companion)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Earlier release:** tag [`v1`](https://github.com/david44hello/paper_classical-spin-big-image/tree/v1)
**Cryptographic Timestamps:** https://github.com/david44hello/paper_classical-spin-big-image/tree/main/timestamps  

This repository contains the frozen manuscripts (`v2`), public LaTeX sources, and shared Lean 4 formalization companion (`lean/` and `comparator/`, pinned at tag [`v1`](https://github.com/david44hello/paper_classical-spin-big-image/tree/v1/lean)) for a four-paper series on simultaneous big-image theorems for compatible systems of Galois representations:

- **Paper A:** *Galois Images Break the Single-Prime Barrier in Ranks Three to Six* — [`paper/part_a_ranks_three_to_six_v2.pdf`](paper/part_a_ranks_three_to_six_v2.pdf) ([LaTeX source](paper/part_a_ranks_three_to_six_v2.tex), 29 pages) · [MathPreprints](https://mathpreprints.org/XGPUR.QVIRE) · [Zenodo v2](https://doi.org/10.5281/zenodo.25574978) ([all versions](https://doi.org/10.5281/zenodo.25327726)) · [Hexagon](https://hexagonmath.org/2612.04553)
- **Paper B:** *Symplectic and Orthogonal Galois Images Break the Single-Prime Barrier up to Rank Six* — [`paper/part_b_symplectic_orthogonal_up_to_rank_six_v2.pdf`](paper/part_b_symplectic_orthogonal_up_to_rank_six_v2.pdf) ([LaTeX source](paper/part_b_symplectic_orthogonal_up_to_rank_six_v2.tex), 22 pages) · [MathPreprints](https://mathpreprints.org/QSTDP.MFOXS) · [Zenodo v2](https://doi.org/10.5281/zenodo.25575070) ([all versions](https://doi.org/10.5281/zenodo.25327901)) · [Hexagon](https://hexagonmath.org/2612.04556)
- **Paper C:** *G2 and Odd Orthogonal Galois Images Break the Single-Prime Barrier* — [`paper/part_c_g2_odd_orthogonal_v2.pdf`](paper/part_c_g2_odd_orthogonal_v2.pdf) ([LaTeX source](paper/part_c_g2_odd_orthogonal_v2.tex), 17 pages) · [MathPreprints](https://mathpreprints.org/ITNFJ.AFIUE) · [Zenodo v2](https://doi.org/10.5281/zenodo.25575161) ([all versions](https://doi.org/10.5281/zenodo.25328029)) · [Hexagon](https://hexagonmath.org/2612.04559)
- **Paper D:** *Even Orthogonal, Symplectic and Spin Galois Images Break the Single-Prime Barrier* — [`paper/part_d_even_orthogonal_symplectic_spin_v2.pdf`](paper/part_d_even_orthogonal_symplectic_spin_v2.pdf) ([LaTeX source](paper/part_d_even_orthogonal_symplectic_spin_v2.tex), 28 pages) · [MathPreprints](https://mathpreprints.org/OIVRQ.JSMHM) · [Zenodo v2](https://doi.org/10.5281/zenodo.25575210) ([all versions](https://doi.org/10.5281/zenodo.25328103)) · [Hexagon](https://hexagonmath.org/2612.04561)

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/part_a_ranks_three_to_six_v2.pdf` | Frozen `v2` manuscript PDF for Paper A (29 pages) |
| `paper/part_a_ranks_three_to_six_v2.tex` | Public LaTeX source for Paper A `v2` |
| `paper/part_b_symplectic_orthogonal_up_to_rank_six_v2.pdf` | Frozen `v2` manuscript PDF for Paper B (22 pages) |
| `paper/part_b_symplectic_orthogonal_up_to_rank_six_v2.tex` | Public LaTeX source for Paper B `v2` |
| `paper/part_c_g2_odd_orthogonal_v2.pdf` | Frozen `v2` manuscript PDF for Paper C (17 pages) |
| `paper/part_c_g2_odd_orthogonal_v2.tex` | Public LaTeX source for Paper C `v2` |
| `paper/part_d_even_orthogonal_symplectic_spin_v2.pdf` | Frozen `v2` manuscript PDF for Paper D (28 pages) |
| `paper/part_d_even_orthogonal_symplectic_spin_v2.tex` | Public LaTeX source for Paper D `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`20` mapped declarations across `15` `.lean` files, pinned at tag `v1`, `0` custom axioms, `0` cited axioms; see Lean 4 Verification below) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for all four manuscripts, sources, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_classical-spin-big-image/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). Across the four companion papers, 16 of 20 checked statements are proved unconditionally using only Lean's three standard axioms (7 steps of Paper A comprising Lemma 1.1, the unipotent-order step of Section 1.3, the closing inequality of Lemma 1.2, scaling invariance (2.1) of Section 2.1, and the adjoint-trace formula, conjugation trace, and multiplicity tables for formal exponent vectors of Section 6.3; 3 steps of Paper B comprising the subset-sum, progression-free, and pairing-product steps in Proposition 2.2; 2 steps of Paper C comprising the octonion norm and trace-normalization formulas of Section 1.5 from the stated cross-product identities; and 4 steps of Paper D comprising the weight-cube difference counts and multiplicities, unsigned symmetric-group generation, and signed permutation-group generation of Section 3.2, and the binomial dimension count of Section 4.1), and 4 (the ratio bound and simultaneous-product theorem of Paper A Section 4.6, the perfect-prosolvable step of Paper A Section 4.7, and the central-lift step shared by Paper A Section 6.5 and Paper D Section 2.7) are proved conditionally from their abstract hypotheses (square-multiplier stability of the eigenvalue-ratio set, absence of shared finite simple continuous quotients, and topological perfectness of the group or source group, argued separately in the papers) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The full main theorems of Papers A–D, verification of those abstract hypotheses for the papers' Galois images and cross products, and the theory of compatible systems of Galois representations, automorphic attachment, and integral reductive groups are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscripts (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (8 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:32:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
