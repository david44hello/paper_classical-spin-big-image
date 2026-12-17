# Simultaneous Galois Images from Rank Three to Spin and Octonions (Four-Paper Series & Lean 4 Companion)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscripts (`v1`), public LaTeX sources, and shared Lean 4 formalization companion (`lean/` and `comparator/`) for a four-paper series on simultaneous big-image theorems for compatible systems of Galois representations:

- **Paper A:** *Galois Images Break the Single-Prime Barrier in Ranks Three to Six* — [`paper/part_a_ranks_three_to_six_v1.pdf`](paper/part_a_ranks_three_to_six_v1.pdf) ([LaTeX source](paper/part_a_ranks_three_to_six.tex), 29 pages)
- **Paper B:** *Symplectic and Orthogonal Galois Images Break the Single-Prime Barrier up to Rank Six* — [`paper/part_b_symplectic_orthogonal_up_to_rank_six_v1.pdf`](paper/part_b_symplectic_orthogonal_up_to_rank_six_v1.pdf) ([LaTeX source](paper/part_b_symplectic_orthogonal_up_to_rank_six.tex), 22 pages)
- **Paper C:** *G2 and Odd Orthogonal Galois Images Break the Single-Prime Barrier* — [`paper/part_c_g2_odd_orthogonal_v1.pdf`](paper/part_c_g2_odd_orthogonal_v1.pdf) ([LaTeX source](paper/part_c_g2_odd_orthogonal.tex), 17 pages)
- **Paper D:** *Even Orthogonal, Symplectic and Spin Galois Images Break the Single-Prime Barrier* — [`paper/part_d_even_orthogonal_symplectic_spin_v1.pdf`](paper/part_d_even_orthogonal_symplectic_spin_v1.pdf) ([LaTeX source](paper/part_d_even_orthogonal_symplectic_spin.tex), 27 pages)

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/part_a_ranks_three_to_six_v1.pdf` | Frozen `v1` manuscript PDF for Paper A (29 pages) |
| `paper/part_a_ranks_three_to_six.tex` | Public LaTeX source for Paper A `v1` |
| `paper/part_b_symplectic_orthogonal_up_to_rank_six_v1.pdf` | Frozen `v1` manuscript PDF for Paper B (22 pages) |
| `paper/part_b_symplectic_orthogonal_up_to_rank_six.tex` | Public LaTeX source for Paper B `v1` |
| `paper/part_c_g2_odd_orthogonal_v1.pdf` | Frozen `v1` manuscript PDF for Paper C (17 pages) |
| `paper/part_c_g2_odd_orthogonal.tex` | Public LaTeX source for Paper C `v1` |
| `paper/part_d_even_orthogonal_symplectic_spin_v1.pdf` | Frozen `v1` manuscript PDF for Paper D (27 pages) |
| `paper/part_d_even_orthogonal_symplectic_spin.tex` | Public LaTeX source for Paper D `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`20` mapped declarations across `15` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for all four manuscripts, sources, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`20` unconditional declarations across `20` mapped rows of `42` total rows, `0` custom axioms, `0` cited axioms; `22` rows covering compatible systems of Galois representations, automorphic attachment, and integral reductive groups remain in the papers):** Selected group-theoretic, combinatorial, and algebraic proof steps across the four companion papers are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) and checked with `lake comparator` using `nanoda 0.4.32`:
  - **Paper A:** Lemma 1.1 on irreducibility over normal subgroups with solvable quotient; the unipotent-order step of Section 1.3 and closing inequality of Lemma 1.2; scaling invariance `(2.1)` of the normalized polynomial; the ratio bound, simultaneous-product theorem for profinite groups, and perfect-prosolvable step of Sections 4.6–4.7; and the adjoint trace `(6.2)`, multiplicity tables, and central-lift step of Sections 6.3 and 6.5.
  - **Paper B:** The subset-sum, progression, and pairing steps in the proof of Proposition 2.2.
  - **Paper C:** The octonion norm and trace normalization of Section 1.5.
  - **Paper D:** The central-lift step of Section 2.7, the weight cube and Weyl-group generation of Section 3.2, and the dimension count of Section 4.1.
  - The main theorems on compatible systems of Galois representations, automorphic attachment, and integral reductive groups remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
