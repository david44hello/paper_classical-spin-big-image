# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 22.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpinBigImage.lemma_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.lemma_1_2_inequality` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.prop_6_2_pairing_product` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.prop_6_2_progression` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.prop_6_2_subset_sums` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec10_5_octonion_norm` | 31 | `Quot.sound`, `propext` |
| `SpinBigImage.sec10_5_trace_normalization` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec14_2_cube_differences` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec14_2_sign_generation` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec14_2_unsigned_generation` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec15_1_dimension_count` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec1_3_unipotent_order` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec2_1_normalized_scaling` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec4_6_ratio_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec4_6_simultaneous_product` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec4_7_perfect_prosolvable` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec9_3_adjoint_trace_formula` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec9_3_adjoint_trace_matrix` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec9_3_multiplicity_tables` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinBigImage.sec9_5_central_lift` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
