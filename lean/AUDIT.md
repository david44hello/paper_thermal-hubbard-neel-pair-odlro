# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ThermalHubbard.eq_3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.eq_3_nonneg` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.eq_4` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.lemma_2_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.lemma_2_1_average` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.lemma_2_1_cosh` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.lemma_2_2_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_1_1_car_ann` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_1_1_car_mixed` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_1_1_half_filling` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_1_1_order_real` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_1_2_lower_bound_limit` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_4_law_probability` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_4_second_moment` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_5_shiba` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.sec_5_strong_coupling` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_1_lower_limit` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_2_eigenvalue` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_2_identity` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_3_identity` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_1_4` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalHubbard.thm_3_4` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
