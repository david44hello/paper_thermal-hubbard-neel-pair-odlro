# Néel and Superconducting Pair Order Survive Above Absolute Zero in the Strong-Coupling Hubbard Model

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/thermal_hubbard_neel_pair_odlro_v1.pdf`](paper/thermal_hubbard_neel_pair_odlro_v1.pdf), `v1`), public LaTeX source ([`paper/thermal_hubbard_neel_pair_odlro.tex`](paper/thermal_hubbard_neel_pair_odlro.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Néel and Superconducting Pair Order Survive Above Absolute Zero in the Strong-Coupling Hubbard Model*.

## Summary

We prove antiferromagnetic long-range order at positive temperature in the half-filled repulsive Hubbard model on `ℤ^d` for every `d ≥ 3`. For sufficiently large `U/t`, the staggered spin structure factor per site has a positive lower bound, uniform in the volume, throughout `0 < T ≤ c_d t²/U`. This resolves the positive-temperature strong-coupling regime of Lieb's 1993 Problem 1 for the symmetric grand-canonical state. We work with the full grand-canonical Gibbs state at the symmetric chemical potential, with no applied field or additional exchange interaction. The result holds for every pattern of real nearest-neighbour hopping strengths in a fixed relative neighbourhood of `t`. It gives superconducting off-diagonal long-range order of on-site pairs and staggered charge order in the attractive Hubbard model at the same coupling strengths and temperatures, and thermal Néel order in the spin-1/2 Heisenberg antiferromagnet in every dimension `d ≥ 3`, both for uniform couplings and for arbitrary near-uniform bond-by-bond couplings. Starting from the ground-state methods of Mishra and Senthilkumar, we control spin currents by a pressure bound on the imaginary-time circle and angular fluctuations by the relative entropy of a tilted measurement. The deduction of the main results from the multiscale estimate is verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/thermal_hubbard_neel_pair_odlro_v1.pdf` | Frozen `v1` manuscript PDF (31 pages) |
| `paper/thermal_hubbard_neel_pair_odlro.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`25` mapped declarations across `35` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`25` distinct mapped declarations across `25` mapped rows of `35` total rows: `19` unconditional + `6` conditional, `0` custom axioms, `0` cited axioms; `10` rows including the multiscale estimate `(26)` remain outside the formalization):** Theorems `1.1–1.4` (order bounds) are derived in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from one explicit hypothesis that remains outside the formalization — the alignment consequence, for one box at the largest dyadic scale, of the paper's own multiscale estimate `(26)` of Section `4` — and Theorem `3.4` is derived given the pressure bound of Proposition `3.3`. The proofs were checked with `lake comparator` using `nanoda 0.4.32`. Unconditional (`19` rows, using Lean's three standard axioms with no further hypotheses) formalizations cover the identities `p_N = 2 q_N / 3` and `c_N = 4 q_N / 3` of Theorems `1.2` and `1.3` at every positive temperature, the pair-matrix eigenvalue bound `≥ 2 N q_N / 3`, the strong-coupling limit at fixed volume and temperature behind Theorem `1.4`, the partial particle-hole (Shiba) transformation, half filling, CAR anticommutation relations, equations `(3)` and `(4)`, Lemma `2.1` `(5)–(7)`, part `(1)` of Lemma `2.2` (local charge bound), and the product measurement law and second moment. Ten rows (estimate `(26)` and the multiscale induction, Lemma `2.2(2)`, Theorems `2.3–2.4`, Lemmas `3.1–3.2`, Proposition `3.3`, Theorem `3.5`, Lemma `4.1`, and Appendix A) are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
