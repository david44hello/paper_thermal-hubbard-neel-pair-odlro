# Néel and Superconducting Pair Order Survive Above Absolute Zero in the Strong-Coupling Hubbard Model

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/DRSOO.KSTJG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25550684  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25349471  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04547

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`, `comparator/`).

## Summary

We prove antiferromagnetic long-range order at positive temperature in the half-filled repulsive Hubbard model on `ℤ^d` for every `d ≥ 3`. For sufficiently large `U/t`, the staggered spin structure factor per site has a positive lower bound, uniform in the volume, throughout `0 < T ≤ c_d t²/U`. This resolves the positive-temperature strong-coupling regime of Lieb's 1993 Problem 1 for the symmetric grand-canonical state. We work with the full grand-canonical Gibbs state at the symmetric chemical potential, with no applied field or additional exchange interaction. The result holds for every pattern of real nearest-neighbour hopping strengths in a fixed relative neighbourhood of `t`. It gives superconducting off-diagonal long-range order of on-site pairs and staggered charge order in the attractive Hubbard model at the same coupling strengths and temperatures, and thermal Néel order in the spin-1/2 Heisenberg antiferromagnet in every dimension `d ≥ 3`, both for uniform couplings and for arbitrary near-uniform bond-by-bond couplings. Starting from the ground-state methods of Mishra and Senthilkumar, we control spin currents by a pressure bound on the imaginary-time circle and angular fluctuations by the relative entropy of a tilted measurement.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/thermal_hubbard_neel_pair_odlro_v2.pdf` | Manuscript PDF (`v2`, 31 pages) |
| `paper/thermal_hubbard_neel_pair_odlro_v2.tex` | LaTeX source (`v2`) |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_thermal-hubbard-neel-pair-odlro/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 19 of 25 checked statements are proved unconditionally (the anticommutation relations, half filling, and the reality of the order parameter in Section 1.1, the limit of the lower bound in Section 1.2, the two identities and an eigenvalue bound for Theorems 1.2 and 1.3, Equations 3 and 4, Lemma 2.1, Part 1 of Lemma 2.2, the law and the second moment of the measurement in Section 4, and the particle-hole transformation and the strong-coupling limit of the order parameter in Section 5), and 6 (the order bounds in Theorems 1.1–1.4, the lower limit in Theorem 1.1, and Theorem 3.4) are proved from two estimates that this paper proves by hand: the consequence of Equation 26 at the largest scale, for Theorem 1.1 and through it for Theorems 1.2–1.4, and the bound of Proposition 3.3, for Theorem 3.4, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Part 2 of Lemma 2.2, Theorems 2.3, 2.4, and 3.5, Lemmas 3.1, 3.2, and 4.1, and Propositions 3.3 and A.1 are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:30:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
