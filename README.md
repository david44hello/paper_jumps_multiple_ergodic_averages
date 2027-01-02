# Jumps Are Rare in Multiple Ergodic Averages of Commuting Maps: On Average at Most a Power of log log N

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/CPTDT.RHKFP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25811135  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25811134

## Abstract

Let S₁,…,Sₖ be commuting measure-preserving maps of a probability space, and let f₁,…,fₖ be functions bounded by one. We study how often the averages A_N(x) = N⁻¹∑_(n = 1)^N f₁(S₁ⁿx) ⋯ fₖ(Sₖⁿx) change by more than a fixed ε, when the times of the changes may depend on the starting point x. For every k ≥ 3 we prove that every fixed moment of the number of disjoint changes up to time H is at most a constant times a power of 1+log log(4H), whereas the elementary bound has order log H. For k = 3 the expected number is O(L⁴ log(2L)) with L = 1+log log(4H). For two maps and all times together, the L^q norm of the number of changes is at most Cε⁻² log²(2/ε) q⁴ log(2q) for all 0 < ε ≤ 1 and 1 ≤ q < ∞, with an absolute constant C. For k ≥ 3 and fᵢ ∈ L^(pᵢ) with 1 < pᵢ < ∞ and ∑ᵢ 1/pᵢ = 1/u < 1, we bound the r-variation of N ↦ A_N in the norm of L^u for every r > max(u,2ᵏ⁻¹,2ᵏ⁻²u/(u−1)). For invertible maps we prove almost sure convergence to zero with finite quadratic variation whenever the squares of the products of the finite box norms of two of the functions are summable over dyadic lengths, even if both individual series diverge. For products A₁ ⋯ Aₙ of commuting reversible Markov operators that change from step to step, with spectra uniformly away from −1, we prove almost sure convergence and maximal, variation and jump bounds. Almost sure convergence of A_N for three or more general commuting maps remains open.

## Contents

- `paper/jumps_multiple_ergodic_averages_v1.pdf`: the paper (v1, 87 pages).
- `paper/jumps_multiple_ergodic_averages_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 23:10:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982374** (`2026-12-30 23:17:40 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
