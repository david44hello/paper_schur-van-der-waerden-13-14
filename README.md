# A Computation Gives 350 and 379 for the Schur–van der Waerden Numbers at Lengths 13 and 14

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/RHHTF.MVNTG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25693339  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25693338

## Abstract

Let $\mathrm{SW}(t)$ be the least positive integer $N$ such that every red–blue coloring of $`\{1,\ldots,N\}`$ contains a red solution of $x+y=z$, allowing $x=y$, or a blue $t$-term arithmetic progression of positive common difference. Subject to the computer-assisted checks reported in Section 3, $\mathrm{SW}(13)=350$ and $\mathrm{SW}(14)=379$. At both thresholds we partitioned the unrestricted problem into cases and verified a refutation of each case with two different checker implementations. It follows that $29$ is the largest admissible cyclic modulus for both lengths, with no modulus cutoff. On the intervals of lengths $349$ and $378$, respectively, exactly two and nine admissible colorings have the shortest possible period, $29$. We specify both base formulas in full. The proof files are not distributed, so independent verification of the upper bounds requires fresh refutations.

## Contents

- `paper/schur_van_der_waerden_13_14_v1.pdf`: the paper (v1, 5 pages).
- `paper/schur_van_der_waerden_13_14_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 17:45:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981876** (`2026-12-27 18:51:23 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
