# A Computation Gives 350, 379, and 576 for the Schur–van der Waerden Numbers at Lengths 13, 14, and 15

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/RHHTF.MVNTG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25746341  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25693338

## Abstract

Let SW(t) be the least positive integer N such that every red–blue coloring of {1,...,N} contains a red solution of x+y=z, allowing x=y, or a blue t-term arithmetic progression of positive common difference, with no symmetry or periodicity restriction. Subject to the computer-assisted checks reported in Section 3, SW(13)=350, SW(14)=379, and SW(15)=576. At each threshold we partitioned the unrestricted Boolean formula into cases and checked full partition coverage with two different checker implementations. At lengths 13 and 14, every terminal refutation was verified by both implementations. At length 15, every terminal refutation passed two builds of one LRAT checker implementation, while a second independent implementation replayed only the 86 retained terminal proof files out of 158,478. Under the same computational premises, the largest admissible cyclic modulus is 29 at lengths 13 and 14 and 41 at length 15, with no modulus cutoff and allowing composite moduli and all nonzero cyclic steps. Separately, small finite checks independent of the large refutations show that the intervals of lengths 349 and 378 admit exactly two and nine colorings of shortest period 29, respectively, and that on length 575 at t=15 there is a unique admissible coloring of shortest period 41, from which any other admissible coloring must differ in at least thirty positions (without asserting that another coloring exists). We specify all three base formulas in full. The proof files are not distributed, so independent verification of the upper bounds requires fresh refutations.

## Contents

- `paper/schur_van_der_waerden_13_14_v2.pdf`: the paper (v2, 8 pages).
- `paper/schur_van_der_waerden_13_14_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of Theorem 1.1, Corollary 4.1, Lemma 5.1, Theorem 6.1, and the Section 3.1 CNF encoding equivalence and clause counts from version 2 of the paper (see `lean/README.md`).
- `LICENSE`: license terms for the Lean formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_schur-van-der-waerden-13-14/tree/main/lean

All main results of version 2 of the paper are proved in Lean 4 (`v4.37.1`) across 10 compared declarations in `lean/RegistryChallenge.lean` (plus two combined conjunction wrappers `theorem_1_1` and `corollary_4_1`), with no `sorry` placeholders, no custom axioms, and no proof steps of this paper assumed, using named external computer checks for the three SAT refutations:

- **4 unconditional declarations:** Lemma 5.1, Theorem 6.1, Section 3.1 CNF encoding equivalence (`formula_equiv_admissible`), and Section 3.1 exact clause counts (`formula_clause_counts_general`).
- **6 conditional declarations:** Theorem 1.1 (`SW(13)=350`, `SW(14)=379`, `SW(15)=576`) and Corollary 4.1 (`M(13)=29`, `M(14)=29`, `M(15)=41`), each proved given its named external SAT unsatisfiability computer-check hypothesis from Section 3.2 of the paper (`hunsat13 : ¬ IsSatisfiable (formula 350 13)`, `hunsat14 : ¬ IsSatisfiable (formula 379 14)`, `hunsat15 : ¬ IsSatisfiable (formula 576 15)`). Those three external SAT/LRAT computer checks are assumed as explicit typed hypotheses and are not proved in this repository (and the external SAT/LRAT proof files are not distributed here, matching Section 3.2 Scope).

All 10 compared declarations are checked independently by Lean 4, `nanoda`, and `lake comparator` (`lake build && lake --no-cache comparator && lake env lean PrintAxioms.lean` from `lean/`). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for details.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_schur-van-der-waerden-13-14/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_schur-van-der-waerden-13-14/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 17:45:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981876** (`2026-12-27 18:51:23 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_schur-van-der-waerden-13-14/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_schur-van-der-waerden-13-14/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 08:46:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_schur-van-der-waerden-13-14/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_schur-van-der-waerden-13-14/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (26 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 18:33:35 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 18:33 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
