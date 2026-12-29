<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using named external computer checks for the three SAT refutations (listed below), with no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's own kernel checked every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 10 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_schur-van-der-waerden-13-14/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# A Computation Gives 350, 379, and 576 for the Schur–van der Waerden Numbers at Lengths 13, 14, and 15

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_schur-van-der-waerden-13-14).

## Summary of what is proved and what is assumed

All ten compared declarations in [`RegistryChallenge.lean`](RegistryChallenge.lean) (and the two combined conjunction wrappers `theorem_1_1` and `corollary_4_1` in [`SchurVDW/Paper/Statements.lean`](SchurVDW/Paper/Statements.lean)) are proved in Lean 4 (`v4.37.1`) using only Lean's three standard axioms, with no `sorry` and no custom axioms:

- **Unconditional results (4 of 10 compared declarations):**
  - **Lemma 5.1 (`SchurVDW.lemma_5_1`):** For `t ∈ {12, 13, 14}` on `{1, ..., 29(t-1)+1}` (lengths `320`, `349`, `378`), no admissible coloring has any period `1 ≤ m < 29`, and the numbers of labeled admissible colorings of period `29` (equivalently shortest period `29`) are `2`, `2`, and `9`, respectively.
  - **Theorem 6.1 (`SchurVDW.theorem_6_1`):** At length `15` on `{1, ..., 575}`, no admissible coloring has any period `1 ≤ m < 41`, `refColoring575` is the unique admissible coloring of period `41` (equivalently shortest period `41`), and every other admissible coloring on `{1, ..., 575}` differs from `refColoring575` in at least `30` positions. (As in the paper, this does not assert that a second admissible coloring exists or that distance `30` is attained.)
  - **Section 3.1 CNF encoding equivalence (`SchurVDW.formula_equiv_admissible`):** For all `N ≥ 1` and `t ≥ 2`, satisfying Boolean assignments of `formula N t` on `{1, ..., N}` correspond bijectively to admissible colorings of `{1, ..., N}` at length `t`, and `formula N t` is satisfiable if and only if `{1, ..., N}` has an admissible coloring at length `t`.
  - **Section 3.1 exact clause counts (`SchurVDW.formula_clause_counts_general`):** For all `N ≥ 1` and `t ≥ 2`, with `D = (N - 1) / (t - 1)`, `sumClauses N` has length `N * N / 4`, `apClauses N t` has length `D * N - (t - 1) * D * (D + 1) / 2`, and the concrete totals at `(350, 13)`, `(379, 14)`, and `(576, 15)` are `35555`, `41246`, and `94506`.
- **Conditional results (6 of 10 compared declarations, plus the 2 combined wrappers `theorem_1_1` and `corollary_4_1`):**
  - **Theorem 1.1 (`SchurVDW.theorem_1_1_len13`, `SchurVDW.theorem_1_1_len14`, `SchurVDW.theorem_1_1_len15`):** `SW(13) = 350`, `SW(14) = 379`, and `SW(15) = 576`, each proved from its own explicit external computer-check hypothesis (`¬ IsSatisfiable (formula 350 13)`, `¬ IsSatisfiable (formula 379 14)`, or `¬ IsSatisfiable (formula 576 15)`) together with the unconditional Lean proofs of the lower constructions (`[349]`, `[378]`, `[575]`) and the CNF encoding equivalence.
  - **Corollary 4.1 (`SchurVDW.corollary_4_1_len13`, `SchurVDW.corollary_4_1_len14`, `SchurVDW.corollary_4_1_len15`):** The largest admissible cyclic moduli (allowing composite moduli and all nonzero cyclic steps) are `M(13) = 29`, `M(14) = 29`, and `M(15) = 41`, each proved from its corresponding external SAT unsatisfiability hypothesis together with the unconditional Lean proofs of cyclic admissibility for moduli `29` and `41` and the interval transfer theorem.

### Named external computer-check premises and scope

Theorem 1.1 and Corollary 4.1 take three explicit typed hypotheses representing the external SAT unsatisfiability checks reported in Section 3.2 of the paper:

1. `hunsat13 : ¬ IsSatisfiable (formula 350 13)`
2. `hunsat14 : ¬ IsSatisfiable (formula 379 14)`
3. `hunsat15 : ¬ IsSatisfiable (formula 576 15)`

These three external SAT/LRAT refutation executions and partition-coverage certificates are **not** formalized in Lean and are **not** distributed in this repository (matching Section 3.2 Scope of the paper). Likewise, the ASCII DIMACS byte serialization and SHA-256 digests listed at the end of Section 3.1 are not formalized in Lean; Lean formalizes the exact formula `formula N t` as a structured list of clauses matching the Section 3.1 specification.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guide to the files and proofs, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the line-by-line mapping to version 2 of the paper.

## How to verify

Install Lean 4 via [`elan`](https://github.com/leanprover/elan) (the pinned toolchain in [`lean-toolchain`](lean-toolchain) is `leanprover/lean4:v4.37.1`), then run from this `lean/` directory:

```bash
lake build && lake --no-cache comparator && lake env lean PrintAxioms.lean
```

Expected output:

- `lake build` finishes with exit code `0` and no `sorry` warnings on `SchurVDW` or `RegistrySolution`.
- `lake --no-cache comparator` prints `nanoda kernel accepts the solution` and ends with `Your solution is okay!` (exit code `0`).
- `lake env lean PrintAxioms.lean` lists all twelve declarations in `SchurVDW.Paper.Statements` depending only on Lean's three standard axioms (exit code `0`).

Alternatively, run `./scripts/check.sh` from this `lean/` directory to verify the frozen statement checksums, scan for forbidden proof constructs, build the project, run Comparator, and print axioms.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [`../LICENSE`](../LICENSE).
