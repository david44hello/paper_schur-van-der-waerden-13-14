-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SchurVDW.Defs
import SchurVDW.Proofs.Basic
import SchurVDW.Proofs.Formula
import SchurVDW.Proofs.Period29
import SchurVDW.Proofs.Period41
import SchurVDW.Proofs.Separation575

/-!
# Statements of the main results

Theorem numbers match version 2 of the paper. The three external SAT unsatisfiability
premises `¬ IsSatisfiable (formula 350 13)`, `¬ IsSatisfiable (formula 379 14)`, and
`¬ IsSatisfiable (formula 576 15)` are explicit typed hypotheses in Theorem 1.1 and
Corollary 4.1 (each length derived independently from its own premise); Lemma 5.1,
Theorem 6.1, the lower constructions, and the CNF encoding equivalence and clause counts
are unconditional.
-/

@[expose] public section

namespace SchurVDW

/-- **Theorem 1.1 (length 13).** Given the explicit external unsatisfiability premise for the
base CNF formula `F_{350,13}`, we have `SW(13) = 350`. -/
theorem theorem_1_1_len13 (hunsat13 : ¬ IsSatisfiable (formula 350 13)) :
    IsSWNumber 13 350 := by
  have hno : ¬ HasAdmissible 350 13 :=
    fun h => hunsat13 ((formula_equiv_admissible_proof 350 13 (by omega) (by omega)).2.mpr h)
  have hyes : HasAdmissible 349 13 :=
    ⟨periodicColoring 349 29 redResidues29, lower_bound_mod29_general 13 (by omega)⟩
  exact isSWNumber_of_bounds (by omega) hno hyes

/-- **Theorem 1.1 (length 14).** Given the explicit external unsatisfiability premise for the
base CNF formula `F_{379,14}`, we have `SW(14) = 379`. -/
theorem theorem_1_1_len14 (hunsat14 : ¬ IsSatisfiable (formula 379 14)) :
    IsSWNumber 14 379 := by
  have hno : ¬ HasAdmissible 379 14 :=
    fun h => hunsat14 ((formula_equiv_admissible_proof 379 14 (by omega) (by omega)).2.mpr h)
  have hyes : HasAdmissible 378 14 :=
    ⟨periodicColoring 378 29 redResidues29, lower_bound_mod29_general 14 (by omega)⟩
  exact isSWNumber_of_bounds (by omega) hno hyes

/-- **Theorem 1.1 (length 15).** Given the explicit external unsatisfiability premise for the
base CNF formula `F_{576,15}`, we have `SW(15) = 576`. -/
theorem theorem_1_1_len15 (hunsat15 : ¬ IsSatisfiable (formula 576 15)) :
    IsSWNumber 15 576 := by
  have hno : ¬ HasAdmissible 576 15 :=
    fun h => hunsat15 ((formula_equiv_admissible_proof 576 15 (by omega) (by omega)).2.mpr h)
  have hyes : HasAdmissible 575 15 := ⟨refColoring575, lower_bound_mod41⟩
  exact isSWNumber_of_bounds (by omega) hno hyes

/-- **Theorem 1.1 (combined).** Given the three separate explicit external unsatisfiability
premises for `F_{350,13}`, `F_{379,14}`, and `F_{576,15}`, we have `SW(13) = 350`,
`SW(14) = 379`, and `SW(15) = 576`. -/
theorem theorem_1_1
    (hunsat13 : ¬ IsSatisfiable (formula 350 13))
    (hunsat14 : ¬ IsSatisfiable (formula 379 14))
    (hunsat15 : ¬ IsSatisfiable (formula 576 15)) :
    IsSWNumber 13 350 ∧ IsSWNumber 14 379 ∧ IsSWNumber 15 576 :=
  ⟨theorem_1_1_len13 hunsat13, theorem_1_1_len14 hunsat14, theorem_1_1_len15 hunsat15⟩

/-- **Corollary 4.1 (length 13).** Given the explicit external unsatisfiability premise for
`F_{350,13}`, the largest admissible cyclic modulus (allowing composite moduli and all nonzero
cyclic steps) at length `13` is `M(13) = 29`. -/
theorem corollary_4_1_len13 (hunsat13 : ¬ IsSatisfiable (formula 350 13)) :
    IsLargestCyclicModulus 13 29 := by
  have hno : ¬ HasAdmissible 350 13 :=
    fun h => hunsat13 ((formula_equiv_admissible_proof 350 13 (by omega) (by omega)).2.mpr h)
  exact isLargestCyclicModulus_of_unsat (by omega) (isCyclicAdmissible_29 13 (by omega)) hno (by omega)

/-- **Corollary 4.1 (length 14).** Given the explicit external unsatisfiability premise for
`F_{379,14}`, the largest admissible cyclic modulus at length `14` is `M(14) = 29`. -/
theorem corollary_4_1_len14 (hunsat14 : ¬ IsSatisfiable (formula 379 14)) :
    IsLargestCyclicModulus 14 29 := by
  have hno : ¬ HasAdmissible 379 14 :=
    fun h => hunsat14 ((formula_equiv_admissible_proof 379 14 (by omega) (by omega)).2.mpr h)
  exact isLargestCyclicModulus_of_unsat (by omega) (isCyclicAdmissible_29 14 (by omega)) hno (by omega)

/-- **Corollary 4.1 (length 15).** Given the explicit external unsatisfiability premise for
`F_{576,15}`, the largest admissible cyclic modulus at length `15` is `M(15) = 41`. -/
theorem corollary_4_1_len15 (hunsat15 : ¬ IsSatisfiable (formula 576 15)) :
    IsLargestCyclicModulus 15 41 := by
  have hno : ¬ HasAdmissible 576 15 :=
    fun h => hunsat15 ((formula_equiv_admissible_proof 576 15 (by omega) (by omega)).2.mpr h)
  exact isLargestCyclicModulus_of_unsat (by omega) isCyclicAdmissible_41 hno (by omega)

/-- **Corollary 4.1 (combined).** Under the three separate unsatisfiability premises of
Theorem 1.1, `M(13) = 29`, `M(14) = 29`, and `M(15) = 41`. -/
theorem corollary_4_1
    (hunsat13 : ¬ IsSatisfiable (formula 350 13))
    (hunsat14 : ¬ IsSatisfiable (formula 379 14))
    (hunsat15 : ¬ IsSatisfiable (formula 576 15)) :
    IsLargestCyclicModulus 13 29 ∧ IsLargestCyclicModulus 14 29 ∧ IsLargestCyclicModulus 15 41 :=
  ⟨corollary_4_1_len13 hunsat13, corollary_4_1_len14 hunsat14, corollary_4_1_len15 hunsat15⟩

/-- **Section 5 and Lemma 5.1 (unconditional).** For `t ∈ {12, 13, 14}` on `{1, ..., 29(t-1)+1}`
(lengths `320`, `349`, `378`), no admissible coloring has any period `1 ≤ m < 29`, and the
numbers of labeled admissible colorings of period `29` (equivalently shortest period `29`) are
`2`, `2`, and `9`, respectively. -/
theorem lemma_5_1 :
    (∀ m : ℕ, 1 ≤ m → m < 29 → ∀ R : Finset ℕ, IsAdmissible 320 12 R → ¬ HasPeriod 320 m R) ∧
    (∀ m : ℕ, 1 ≤ m → m < 29 → ∀ R : Finset ℕ, IsAdmissible 349 13 R → ¬ HasPeriod 349 m R) ∧
    (∀ m : ℕ, 1 ≤ m → m < 29 → ∀ R : Finset ℕ, IsAdmissible 378 14 R → ¬ HasPeriod 378 m R) ∧
    (∃ S : Finset (Finset ℕ), S.card = 2 ∧
      ∀ R : Finset ℕ, R ∈ S ↔ IsAdmissible 320 12 R ∧ HasShortestPeriod 320 29 R) ∧
    (∃ S : Finset (Finset ℕ), S.card = 2 ∧
      ∀ R : Finset ℕ, R ∈ S ↔ IsAdmissible 349 13 R ∧ HasShortestPeriod 349 29 R) ∧
    (∃ S : Finset (Finset ℕ), S.card = 9 ∧
      ∀ R : Finset ℕ, R ∈ S ↔ IsAdmissible 378 14 R ∧ HasShortestPeriod 378 29 R) :=
  lemma_5_1_proof

/-- **Section 6 and Theorem 6.1 (unconditional).** At length `15` on `{1, ..., 575}`, no
admissible coloring has any period `1 ≤ m < 41`, `refColoring575` is the unique admissible
coloring of period `41` (equivalently shortest period `41`), and every other admissible
coloring on `{1, ..., 575}` differs from `refColoring575` in at least `30` positions. -/
theorem theorem_6_1 :
    (∀ m : ℕ, 1 ≤ m → m < 41 → ∀ R : Finset ℕ, IsAdmissible 575 15 R → ¬ HasPeriod 575 m R) ∧
    IsAdmissible 575 15 refColoring575 ∧
    HasShortestPeriod 575 41 refColoring575 ∧
    (∀ R : Finset ℕ, IsAdmissible 575 15 R → HasPeriod 575 41 R → R = refColoring575) ∧
    (∀ R : Finset ℕ, IsAdmissible 575 15 R → R ≠ refColoring575 →
      30 ≤ hammingDist 575 R refColoring575) :=
  ⟨no_shorter_period_lt_41, lower_bound_mod41, refColoring575_hasShortestPeriod,
   unique_period41_575, separation_575⟩

/-- **Section 3.1 (CNF encoding equivalence, unconditional).** For all `N ≥ 1` and `t ≥ 2`,
satisfying Boolean assignments of `F_{N,t}` on `{1, ..., N}` correspond bijectively to
admissible colorings of `{1, ..., N}` at length `t`, and `F_{N,t}` is satisfiable iff
`{1, ..., N}` has an admissible coloring at length `t`. -/
theorem formula_equiv_admissible (N t : ℕ) (hN : 1 ≤ N) (ht : 2 ≤ t) :
    Nonempty ({ v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool // SatisfiesOn N v (formula N t) } ≃
      { R : Finset ℕ // IsAdmissible N t R }) ∧
    (IsSatisfiable (formula N t) ↔ HasAdmissible N t) :=
  formula_equiv_admissible_proof N t hN ht

/-- **Section 3.1 (exact clause counts, unconditional).** For all `N ≥ 1` and `t ≥ 2`, writing
`D = (N - 1) / (t - 1)`, the base formula `F_{N,t}` has `N * N / 4` sum clauses (including
doublings), `D * N - (t - 1) * D * (D + 1) / 2` progression clauses, and concrete totals
`30625 + 4930 = 35555` at `(350, 13)`, `35910 + 5336 = 41246` at `(379, 14)`, and
`82944 + 11562 = 94506` at `(576, 15)`. -/
theorem formula_clause_counts_general (N t : ℕ) (hN : 1 ≤ N) (ht : 2 ≤ t) :
    (sumClauses N).length = N * N / 4 ∧
    (apClauses N t).length =
      ((N - 1) / (t - 1)) * N - (t - 1) * ((N - 1) / (t - 1)) * (((N - 1) / (t - 1)) + 1) / 2 ∧
    ((sumClauses 350).length = 30625 ∧ (apClauses 350 13).length = 4930 ∧
      (formula 350 13).length = 35555) ∧
    ((sumClauses 379).length = 35910 ∧ (apClauses 379 14).length = 5336 ∧
      (formula 379 14).length = 41246) ∧
    ((sumClauses 576).length = 82944 ∧ (apClauses 576 15).length = 11562 ∧
      (formula 576 15).length = 94506) :=
  formula_clause_counts_general_proof N t hN ht

end SchurVDW
