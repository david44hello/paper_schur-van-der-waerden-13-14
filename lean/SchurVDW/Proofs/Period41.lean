-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SchurVDW.Defs
public import SchurVDW.Proofs.Basic
public import SchurVDW.Proofs.PeriodCommon
public import SchurVDW.Proofs.Period41Tree

/-!
# Section 6 (part 1): Shortest-period obstruction and period-41 uniqueness on `{1, ..., 575}`

Proves unconditionally (zero SAT premises, kernel-checked):
- No admissible coloring of `{1, ..., 575}` at length `15` has any period `1 ≤ m < 41`.
- `refColoring575` is admissible and has shortest period `41`.
- Every admissible coloring of `{1, ..., 575}` at length `15` with period `41` equals
  `refColoring575`.
-/

@[expose] public section

namespace SchurVDW

/-- No admissible coloring of `{1, ..., 575}` at length `15` has any period `1 ≤ m < 41`. -/
theorem no_shorter_period_lt_41 (m : ℕ) (hm1 : 1 ≤ m) (hm41 : m < 41) (R : Finset ℕ)
    (hA : IsAdmissible 575 15 R) : ¬ HasPeriod 575 m R :=
  no_shorter_period_of_succ (q := 41) (t := 15) (by omega) (by omega) hm1 hm41 hA

/-- `refColoring575` has shortest period `41`. -/
theorem refColoring575_hasShortestPeriod : HasShortestPeriod 575 41 refColoring575 :=
  ⟨hasPeriod_periodicColoring 575 41 (by omega) redResidues41,
   fun m hm1 hm41 => no_shorter_period_lt_41 m hm1 hm41 refColoring575 lower_bound_mod41⟩

private theorem sol0_eq_inR41 : ∀ r : Fin 41, Period41Tree.sol_0 r = inR41 r.1 := by
  decide

/-- Every admissible coloring of `{1, ..., 575}` at length `15` with period `41` equals
`refColoring575`. -/
theorem unique_period41_575 (R : Finset ℕ) (hA : IsAdmissible 575 15 R)
    (hP : HasPeriod 575 41 R) : R = refColoring575 := by
  have hmod := periodic_to_fin_mod (q := 41) (t := 15) (R := R)
    (by omega) (by decide) (by omega) (by omega) (by omega) hA hP
  set S : Fin 41 → Bool := fun r => decide (repOfFin r ∈ R)
  obtain ⟨hmem, hS1, hsum, hap⟩ := hmod
  have hS1' : S 1 = true := hS1
  have hSeq : S = Period41Tree.sol_0 := Period41Tree.classify_mod41 hS1' hsum hap
  ext i
  rw [hmem i]
  simp only [refColoring575, periodicColoring, Finset.mem_filter, Finset.mem_Icc,
    mem_redResidues41_iff, and_assoc]
  rw [hSeq, sol0_eq_inR41]

end SchurVDW
