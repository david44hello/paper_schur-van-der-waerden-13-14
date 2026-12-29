-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SchurVDW.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Push

/-!
# Lower constructions, monotonicity, cyclic transfer, Theorem 1.1, and Corollary 4.1

Proves:
- Initial-segment restriction for admissible colorings (`IsAdmissible.mono`).
- General periodic lower construction and cyclic admissibility for `B` mod 29 (`t ≥ 12`)
  and `R` mod 41 (`t = 15`).
- Cyclic-to-interval transfer `(t - 1) * q < SW(t)` allowing composite moduli.
- Independent derivation of Theorem 1.1 (`SW(13) = 350`, `SW(14) = 379`, `SW(15) = 576`)
  and Corollary 4.1 (`M(13) = 29`, `M(14) = 29`, `M(15) = 41`) from each separate
  unsatisfiability premise.
-/

@[expose] public section

namespace SchurVDW

/-- Initial-segment restriction: if `R` is admissible on `{1, ..., N}` and `M ≤ N`,
then `R ∩ {1, ..., M}` is admissible on `{1, ..., M}`. -/
theorem IsAdmissible.mono {M N t : ℕ} {R : Finset ℕ} (hMN : M ≤ N) (hR : IsAdmissible N t R) :
    IsAdmissible M t (R.filter (· ≤ M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    have h1 := Finset.mem_Icc.mp (hR.1 hx.1)
    exact Finset.mem_Icc.mpr ⟨h1.1, hx.2⟩
  · rintro ⟨x, y, hx1, hy1, hxyM, hx, hy, hxy⟩
    rw [Finset.mem_filter] at hx hy hxy
    exact hR.2.1 ⟨x, y, hx1, hy1, le_trans hxyM hMN, hx.1, hy.1, hxy.1⟩
  · rintro ⟨a, d, ha1, hd1, hblue⟩
    refine hR.2.2 ⟨a, d, ha1, hd1, fun j hj => ?_⟩
    obtain ⟨hle, hnot⟩ := hblue j hj
    refine ⟨le_trans hle hMN, fun hmem => hnot ?_⟩
    exact Finset.mem_filter.mpr ⟨hmem, hle⟩

theorem HasAdmissible.mono {M N t : ℕ} (hMN : M ≤ N) (h : HasAdmissible N t) :
    HasAdmissible M t := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.filter (· ≤ M), hR.mono hMN⟩

/-- Boolean membership test for `redResidues29`. -/
def inB29 (r : ℕ) : Bool :=
  r == 1 || r == 3 || r == 7 || r == 12 || r == 17 || r == 22 || r == 26 || r == 28

theorem mem_redResidues29_iff (r : ℕ) : r ∈ redResidues29 ↔ inB29 r = true := by
  simp [redResidues29, inB29, or_assoc]

theorem inB29_sum_free :
    ∀ x : Fin 29, ∀ y : Fin 29, inB29 x.1 = true → inB29 y.1 = true →
      inB29 ((x.1 + y.1) % 29) = false := by
  decide

theorem inB29_hits_ap12 :
    ∀ a : Fin 29, ∀ d : Fin 29, d.1 ≠ 0 →
      ∃ j : Fin 12, inB29 ((a.1 + j.1 * d.1) % 29) = true := by
  decide

/-- Boolean membership test for `redResidues41`. -/
def inR41 (r : ℕ) : Bool :=
  r == 1 || r == 4 || r == 10 || r == 16 || r == 18 ||
  r == 23 || r == 25 || r == 31 || r == 37 || r == 40

theorem mem_redResidues41_iff (r : ℕ) : r ∈ redResidues41 ↔ inR41 r = true := by
  simp [redResidues41, inR41, or_assoc]

theorem inR41_sum_free :
    ∀ x : Fin 41, ∀ y : Fin 41, inR41 x.1 = true → inR41 y.1 = true →
      inR41 ((x.1 + y.1) % 41) = false := by
  decide

theorem inR41_hits_ap15 :
    ∀ a : Fin 41, ∀ d : Fin 41, d.1 ≠ 0 →
      ∃ j : Fin 15, inR41 ((a.1 + j.1 * d.1) % 41) = true := by
  decide

/-- General periodic lower construction on `{1, ..., q * (t - 1) + 1}` with Buehler's
endpoint argument (`1 ∈ B`). -/
theorem isAdmissible_periodicColoring_succ {q t : ℕ} {B : Finset ℕ}
    (hq : 2 ≤ q) (ht : 2 ≤ t) (h1 : 1 ∈ B)
    (hsum : ∀ x < q, ∀ y < q, x ∈ B → y ∈ B → (x + y) % q ∉ B)
    (hap : ∀ a < q, ∀ d < q, d ≠ 0 → ∃ j < t, (a + j * d) % q ∈ B) :
    IsAdmissible (q * (t - 1) + 1) t (periodicColoring (q * (t - 1) + 1) q B) := by
  have hq0 : 0 < q := by omega
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · rintro ⟨x, y, _, _, _, hx, hy, hxy⟩
    simp only [periodicColoring, Finset.mem_filter] at hx hy hxy
    have hmod : (x + y) % q = (x % q + y % q) % q := Nat.add_mod x y q
    rw [hmod] at hxy
    exact hsum (x % q) (Nat.mod_lt x hq0) (y % q) (Nat.mod_lt y hq0) hx.2 hy.2 hxy.2
  · rintro ⟨a, d, ha1, hd1, hblue⟩
    by_cases hdq : d % q = 0
    · -- Step divisible by `q`: `d ≥ q`, forcing `a = 1`, which is red since `1 ∈ B`.
      have hd_ge : q ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdq)
      have hlast : a + (t - 1) * d ≤ q * (t - 1) + 1 := (hblue (t - 1) (by omega)).1
      have hmul : q * (t - 1) ≤ (t - 1) * d := by
        rw [Nat.mul_comm q (t - 1)]
        exact Nat.mul_le_mul_left (t - 1) hd_ge
      have ha_eq : a = 1 := by omega
      have h0 := (hblue 0 (by omega)).2
      simp only [Nat.zero_mul, Nat.add_zero, ha_eq, periodicColoring, Finset.mem_filter,
        Finset.mem_Icc] at h0
      have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
      exact h0 ⟨⟨le_refl 1, by omega⟩, by simpa [h1mod] using h1⟩
    · -- Nonzero step mod `q`: covered by the cyclic gap calculation.
      obtain ⟨j, hjt, hjB⟩ := hap (a % q) (Nat.mod_lt a hq0) (d % q) (Nat.mod_lt d hq0) hdq
      obtain ⟨hjle, hjnot⟩ := hblue j hjt
      refine hjnot ?_
      simp only [periodicColoring, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hjle⟩, ?_⟩
      have hmod : (a + j * d) % q = (a % q + j * (d % q)) % q := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [hmod]
      exact hjB

/-- Periodicity of `periodicColoring N q B`. -/
theorem hasPeriod_periodicColoring (N q : ℕ) (hq : 1 ≤ q) (B : Finset ℕ) :
    HasPeriod N q (periodicColoring N q B) := by
  refine ⟨hq, fun i hi1 hiq => ?_⟩
  simp only [periodicColoring, Finset.mem_filter, Finset.mem_Icc]
  have hmod : (i + q) % q = i % q := Nat.add_mod_right i q
  rw [hmod]
  constructor
  · rintro ⟨_, hB⟩; exact ⟨⟨by omega, hiq⟩, hB⟩
  · rintro ⟨_, hB⟩; exact ⟨⟨hi1, by omega⟩, hB⟩

/-- Unconditional mod-29 lower construction for every `t ≥ 12` on `{1, ..., 29(t-1)+1}`. -/
theorem lower_bound_mod29_general (t : ℕ) (ht : 12 ≤ t) :
    IsAdmissible (29 * (t - 1) + 1) t (periodicColoring (29 * (t - 1) + 1) 29 redResidues29) := by
  apply isAdmissible_periodicColoring_succ (by omega) (by omega)
  · simp [redResidues29]
  · intro x hx y hy hxB hyB hxyB
    rw [mem_redResidues29_iff] at hxB hyB hxyB
    have hf := inB29_sum_free ⟨x, hx⟩ ⟨y, hy⟩ hxB hyB
    rw [hxyB] at hf
    exact Bool.noConfusion hf
  · intro a ha d hd hd0
    obtain ⟨⟨j, hj12⟩, hjB⟩ := inB29_hits_ap12 ⟨a, ha⟩ ⟨d, hd⟩ hd0
    exact ⟨j, by omega, (mem_redResidues29_iff _).mpr hjB⟩

/-- Unconditional mod-41 lower construction on `{1, ..., 575}` at length `15`. -/
theorem lower_bound_mod41 : IsAdmissible 575 15 refColoring575 := by
  have h := isAdmissible_periodicColoring_succ (q := 41) (t := 15) (B := redResidues41)
    (by omega) (by omega) (by simp [redResidues41])
    (fun x hx y hy hxB hyB hxyB => by
      rw [mem_redResidues41_iff] at hxB hyB hxyB
      have hf := inR41_sum_free ⟨x, hx⟩ ⟨y, hy⟩ hxB hyB
      rw [hxyB] at hf
      exact Bool.noConfusion hf)
    (fun a ha d hd hd0 => by
      obtain ⟨⟨j, hj15⟩, hjB⟩ := inR41_hits_ap15 ⟨a, ha⟩ ⟨d, hd⟩ hd0
      exact ⟨j, hj15, (mem_redResidues41_iff _).mpr hjB⟩)
  simpa [refColoring575] using h

/-- `29` is an admissible cyclic modulus for every `t ≥ 12`. -/
theorem isCyclicAdmissible_29 (t : ℕ) (ht : 12 ≤ t) : IsCyclicAdmissible t 29 := by
  refine ⟨by omega, { z : ZMod 29 | inB29 z.val = true }, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy hxy
    have hval : (x + y).val = (x.val + y.val) % 29 := ZMod.val_add x y
    rw [hval] at hxy
    have hf := inB29_sum_free ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ hx hy
    rw [hxy] at hf
    exact Bool.noConfusion hf
  · intro a d hd
    have hdval : d.val ≠ 0 := by
      intro h0
      exact hd ((ZMod.val_eq_zero d).mp h0)
    obtain ⟨⟨j, hj12⟩, hjB⟩ := inB29_hits_ap12 ⟨a.val, a.val_lt⟩ ⟨d.val, d.val_lt⟩ hdval
    refine ⟨j, by omega, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hval : (a + (j : ZMod 29) * d).val = (a.val + j * d.val) % 29 := by
      rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [hval]
    exact hjB

/-- `41` is an admissible cyclic modulus at length `15`. -/
theorem isCyclicAdmissible_41 : IsCyclicAdmissible 15 41 := by
  refine ⟨by omega, { z : ZMod 41 | inR41 z.val = true }, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy hxy
    have hval : (x + y).val = (x.val + y.val) % 41 := ZMod.val_add x y
    rw [hval] at hxy
    have hf := inR41_sum_free ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ hx hy
    rw [hxy] at hf
    exact Bool.noConfusion hf
  · intro a d hd
    have hdval : d.val ≠ 0 := by
      intro h0
      exact hd ((ZMod.val_eq_zero d).mp h0)
    obtain ⟨⟨j, hj15⟩, hjB⟩ := inR41_hits_ap15 ⟨a.val, a.val_lt⟩ ⟨d.val, d.val_lt⟩ hdval
    refine ⟨j, hj15, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hval : (a + (j : ZMod 41) * d).val = (a.val + j * d.val) % 41 := by
      rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [hval]
    exact hjB

/-- Cyclic-to-interval transfer (Section 4): any admissible cyclic modulus `q ≥ 2`
(including composite moduli) at length `t ≥ 2` yields an admissible coloring of
`{1, ..., (t - 1) * q}`. -/
theorem cyclic_transfer (t q : ℕ) (ht : 2 ≤ t) (hq : IsCyclicAdmissible t q) :
    HasAdmissible ((t - 1) * q) t := by
  classical
  obtain ⟨hq2, A, hsum, hap⟩ := hq
  have : NeZero q := ⟨by omega⟩
  refine ⟨(Finset.Icc 1 ((t - 1) * q)).filter (fun i => (i : ZMod q) ∈ A),
    Finset.filter_subset _ _, ?_, ?_⟩
  · rintro ⟨x, y, _, _, _, hx, hy, hxy⟩
    simp only [Finset.mem_filter] at hx hy hxy
    have hcast : ((x + y : ℕ) : ZMod q) = (x : ZMod q) + (y : ZMod q) := Nat.cast_add x y
    rw [hcast] at hxy
    exact hsum (x : ZMod q) hx.2 (y : ZMod q) hy.2 hxy.2
  · rintro ⟨a, d, ha1, hd1, hblue⟩
    have hlast : a + (t - 1) * d ≤ (t - 1) * q := (hblue (t - 1) (by omega)).1
    have hd_lt : d < q := by
      by_contra hge
      push Not at hge
      have hmul : (t - 1) * q ≤ (t - 1) * d := Nat.mul_le_mul_left (t - 1) hge
      omega
    have hd_ne : (d : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp h0
      have hle : q ≤ d := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨j, hjt, hjA⟩ := hap (a : ZMod q) (d : ZMod q) hd_ne
    obtain ⟨hjle, hjnot⟩ := hblue j hjt
    refine hjnot ?_
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hjle⟩, ?_⟩
    simpa [Nat.cast_add, Nat.cast_mul] using hjA

/-- Helper: `¬ HasAdmissible N t` plus `HasAdmissible (N - 1) t` gives `IsSWNumber t N`. -/
theorem isSWNumber_of_bounds {t N : ℕ} (hN : 1 ≤ N)
    (hno : ¬ HasAdmissible N t) (hyes : HasAdmissible (N - 1) t) :
    IsSWNumber t N :=
  ⟨hN, hno, fun M _ hMN => hyes.mono (by omega)⟩

/-- Helper: `¬ HasAdmissible N t` plus `IsCyclicAdmissible t q` and `N ≤ (t - 1) * (q + 1)`
gives `IsLargestCyclicModulus t q`. -/
theorem isLargestCyclicModulus_of_unsat {t N q : ℕ} (ht : 2 ≤ t)
    (hq : IsCyclicAdmissible t q) (hno : ¬ HasAdmissible N t)
    (hbound : N ≤ (t - 1) * (q + 1)) :
    IsLargestCyclicModulus t q := by
  refine ⟨hq, fun q' hq' => ?_⟩
  by_contra hgt
  push Not at hgt
  have hge : q + 1 ≤ q' := hgt
  have hNle : N ≤ (t - 1) * q' := le_trans hbound (Nat.mul_le_mul_left (t - 1) hge)
  exact hno ((cyclic_transfer t q' ht hq').mono hNle)

end SchurVDW
