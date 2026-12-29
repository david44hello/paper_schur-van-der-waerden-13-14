-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SchurVDW.Defs
import Mathlib.Data.Finset.Basic

/-!
# Shared periodicity lemmas (Sections 5 and 6)

Proves:
- `no_shorter_period_of_succ`: any admissible coloring of `{1, ..., q * (t - 1) + 1}`
  (`q ≥ 2`, `t ≥ 2`) has no period `1 ≤ m < q` (the two-start `1 + 1 = 2` obstruction).
- `periodic_to_fin_mod`: reduces any period-`q` admissible coloring of `{1, ..., q * (t - 1) + 1}`
  (for odd `q` with `t ≤ q` and `q + (t - 1) * (q / 2) ≤ q * (t - 1) + 1`) to a sum-free
  indicator `S : Fin q → Bool` with `S 1 = true` meeting every `t`-term nonzero-step cyclic AP.
-/

@[expose] public section

namespace SchurVDW

/-- Repeated step along a period `m`. -/
theorem period_step {N m : ℕ} {R : Finset ℕ} (hP : HasPeriod N m R) (a : ℕ) (ha : 1 ≤ a) :
    ∀ j : ℕ, a + j * m ≤ N → (a + j * m ∈ R ↔ a ∈ R)
  | 0, _ => by simp
  | j + 1, hle => by
    have h1 : a + j * m + m = a + (j + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hstep : a + j * m ∈ R ↔ a + (j + 1) * m ∈ R := by
      rw [← h1]
      exact hP.2 (a + j * m) (by omega) (by omega)
    exact hstep.symm.trans (period_step hP a ha j (by omega))

/-- Two-start obstruction (Buehler Remark 4; Sections 5 and 6): no admissible coloring of
`{1, ..., q * (t - 1) + 1}` (`q ≥ 2`, `t ≥ 2`) has any period `1 ≤ m < q`. -/
theorem no_shorter_period_of_succ {q t m : ℕ} {R : Finset ℕ}
    (hq : 2 ≤ q) (ht : 2 ≤ t) (hm1 : 1 ≤ m) (hmq : m < q)
    (hA : IsAdmissible (q * (t - 1) + 1) t R) :
    ¬ HasPeriod (q * (t - 1) + 1) m R := by
  intro hP
  have hmle : m ≤ q - 1 := by omega
  have hmul : (t - 1) * m ≤ (t - 1) * (q - 1) := Nat.mul_le_mul_left (t - 1) hmle
  have hqmul : (t - 1) * (q - 1) + (t - 1) = q * (t - 1) := by
    have h1 : (t - 1) * (q - 1 + 1) = (t - 1) * q := by
      congr 1; omega
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [Nat.mul_comm q (t - 1)]
    exact h1
  have h1red : 1 ∈ R := by
    by_contra h1not
    refine hA.2.2 ⟨1, m, le_refl 1, hm1, fun j hj => ?_⟩
    have hjle : j ≤ t - 1 := by omega
    have hjmul : j * m ≤ (t - 1) * m := Nat.mul_le_mul_right m hjle
    have hbound : 1 + j * m ≤ q * (t - 1) + 1 := by omega
    refine ⟨hbound, fun hmem => h1not ?_⟩
    exact (period_step hP 1 (le_refl 1) j hbound).mp hmem
  have h2red : 2 ∈ R := by
    by_contra h2not
    refine hA.2.2 ⟨2, m, by omega, hm1, fun j hj => ?_⟩
    have hjle : j ≤ t - 1 := by omega
    have hjmul : j * m ≤ (t - 1) * m := Nat.mul_le_mul_right m hjle
    have hbound : 2 + j * m ≤ q * (t - 1) + 1 := by omega
    refine ⟨hbound, fun hmem => h2not ?_⟩
    exact (period_step hP 2 (by omega) j hbound).mp hmem
  exact hA.2.1 ⟨1, 1, le_refl 1, le_refl 1, by omega, h1red, h1red, h2red⟩

/-- Membership in a period-`q` set on `{1, ..., N}` depends only on `i % q`. -/
theorem periodic_mem_iff_rep {N q : ℕ} {R : Finset ℕ}
    (hq : 1 ≤ q) (hP : HasPeriod N q R) :
    ∀ i : ℕ, 1 ≤ i → i ≤ N → (i ∈ R ↔ (if i % q = 0 then q else i % q) ∈ R) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi1 hiN
    by_cases hle : i ≤ q
    · by_cases heq : i = q
      · subst heq; simp
      · have hlt : i < q := by omega
        have hmod : i % q = i := Nat.mod_eq_of_lt hlt
        have hne : i ≠ 0 := by omega
        simp [hmod, hne]
    · have hi'1 : 1 ≤ i - q := by omega
      have hi'lt : i - q < i := by omega
      have hi'N : i - q ≤ N := by omega
      have hstep : i - q ∈ R ↔ i ∈ R := by
        have hadd : i - q + q = i := by omega
        simpa [hadd] using hP.2 (i - q) hi'1 (by omega)
      have hmod : (i - q) % q = i % q := by
        have h1 : (i - q + q) % q = (i - q) % q := Nat.add_mod_right (i - q) q
        have hadd : i - q + q = i := by omega
        rw [hadd] at h1
        exact h1.symm
      rw [← hstep, ih (i - q) hi'lt hi'1 hi'N, hmod]

/-- Canonical representative in `{1, ..., q}` of a residue `r : Fin q`. -/
def repOfFin {q : ℕ} (r : Fin q) : ℕ :=
  if r.1 = 0 then q else r.1

theorem repOfFin_ge_one {q : ℕ} (hq : 1 ≤ q) (r : Fin q) : 1 ≤ repOfFin r := by
  unfold repOfFin; split <;> omega

theorem repOfFin_le {q : ℕ} (r : Fin q) : repOfFin r ≤ q := by
  unfold repOfFin; split <;> omega

theorem repOfFin_mod {q : ℕ} (r : Fin q) : repOfFin r % q = r.1 := by
  unfold repOfFin
  split
  · next h => simp [h]
  · exact Nat.mod_eq_of_lt r.2

/-- Extract the modular indicator `S : Fin q → Bool` from a period-`q` admissible coloring
of `{1, ..., q * (t - 1) + 1}` (for odd `q ≥ 3` and `3 ≤ t ≤ q`). -/
theorem periodic_to_fin_mod {q t : ℕ} [NeZero q] {R : Finset ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (ht : 3 ≤ t) (htq : t ≤ q)
    (hbound : q + (t - 1) * (q / 2) ≤ q * (t - 1) + 1)
    (hA : IsAdmissible (q * (t - 1) + 1) t R)
    (hP : HasPeriod (q * (t - 1) + 1) q R) :
    let S : Fin q → Bool := fun r => decide (repOfFin r ∈ R)
    (∀ i : ℕ, i ∈ R ↔ 1 ≤ i ∧ i ≤ q * (t - 1) + 1 ∧ S ⟨i % q, Nat.mod_lt i (by omega)⟩ = true) ∧
    S ⟨1, by omega⟩ = true ∧
    (∀ x y : Fin q, S x = true → S y = true → S (x + y) = false) ∧
    (∀ a d : Fin q, d ≠ 0 → ∃ j : Fin t, S (a + ⟨j.1, by omega⟩ * d) = true) := by
  intro S
  have hN : q ≤ q * (t - 1) + 1 := by
    have : 2 ≤ t - 1 := by omega
    have := Nat.mul_le_mul_left q this
    omega
  have h2q : 2 * q ≤ q * (t - 1) + 1 := by
    have : 2 ≤ t - 1 := by omega
    have := Nat.mul_le_mul_left q this
    omega
  have hmem : ∀ i : ℕ, i ∈ R ↔ 1 ≤ i ∧ i ≤ q * (t - 1) + 1 ∧
      S ⟨i % q, Nat.mod_lt i (by omega)⟩ = true := by
    intro i
    constructor
    · intro hi
      have hIcc := Finset.mem_Icc.mp (hA.1 hi)
      refine ⟨hIcc.1, hIcc.2, ?_⟩
      simp only [S, repOfFin, decide_eq_true_eq]
      exact (periodic_mem_iff_rep (by omega) hP i hIcc.1 hIcc.2).mp hi
    · rintro ⟨hi1, hiN, hS⟩
      simp only [S, repOfFin, decide_eq_true_eq] at hS
      exact (periodic_mem_iff_rep (by omega) hP i hi1 hiN).mpr hS
  have hS1 : S ⟨1, by omega⟩ = true := by
    simp only [S, repOfFin, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq]
    by_contra h1not
    refine hA.2.2 ⟨1, q, le_refl 1, by omega, fun j hj => ?_⟩
    have hjle : j ≤ t - 1 := by omega
    have hjmul : j * q ≤ (t - 1) * q := Nat.mul_le_mul_right q hjle
    have hle : 1 + j * q ≤ q * (t - 1) + 1 := by
      rw [Nat.mul_comm q (t - 1)]; omega
    refine ⟨hle, fun hmem1 => h1not ?_⟩
    exact (period_step hP 1 (le_refl 1) j hle).mp hmem1
  have hsum : ∀ x y : Fin q, S x = true → S y = true → S (x + y) = false := by
    intro x y hx hy
    cases hxy : S (x + y)
    · rfl
    · exfalso
      simp only [S, decide_eq_true_eq] at hx hy hxy
      have hx1 : 1 ≤ repOfFin x := repOfFin_ge_one (by omega) x
      have hy1 : 1 ≤ repOfFin y := repOfFin_ge_one (by omega) y
      have hxs : repOfFin x ≤ q := repOfFin_le x
      have hys : repOfFin y ≤ q := repOfFin_le y
      have hsum_le : repOfFin x + repOfFin y ≤ q * (t - 1) + 1 := by omega
      have hmod : (repOfFin x + repOfFin y) % q = (x + y).1 := by
        rw [Nat.add_mod, repOfFin_mod, repOfFin_mod]
        rfl
      have hsum_in : repOfFin x + repOfFin y ∈ R := by
        rw [hmem]
        refine ⟨by omega, hsum_le, ?_⟩
        have hfin : (⟨(repOfFin x + repOfFin y) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = x + y :=
          Fin.ext hmod
        rw [hfin]
        simp only [S, decide_eq_true_eq]
        exact hxy
      exact hA.2.1 ⟨repOfFin x, repOfFin y, hx1, hy1, hsum_le,
        (hmem _).mpr ⟨hx1, by omega, by
          have hfin : (⟨repOfFin x % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = x :=
            Fin.ext (repOfFin_mod x)
          rw [hfin]; simp only [S, decide_eq_true_eq]; exact hx⟩,
        (hmem _).mpr ⟨hy1, by omega, by
          have hfin : (⟨repOfFin y % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = y :=
            Fin.ext (repOfFin_mod y)
          rw [hfin]; simp only [S, decide_eq_true_eq]; exact hy⟩,
        hsum_in⟩
  have hap : ∀ a d : Fin q, d ≠ 0 → ∃ j : Fin t, S (a + ⟨j.1, by omega⟩ * d) = true := by
    intro a d hd
    have hdpos : 0 < d.1 := by
      have : d.1 ≠ 0 := fun h0 => hd (Fin.ext h0)
      omega
    by_cases hdhalf : d.1 ≤ q / 2
    · -- Forward progression starting at `repOfFin a`, step `d.1`.
      by_contra hno
      have hblue : ∀ j < t, repOfFin a + j * d.1 ≤ q * (t - 1) + 1 ∧ repOfFin a + j * d.1 ∉ R := by
        intro j hj
        have hjmul : j * d.1 ≤ (t - 1) * (q / 2) :=
          Nat.mul_le_mul (by omega) hdhalf
        have ha_le : repOfFin a ≤ q := repOfFin_le a
        have hle : repOfFin a + j * d.1 ≤ q * (t - 1) + 1 := by omega
        refine ⟨hle, fun hmemj => hno ?_⟩
        have hS := ((hmem _).mp hmemj).2.2
        refine ⟨⟨j, hj⟩, ?_⟩
        have hfin : (⟨(repOfFin a + j * d.1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) =
            a + ⟨j, by omega⟩ * d := by
          apply Fin.ext
          change (repOfFin a + j * d.1) % q = (a.1 + (j * d.1) % q) % q
          rw [Nat.add_mod, repOfFin_mod]
        rwa [← hfin]
      exact hA.2.2 ⟨repOfFin a, d.1, repOfFin_ge_one (by omega) a, hdpos, hblue⟩
    · -- Reverse progression: step `d' = q - d.1 ≤ q / 2`, start at `b = a + (t - 1) * d`.
      let d' : ℕ := q - d.1
      have hd'1 : 1 ≤ d' := by omega
      have hd'half : d' ≤ q / 2 := by omega
      let b : Fin q := a + ⟨t - 1, by omega⟩ * d
      by_contra hno
      have hblue : ∀ k < t, repOfFin b + k * d' ≤ q * (t - 1) + 1 ∧ repOfFin b + k * d' ∉ R := by
        intro k hk
        have hkmul : k * d' ≤ (t - 1) * (q / 2) :=
          Nat.mul_le_mul (by omega) hd'half
        have hb_le : repOfFin b ≤ q := repOfFin_le b
        have hle : repOfFin b + k * d' ≤ q * (t - 1) + 1 := by omega
        refine ⟨hle, fun hmemk => hno ?_⟩
        have hS := ((hmem _).mp hmemk).2.2
        let j : ℕ := t - 1 - k
        have hj : j < t := by omega
        refine ⟨⟨j, hj⟩, ?_⟩
        have hfin : (⟨(repOfFin b + k * d') % q, Nat.mod_lt _ (by omega)⟩ : Fin q) =
            a + ⟨j, by omega⟩ * d := by
          apply Fin.ext
          change (repOfFin b + k * d') % q = (a.1 + (j * d.1) % q) % q
          have h1 : (repOfFin b + k * d') % q = (b.1 + k * d') % q := by
            rw [Nat.add_mod, repOfFin_mod]
            simp [Nat.add_mod]
          rw [h1]
          have h2 : (b.1 + k * d') % q = (a.1 + (t - 1) * d.1 + k * (q - d.1)) % q := by
            change ((a.1 + ((t - 1) * d.1) % q) % q + k * (q - d.1)) % q = _
            simp [Nat.add_mod, Nat.mul_mod]
          rw [h2]
          have h3 : a.1 + (t - 1) * d.1 + k * (q - d.1) = a.1 + j * d.1 + k * q := by
            have hjk : j + k = t - 1 := by omega
            have hkd : k * d.1 + k * (q - d.1) = k * q := by
              rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
            have hjd : j * d.1 + k * d.1 = (t - 1) * d.1 := by
              rw [← Nat.add_mul, hjk]
            omega
          rw [h3, Nat.add_mul_mod_self_right]
          simp [Nat.add_mod, Nat.mul_mod]
        rwa [← hfin]
      exact hA.2.2 ⟨repOfFin b, d', repOfFin_ge_one (by omega) b, hd'1, hblue⟩
  exact ⟨hmem, hS1, hsum, hap⟩

end SchurVDW
