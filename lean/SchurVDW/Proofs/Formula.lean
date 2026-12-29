-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SchurVDW.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# CNF encoding equivalence and exact clause counts (Section 3.1)

Proves unconditionally (zero SAT premises, kernel-checked):
- Exact bijection between satisfying Boolean assignments of `formula N t` on `{1, ..., N}`
  and admissible colorings of `{1, ..., N}` at length `t`, plus equisatisfiability
  `IsSatisfiable (formula N t) ↔ HasAdmissible N t`.
- Exact general clause-count formulas `(sumClauses N).length = N * N / 4` and
  `(apClauses N t).length = D * N - (t - 1) * D * (D + 1) / 2` where `D = (N - 1) / (t - 1)`,
  together with the concrete counts at `(350, 13)`, `(379, 14)`, and `(576, 15)`.
-/

@[expose] public section

namespace SchurVDW

private theorem mem_range_map_succ {N x : ℕ} :
    x ∈ (List.range N).map (· + 1) ↔ 1 ≤ x ∧ x ≤ N := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨hx1, hxN⟩; exact ⟨x - 1, by omega, by omega⟩

private theorem mem_sumClauses_iff {N : ℕ} {c : Clause} :
    c ∈ sumClauses N ↔ ∃ x y : ℕ, 1 ≤ x ∧ x ≤ y ∧ x + y ≤ N ∧ c = sumClause x y := by
  simp only [sumClauses, List.mem_flatMap, List.mem_filterMap, mem_range_map_succ]
  constructor
  · rintro ⟨x, ⟨hx1, _⟩, y, ⟨_, _⟩, h⟩
    split at h
    · next hcond =>
      injection h with hc
      exact ⟨x, y, hx1, hcond.1, hcond.2, hc.symm⟩
    · cases h
  · rintro ⟨x, y, hx1, hxy, hsum, rfl⟩
    refine ⟨x, ⟨hx1, by omega⟩, y, ⟨by omega, by omega⟩, ?_⟩
    simp [hxy, hsum]

private theorem mem_apClauses_iff {N t' : ℕ} {c : Clause} :
    c ∈ apClauses N (t' + 2) ↔
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (t' + 1) * d ≤ N ∧ c = apClause a d (t' + 2) := by
  simp only [apClauses, List.mem_flatMap, List.mem_filterMap, mem_range_map_succ]
  constructor
  · rintro ⟨d, ⟨hd1, _⟩, a, ⟨ha1, _⟩, h⟩
    split at h
    · next hcond =>
      injection h with hc
      exact ⟨a, d, ha1, hd1, hcond, hc.symm⟩
    · cases h
  · rintro ⟨a, d, ha1, hd1, hle, rfl⟩
    have hdN : d ≤ N := by
      have : 1 * d ≤ (t' + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    refine ⟨d, ⟨hd1, hdN⟩, a, ⟨ha1, by omega⟩, ?_⟩
    simp [hle]

private theorem satisfiesCNF_sumClauses_iff (N : ℕ) (v : ℕ → Bool) :
    SatisfiesCNF v (sumClauses N) ↔
      ¬ HasRedSum N ((Finset.Icc 1 N).filter (fun i => v i = true)) := by
  set R := (Finset.Icc 1 N).filter (fun i => v i = true)
  constructor
  · intro hsat ⟨x, y, hx1, hy1, hxyN, hxR, hyR, hxyR⟩
    simp only [R, Finset.mem_filter] at hxR hyR hxyR
    have hcontra : ∀ a b : ℕ, 1 ≤ a → a ≤ b → a + b ≤ N →
        v a = true → v b = true → v (a + b) = true → False := by
      intro a b ha1 hab habN hva hvb hvab
      have hmem : sumClause a b ∈ sumClauses N :=
        mem_sumClauses_iff.mpr ⟨a, b, ha1, hab, habN, rfl⟩
      obtain ⟨l, hl, hlit⟩ := hsat _ hmem
      unfold sumClause at hl
      split at hl
      · next heq =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · simp [SatisfiesLit, hva] at hlit
        · simp [SatisfiesLit, hvab] at hlit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simp [SatisfiesLit, hva] at hlit
        · simp [SatisfiesLit, hvb] at hlit
        · simp [SatisfiesLit, hvab] at hlit
    by_cases hxy : x ≤ y
    · exact hcontra x y hx1 hxy hxyN hxR.2 hyR.2 hxyR.2
    · exact hcontra y x hy1 (by omega) (by omega) hyR.2 hxR.2 (by rw [Nat.add_comm]; exact hxyR.2)
  · intro hno c hc
    obtain ⟨x, y, hx1, hxy, hxyN, rfl⟩ := mem_sumClauses_iff.mp hc
    cases hvx : v x
    · refine ⟨⟨x, false⟩, ?_, hvx⟩
      unfold sumClause; split <;> simp
    · cases hvy : v y
      · refine ⟨⟨y, false⟩, ?_, hvy⟩
        unfold sumClause
        split
        · next heq => subst heq; simp
        · simp
      · cases hvxy : v (x + y)
        · refine ⟨⟨x + y, false⟩, ?_, hvxy⟩
          unfold sumClause; split <;> simp
        · exfalso
          refine hno ⟨x, y, hx1, by omega, hxyN, ?_, ?_, ?_⟩
          · simp [R, Finset.mem_Icc, hx1, hvx]; omega
          · simp [R, Finset.mem_Icc, hvy]; omega
          · simp [R, Finset.mem_Icc, hxyN, hvxy]; omega

private theorem satisfiesCNF_apClauses_iff (N t' : ℕ) (v : ℕ → Bool) :
    SatisfiesCNF v (apClauses N (t' + 2)) ↔
      ¬ HasBlueAP N (t' + 2) ((Finset.Icc 1 N).filter (fun i => v i = true)) := by
  set R := (Finset.Icc 1 N).filter (fun i => v i = true)
  constructor
  · intro hsat ⟨a, d, ha1, hd1, hblue⟩
    have hlast : a + (t' + 1) * d ≤ N := (hblue (t' + 1) (by omega)).1
    have hmem : apClause a d (t' + 2) ∈ apClauses N (t' + 2) :=
      mem_apClauses_iff.mpr ⟨a, d, ha1, hd1, hlast, rfl⟩
    obtain ⟨l, hl, hlit⟩ := hsat _ hmem
    simp only [apClause, List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    obtain ⟨hjle, hjnot⟩ := hblue j hj
    refine hjnot ?_
    simp only [R, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hjle⟩, hlit⟩
  · intro hno c hc
    obtain ⟨a, d, ha1, hd1, hlast, rfl⟩ := mem_apClauses_iff.mp hc
    by_contra hunsat
    refine hno ⟨a, d, ha1, hd1, fun j hj => ?_⟩
    have hjle : a + j * d ≤ N := by
      have : j * d ≤ (t' + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    refine ⟨hjle, fun hmem => hunsat ?_⟩
    simp only [R, Finset.mem_filter] at hmem
    refine ⟨⟨a + j * d, true⟩, ?_, hmem.2⟩
    simp only [apClause, List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩

private theorem satisfiesCNF_formula_iff (N t : ℕ) (ht : 2 ≤ t) (v : ℕ → Bool) :
    SatisfiesCNF v (formula N t) ↔
      IsAdmissible N t ((Finset.Icc 1 N).filter (fun i => v i = true)) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  have happ : SatisfiesCNF v (formula N (t' + 2)) ↔
      SatisfiesCNF v (sumClauses N) ∧ SatisfiesCNF v (apClauses N (t' + 2)) := by
    simp only [SatisfiesCNF, formula, List.mem_append]
    constructor
    · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
    · rintro ⟨h1, h2⟩ c (hc | hc)
      · exact h1 c hc
      · exact h2 c hc
  rw [happ, satisfiesCNF_sumClauses_iff, satisfiesCNF_apClauses_iff]
  simp only [IsAdmissible, Finset.filter_subset, true_and]

/-- Exact bijection between satisfying assignments of `formula N t` on `{1, ..., N}` and
admissible colorings of `{1, ..., N}` at length `t`, together with equisatisfiability. -/
theorem formula_equiv_admissible_proof (N t : ℕ) (_hN : 1 ≤ N) (ht : 2 ≤ t) :
    Nonempty ({ v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool // SatisfiesOn N v (formula N t) } ≃
      { R : Finset ℕ // IsAdmissible N t R }) ∧
    (IsSatisfiable (formula N t) ↔ HasAdmissible N t) := by
  let extV (v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool) : ℕ → Bool :=
    fun i => if h : 1 ≤ i ∧ i ≤ N then v ⟨i, h⟩ else false
  let toRed (v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool) : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun i => extV v i = true)
  let ofRed (R : Finset ℕ) : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool :=
    fun i => decide (i.1 ∈ R)
  have htoRed_adm : ∀ v, SatisfiesOn N v (formula N t) → IsAdmissible N t (toRed v) :=
    fun v hv => (satisfiesCNF_formula_iff N t ht (extV v)).mp hv
  have htoRed_ofRed : ∀ R : Finset ℕ, R ⊆ Finset.Icc 1 N → toRed (ofRed R) = R := by
    intro R hR
    ext i
    simp only [toRed, extV, ofRed, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hdec⟩
      simp only [hi, and_self, ↓reduceDIte] at hdec
      exact of_decide_eq_true hdec
    · intro hi
      have hIcc := Finset.mem_Icc.mp (hR hi)
      exact ⟨hIcc, by simp [hIcc, hi]⟩
  have hofRed_sat : ∀ R : Finset ℕ, IsAdmissible N t R → SatisfiesOn N (ofRed R) (formula N t) := by
    intro R hA
    change SatisfiesCNF (extV (ofRed R)) (formula N t)
    rw [satisfiesCNF_formula_iff N t ht]
    have heq : (Finset.Icc 1 N).filter (fun i => extV (ofRed R) i = true) = R :=
      htoRed_ofRed R hA.1
    rw [heq]
    exact hA
  have hleft : ∀ v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool, ofRed (toRed v) = v := by
    intro v
    funext ⟨i, hi⟩
    simp only [ofRed, toRed, extV, Finset.mem_filter, Finset.mem_Icc, hi, and_self, true_and,
      ↓reduceDIte]
    cases hv : v ⟨i, hi⟩ <;> rfl
  refine ⟨⟨{
    toFun := fun ⟨v, hv⟩ => ⟨toRed v, htoRed_adm v hv⟩
    invFun := fun ⟨R, hR⟩ => ⟨ofRed R, hofRed_sat R hR⟩
    left_inv := fun ⟨v, _⟩ => Subtype.ext (hleft v)
    right_inv := fun ⟨R, hR⟩ => Subtype.ext (htoRed_ofRed R hR.1)
  }⟩, ?_⟩
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(Finset.Icc 1 N).filter (fun i => v i = true),
      (satisfiesCNF_formula_iff N t ht v).mp hv⟩
  · rintro ⟨R, hR⟩
    exact ⟨extV (ofRed R), hofRed_sat R hR⟩

-- Clause counting helpers

private theorem length_filterMap_range_succ {α : Type*} (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → α) :
    (((List.range n).map (· + 1)).filterMap (fun y => if P y then some (f y) else none)).length =
      (((List.range n).map (· + 1)).map (fun y => if P y then 1 else 0)).sum := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.filterMap_append, List.length_append, ih,
      List.map_append, List.sum_append]
    simp only [List.map_singleton, List.filterMap_cons, List.filterMap_nil, List.sum_singleton]
    by_cases hP : P (k + 1) <;> simp [hP]

private theorem sum_indicator_interval (n a b : ℕ) (ha : 1 ≤ a) :
    (((List.range n).map (· + 1)).map (fun y => if a ≤ y ∧ y ≤ b then 1 else 0)).sum =
      if a ≤ min n b then min n b + 1 - a else 0 := by
  induction n with
  | zero => simp; omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    split <;> split <;> split <;> omega

private theorem sum_indicator_double (n M : ℕ) :
    (((List.range n).map (· + 1)).map (fun x => if 2 * x ≤ M then 1 else 0)).sum =
      min n (M / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    split <;> omega

private theorem sum_sumClauses_total :
    ∀ N : ℕ,
      (((List.range N).map (· + 1)).map (fun x =>
        if 2 * x ≤ N then N + 1 - 2 * x else 0)).sum = N * N / 4
  | 0 => rfl
  | N + 1 => by
    have hsplit :
        ∀ m : ℕ,
          (((List.range m).map (· + 1)).map (fun x =>
            if 2 * x ≤ N + 1 then N + 2 - 2 * x else 0)).sum =
          (((List.range m).map (· + 1)).map (fun x =>
            if 2 * x ≤ N then N + 1 - 2 * x else 0)).sum +
          (((List.range m).map (· + 1)).map (fun x =>
            if 2 * x ≤ N + 1 then 1 else 0)).sum := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
          List.map_append, List.sum_append, List.map_append, List.sum_append, ih]
        simp only [List.map_singleton, List.sum_singleton]
        split <;> split <;> omega
    have hlast : (if 2 * (N + 1) ≤ N then N + 1 - 2 * (N + 1) else 0) = 0 := by
      split <;> omega
    rw [hsplit (N + 1), sum_indicator_double (N + 1) (N + 1)]
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, hlast, Nat.add_zero]
    rw [sum_sumClauses_total N]
    have hmin : min (N + 1) ((N + 1) / 2) = (N + 1) / 2 := Nat.min_eq_right (by omega)
    rw [hmin]
    have hq : N * N / 4 + (N + 1) / 2 = (N + 1) * (N + 1) / 4 := by
      have hmod := Nat.div_add_mod N 2
      set q := N / 2
      set r := N % 2
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with hr0 | hr1
      · have hN : N = 2 * q := by omega
        rw [hN]
        have h1 : 2 * q * (2 * q) = 4 * (q * q) := by ring
        have h2 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
        omega
      · have hN : N = 2 * q + 1 := by omega
        rw [hN]
        have h1 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
        have h2 : (2 * q + 1 + 1) * (2 * q + 1 + 1) = 4 * ((q + 1) * (q + 1)) := by ring
        have h3 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
        omega
    exact hq

private theorem sumClauses_length (N : ℕ) : (sumClauses N).length = N * N / 4 := by
  unfold sumClauses
  rw [List.length_flatMap]
  have hmap : (((List.range N).map (· + 1)).map fun x =>
      (((List.range N).map (· + 1)).filterMap fun y =>
        if x ≤ y ∧ x + y ≤ N then some (sumClause x y) else none).length) =
      ((List.range N).map (· + 1)).map (fun x => if 2 * x ≤ N then N + 1 - 2 * x else 0) := by
    apply List.map_congr_left
    intro x hx
    have hx1 : 1 ≤ x := (mem_range_map_succ.mp hx).1
    have hpred : ∀ y, (x ≤ y ∧ x + y ≤ N) ↔ (x ≤ y ∧ y ≤ N - x) := by
      intro y; omega
    have hfilt : (((List.range N).map (· + 1)).filterMap fun y =>
        if x ≤ y ∧ x + y ≤ N then some (sumClause x y) else none) =
      (((List.range N).map (· + 1)).filterMap fun y =>
        if x ≤ y ∧ y ≤ N - x then some (sumClause x y) else none) := by
      congr 1; funext y; simp [hpred y]
    rw [hfilt, length_filterMap_range_succ, sum_indicator_interval N x (N - x) hx1]
    have hmin : min N (N - x) = N - x := Nat.min_eq_right (by omega)
    rw [hmin]
    split <;> split <;> omega
  rw [hmap]
  exact sum_sumClauses_total N

private theorem apClauses_sum_zero_tail (N s : ℕ) (hs : 1 ≤ s) :
    ∀ n : ℕ, (N - 1) / s ≤ n →
      (((List.range n).map (· + 1)).map (fun d => if s * d < N then N - s * d else 0)).sum =
      (((List.range ((N - 1) / s)).map (· + 1)).map (fun d => N - s * d)).sum := by
  intro n hn
  induction n with
  | zero =>
    have h0 : (N - 1) / s = 0 := Nat.eq_zero_of_le_zero hn
    rw [h0]
    rfl
  | succ k ih =>
    by_cases hlt : (N - 1) / s ≤ k
    · rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih hlt]
      simp only [List.map_singleton, List.sum_singleton]
      have hge : N ≤ s * (k + 1) := by
        have h1 : (N - 1) / s + 1 ≤ k + 1 := by omega
        have h2 : s * ((N - 1) / s + 1) ≤ s * (k + 1) := Nat.mul_le_mul_left s h1
        have h3 : N - 1 < s * ((N - 1) / s + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have := Nat.div_add_mod (N - 1) s
          have := Nat.mod_lt (N - 1) (by omega : 0 < s)
          omega
        omega
      have h0 : (if s * (k + 1) < N then N - s * (k + 1) else 0) = 0 := by
        split <;> omega
      rw [h0, Nat.add_zero]
    · have heq : k + 1 = (N - 1) / s := by omega
      rw [heq]
      congr 1
      apply List.map_congr_left
      intro d hd
      have hd_le : d ≤ (N - 1) / s := (mem_range_map_succ.mp hd).2
      have hsd : s * d ≤ N - 1 := by
        have := Nat.mul_le_mul_left s hd_le
        have := Nat.mul_div_le (N - 1) s
        omega
      have hN1 : 1 ≤ N := by
        by_contra h0
        have : N = 0 := by omega
        subst this
        have : (0 - 1) / s = 0 := by simp
        have := (mem_range_map_succ.mp hd).1
        omega
      have hltN : s * d < N := by omega
      simp [hltN]

private theorem ap_arith_sum (N s : ℕ) :
    ∀ k : ℕ, s * k ≤ N →
      2 * (((List.range k).map (· + 1)).map (fun d => N - s * d)).sum =
        2 * k * N - s * k * (k + 1) ∧
      2 ∣ s * k * (k + 1) ∧
      s * k * (k + 1) ≤ 2 * k * N
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_prev : s * k ≤ N := by
      have : s * k ≤ s * (k + 1) := Nat.mul_le_mul_left s (by omega)
      omega
    obtain ⟨hsum, hdvd, hle⟩ := ap_arith_sum N s k hk_prev
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    have h1 : s * (k + 1) * (k + 2) = s * k * (k + 1) + 2 * (s * (k + 1)) := by ring
    have h2 : 2 * (k + 1) * N = 2 * k * N + 2 * N := by ring
    have hstep_le : s * (k + 1) * (k + 2) ≤ 2 * (k + 1) * N := by omega
    have hstep_dvd : 2 ∣ s * (k + 1) * (k + 2) := by
      rw [h1]
      exact Nat.dvd_add hdvd ⟨s * (k + 1), rfl⟩
    refine ⟨?_, hstep_dvd, hstep_le⟩
    rw [Nat.mul_add, hsum, h1, h2]
    omega

private theorem apClauses_length (N t : ℕ) (hN : 1 ≤ N) (ht : 2 ≤ t) :
    (apClauses N t).length =
      ((N - 1) / (t - 1)) * N - (t - 1) * ((N - 1) / (t - 1)) * (((N - 1) / (t - 1)) + 1) / 2 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  set s := t' + 1
  have hs1 : 1 ≤ s := by omega
  have ht1 : t' + 2 - 1 = s := by omega
  rw [ht1]
  unfold apClauses
  rw [List.length_flatMap]
  have hmap : (((List.range N).map (· + 1)).map fun d =>
      (((List.range N).map (· + 1)).filterMap fun a =>
        if a + s * d ≤ N then some (apClause a d (t' + 2)) else none).length) =
      ((List.range N).map (· + 1)).map (fun d => if s * d < N then N - s * d else 0) := by
    apply List.map_congr_left
    intro d _
    rw [length_filterMap_range_succ]
    have hmap_a : (((List.range N).map (· + 1)).map fun a => if a + s * d ≤ N then 1 else 0) =
        (((List.range N).map (· + 1)).map fun a => if 1 ≤ a ∧ a ≤ N - s * d then 1 else 0) := by
      apply List.map_congr_left
      intro a ha
      have ha1 : 1 ≤ a := (mem_range_map_succ.mp ha).1
      by_cases h1 : a + s * d ≤ N
      · have h2 : 1 ≤ a ∧ a ≤ N - s * d := ⟨ha1, by omega⟩
        simp [h1, h2]
      · have h2 : ¬ (1 ≤ a ∧ a ≤ N - s * d) := by omega
        simp [h1, h2]
    rw [hmap_a, sum_indicator_interval N 1 (N - s * d) (le_refl 1)]
    have hmin : min N (N - s * d) = N - s * d := Nat.min_eq_right (by omega)
    rw [hmin]
    split <;> split <;> omega
  rw [hmap]
  have hDleN : (N - 1) / s ≤ N := le_trans (Nat.div_le_self (N - 1) s) (by omega)
  rw [apClauses_sum_zero_tail N s hs1 N hDleN]
  have hsD : s * ((N - 1) / s) ≤ N := le_trans (Nat.mul_div_le (N - 1) s) (by omega)
  obtain ⟨hsum, hdvd, hle⟩ := ap_arith_sum N s ((N - 1) / s) hsD
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : s * ((N - 1) / s) * ((N - 1) / s + 1) / 2 = q := by omega
  rw [hq2]
  have h2eq : 2 * ((N - 1) / s) * N = 2 * (((N - 1) / s) * N) := Nat.mul_assoc _ _ _
  omega

/-- Exact general clause counts for `sumClauses N`, `apClauses N t`, and the three
instances `(350, 13)`, `(379, 14)`, and `(576, 15)`. -/
theorem formula_clause_counts_general_proof (N t : ℕ) (hN : 1 ≤ N) (ht : 2 ≤ t) :
    (sumClauses N).length = N * N / 4 ∧
    (apClauses N t).length =
      ((N - 1) / (t - 1)) * N - (t - 1) * ((N - 1) / (t - 1)) * (((N - 1) / (t - 1)) + 1) / 2 ∧
    ((sumClauses 350).length = 30625 ∧ (apClauses 350 13).length = 4930 ∧
      (formula 350 13).length = 35555) ∧
    ((sumClauses 379).length = 35910 ∧ (apClauses 379 14).length = 5336 ∧
      (formula 379 14).length = 41246) ∧
    ((sumClauses 576).length = 82944 ∧ (apClauses 576 15).length = 11562 ∧
      (formula 576 15).length = 94506) := by
  have hs350 : (sumClauses 350).length = 30625 := by rw [sumClauses_length]
  have ha350 : (apClauses 350 13).length = 4930 := by rw [apClauses_length 350 13 (by omega) (by omega)]
  have hs379 : (sumClauses 379).length = 35910 := by rw [sumClauses_length]
  have ha379 : (apClauses 379 14).length = 5336 := by rw [apClauses_length 379 14 (by omega) (by omega)]
  have hs576 : (sumClauses 576).length = 82944 := by rw [sumClauses_length]
  have ha576 : (apClauses 576 15).length = 11562 := by rw [apClauses_length 576 15 (by omega) (by omega)]
  refine ⟨sumClauses_length N, apClauses_length N t hN ht,
    ⟨hs350, ha350, by simp [formula, hs350, ha350]⟩,
    ⟨hs379, ha379, by simp [formula, hs379, ha379]⟩,
    ⟨hs576, ha576, by simp [formula, hs576, ha576]⟩⟩

end SchurVDW
