-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SchurVDW.Defs
public import SchurVDW.Proofs.Basic
public import SchurVDW.Proofs.Separation575Forcing
public import SchurVDW.Proofs.Separation575Cert
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Section 6 (part 4): Hamming separation bound `≥ 30` on `{1, ..., 575}`

Combines the step-22 forcing of position `575`, the 8-round deterministic forcing on
`{1, ..., 574}` (`Separation575Forcing`), and the kernel-checked charging certificates
(`Separation575Cert`) to prove unconditionally that every admissible coloring of
`{1, ..., 575}` at length `15` other than `refColoring575` differs from `refColoring575`
in at least `30` positions.
-/

@[expose] public section

namespace SchurVDW

open SepCert

private theorem step22_all_blue :
    ∀ j : Fin 14, inR41 ((267 + j.1 * 22) % 41) = false := by
  decide

/-- If `R` is admissible on `{1, ..., 575}` at length `15` and agrees with `T574` on
`{1, ..., 574}`, then position `575` is forced red and `R = refColoring575`. -/
private theorem eq_refColoring575_of_filter_eq {R : Finset ℕ} (hR : IsAdmissible 575 15 R)
    (heq : R.filter (· ≤ 574) = T574) : R = refColoring575 := by
  have h575 : 575 ∈ R := by
    by_contra hnot
    refine hR.2.2 ⟨267, 22, by omega, by omega, fun j hj => ?_⟩
    have hle : 267 + j * 22 ≤ 575 := by omega
    refine ⟨hle, fun hmem => ?_⟩
    by_cases hj14 : j = 14
    · subst hj14; exact hnot hmem
    · have hjlt : j < 14 := by omega
      have hle574 : 267 + j * 22 ≤ 574 := by omega
      have hmemA : 267 + j * 22 ∈ R.filter (· ≤ 574) :=
        Finset.mem_filter.mpr ⟨hmem, hle574⟩
      rw [heq] at hmemA
      simp only [T574, periodicColoring, Finset.mem_filter, mem_redResidues41_iff] at hmemA
      have hf := step22_all_blue ⟨j, hjlt⟩
      rw [hmemA.2] at hf
      exact Bool.noConfusion hf
  ext i
  constructor
  · intro hi
    have hIcc := Finset.mem_Icc.mp (hR.1 hi)
    by_cases hi575 : i = 575
    · subst hi575
      simp [refColoring575, periodicColoring, mem_redResidues41_iff, inR41]
    · have hmemA : i ∈ R.filter (· ≤ 574) := Finset.mem_filter.mpr ⟨hi, by omega⟩
      rw [heq] at hmemA
      simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc] at hmemA
      simp only [refColoring575, periodicColoring, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hmemA.1.1, by omega⟩, hmemA.2⟩
  · intro hi
    simp only [refColoring575, periodicColoring, Finset.mem_filter, Finset.mem_Icc] at hi
    by_cases hi575 : i = 575
    · subst hi575; exact h575
    · have hmemT : i ∈ T574 := by
        simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩
      rw [← heq] at hmemT
      exact (Finset.mem_filter.mp hmemT).1

private theorem sg_valid_sound {A : Finset ℕ} (hA : IsAdmissible 574 15 A)
    {x : ℕ} (hx1 : 1 ≤ x) (hxA : x ∈ A) (g : SG) (hg : g.valid x = true) :
    ∃ y ∈ g.members x, y ∈ T574 ∧ y ∉ A := by
  cases g with
  | double =>
    simp only [SG.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
    refine ⟨2 * x, by simp [SG.members], ?_, ?_⟩
    · simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc, mem_redResidues41_iff]
      exact ⟨⟨by omega, hg.1⟩, hg.2⟩
    · intro h2x
      exact hA.2.1 ⟨x, x, hx1, hx1, by omega, hxA, hxA, by simpa [Nat.two_mul] using h2x⟩
  | half =>
    simp only [SG.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨heq, hge1⟩, hle⟩, hR⟩ := hg
    refine ⟨x / 2, by simp [SG.members], ?_, ?_⟩
    · simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc, mem_redResidues41_iff]
      exact ⟨⟨hge1, hle⟩, hR⟩
    · intro hhalf
      have hx574 : x ≤ 574 := (Finset.mem_Icc.mp (hA.1 hxA)).2
      have hsum : x / 2 + x / 2 = x := by omega
      exact hA.2.1 ⟨x / 2, x / 2, hge1, hge1, by omega, hhalf, hhalf, hsum.symm ▸ hxA⟩
  | pair y z =>
    simp only [SG.valid, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨hy1, hy574⟩, hz1⟩, hz574⟩, _⟩, hyR⟩, hzR⟩, htri⟩ := hg
    have hyT : y ∈ T574 := by
      simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc, mem_redResidues41_iff]
      exact ⟨⟨hy1, hy574⟩, hyR⟩
    have hzT : z ∈ T574 := by
      simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc, mem_redResidues41_iff]
      exact ⟨⟨hz1, hz574⟩, hzR⟩
    by_cases hyA : y ∈ A
    · refine ⟨z, by simp [SG.members], hzT, fun hzA => ?_⟩
      have hx574 : x ≤ 574 := (Finset.mem_Icc.mp (hA.1 hxA)).2
      rcases htri with (h | h) | h
      · exact hA.2.1 ⟨x, y, hx1, hy1, by omega, hxA, hyA, h.symm ▸ hzA⟩
      · exact hA.2.1 ⟨x, z, hx1, hz1, by omega, hxA, hzA, h.symm ▸ hyA⟩
      · exact hA.2.1 ⟨y, z, hy1, hz1, by omega, hyA, hzA, h.symm ▸ hxA⟩
    · exact ⟨y, by simp [SG.members], hyT, hyA⟩

private theorem apw_valid_sound {A : Finset ℕ} (hA : IsAdmissible 574 15 A)
    {x : ℕ} (hx1 : 1 ≤ x) (hxA : x ∈ A)
    (hmin : ∀ y : ℕ, 1 ≤ y → y < x → inR41 (y % 41) = false → y ∉ A)
    (w : APW) (hw : w.valid x = true) (hy : w.y ∉ A) :
    ∃ v ∈ w.filtered x, v ∈ A ∧ v ∉ T574 ∧ v ≠ x := by
  simp only [APW.valid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨ha1, hd1⟩, hend⟩, _⟩, hxnot⟩, hall⟩ := hw
  have hex : ∃ j < 15, w.a + j * w.d ∈ A := by
    by_contra hno
    refine hA.2.2 ⟨w.a, w.d, ha1, hd1, fun j hj => ?_⟩
    have hle : w.a + j * w.d ≤ 574 := by
      have : j * w.d ≤ 14 * w.d := Nat.mul_le_mul_right w.d (by omega)
      omega
    exact ⟨hle, fun hmem => hno ⟨j, hj, hmem⟩⟩
  obtain ⟨j, hj15, hvA⟩ := hex
  set v := w.a + j * w.d
  have hv_pts : v ∈ w.pts := by
    simp only [APW.pts, List.mem_map, List.mem_range]
    exact ⟨j, hj15, rfl⟩
  have hvy : v ≠ w.y := fun h => hy (h ▸ hvA)
  have hvx : v ≠ x := by
    intro h
    rw [h] at hv_pts
    have helem : w.pts.elem x = true := List.elem_eq_true_of_mem hv_pts
    rw [helem] at hxnot
    exact Bool.noConfusion hxnot
  have hvblue : inR41 (v % 41) = false := by
    rcases hall v hv_pts with hEq | hF
    · exact absurd hEq hvy
    · exact hF
  have hvnotT : v ∉ T574 := by
    intro hmem
    simp only [T574, periodicColoring, Finset.mem_filter, mem_redResidues41_iff] at hmem
    rw [hmem.2] at hvblue
    exact Bool.noConfusion hvblue
  have hvIcc := Finset.mem_Icc.mp (hA.1 hvA)
  have hxv : x < v := by
    by_contra hle
    have hlt : v < x := by omega
    exact hmin v hvIcc.1 hlt hvblue hvA
  have hv2x : v ≠ 2 * x := by
    intro h2
    exact hA.2.1 ⟨x, x, hx1, hx1, by omega, hxA, hxA, by
      have : x + x = v := by omega
      exact this ▸ hvA⟩
  refine ⟨v, ?_, hvA, hvnotT, hvx⟩
  simp only [APW.filtered, List.mem_filter, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨hv_pts, ⟨hvy, hxv⟩, hv2x⟩

private theorem iw_valid_sound {A : Finset ℕ} (hA : IsAdmissible 574 15 A)
    {x : ℕ} (hx1 : 1 ≤ x) (hxA : x ∈ A)
    (hmin : ∀ y : ℕ, 1 ≤ y → y < x → inR41 (y % 41) = false → y ∉ A)
    (iw : IW) (hiw : iw.valid x = true) :
    ∃ v ∈ iw.filt x, v ∈ A ∧ v ∉ T574 ∧ v ≠ x := by
  cases iw with
  | single g w =>
    simp only [IW.valid, Bool.and_eq_true, beq_iff_eq] at hiw
    obtain ⟨⟨hg, hmem⟩, hw⟩ := hiw
    obtain ⟨y, hy_mem, _, hyA⟩ := sg_valid_sound hA hx1 hxA g hg
    rw [hmem, List.mem_singleton] at hy_mem
    subst hy_mem
    exact apw_valid_sound hA hx1 hxA hmin w hw hyA
  | pair g w1 w2 =>
    simp only [IW.valid, Bool.and_eq_true, beq_iff_eq] at hiw
    obtain ⟨⟨⟨hg, hmem⟩, hw1⟩, hw2⟩ := hiw
    obtain ⟨y, hy_mem, _, hyA⟩ := sg_valid_sound hA hx1 hxA g hg
    rw [hmem] at hy_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_mem
    rcases hy_mem with rfl | rfl
    · obtain ⟨v, hv, hrest⟩ := apw_valid_sound hA hx1 hxA hmin w1 hw1 hyA
      exact ⟨v, List.mem_append_left _ hv, hrest⟩
    · obtain ⟨v, hv, hrest⟩ := apw_valid_sound hA hx1 hxA hmin w2 hw2 hyA
      exact ⟨v, List.mem_append_right _ hv, hrest⟩

private theorem not_mem_of_elem_false {a : ℕ} {l : List ℕ} (h : l.elem a = false) : a ∉ l := by
  intro hm
  have ht := List.elem_eq_true_of_mem hm
  rw [ht] at h
  exact Bool.noConfusion h

private theorem card_ge_of_pairwiseDisjoint :
    ∀ (L : List (List ℕ)) (S : Finset ℕ),
      pairwiseDisjoint L = true →
      (∀ l ∈ L, ∃ y ∈ l, y ∈ S) →
      L.length ≤ S.card
  | [], _, _, _ => Nat.zero_le _
  | l :: ls, S, hdisj, hwit => by
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdisj
    obtain ⟨hhead, htail⟩ := hdisj
    obtain ⟨y, hyl, hyS⟩ := hwit l List.mem_cons_self
    have hrec : ls.length ≤ (S.erase y).card := by
      apply card_ge_of_pairwiseDisjoint ls (S.erase y) htail
      intro m hm
      obtain ⟨z, hzm, hzS⟩ := hwit m (List.mem_cons_of_mem l hm)
      refine ⟨z, hzm, Finset.mem_erase.mpr ⟨?_, hzS⟩⟩
      intro hzy
      have hnot := not_mem_of_elem_false (hhead m hm y hyl)
      exact hnot (hzy ▸ hzm)
    have hcard : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hyS
    simp only [List.length_cons]
    omega

private theorem nodupBool_append {l₁ l₂ : List ℕ} (h : nodupBool (l₁ ++ l₂) = true) :
    (∀ a ∈ l₁, l₂.elem a = false) ∧ nodupBool l₂ = true := by
  induction l₁ with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.cons_append, nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hnot, htail⟩ := h
    obtain ⟨hxs, hl2⟩ := ih htail
    refine ⟨fun a ha => ?_, hl2⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · by_contra hne
      have ht : l₂.elem a = true := by cases h2 : l₂.elem a <;> simp_all
      have hx2 : a ∈ l₂ := List.mem_of_elem_eq_true ht
      exact not_mem_of_elem_false hnot (List.mem_append_right xs hx2)
    · exact hxs a ha'

private theorem pairwiseDisjoint_of_nodupBool_flatMap :
    ∀ (L : List (List ℕ)), nodupBool L.flatten = true → pairwiseDisjoint L = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨hdisj, htail⟩ := nodupBool_append h
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨fun m hm a ha => ?_, pairwiseDisjoint_of_nodupBool_flatMap ls htail⟩
    have hnot_flat := not_mem_of_elem_false (hdisj a ha)
    cases hme : m.elem a
    · rfl
    · exfalso
      exact hnot_flat (List.mem_flatten.mpr ⟨m, hm, List.mem_of_elem_eq_true hme⟩)

private theorem hammingDist_ge_sdiff_add {R : Finset ℕ} (hR : IsAdmissible 575 15 R) :
    (T574 \ R.filter (· ≤ 574)).card + (R.filter (· ≤ 574) \ T574).card ≤
      hammingDist 575 R refColoring575 := by
  set A := R.filter (· ≤ 574)
  set D := (Finset.Icc 1 575).filter (fun i => decide (i ∈ R) ≠ decide (i ∈ refColoring575))
  have hdisj : Disjoint (T574 \ A) (A \ T574) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  have hsub : (T574 \ A) ∪ (A \ T574) ⊆ D := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_sdiff] at hi
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    rcases hi with ⟨hiT, hiNotA⟩ | ⟨hiA, hiNotT⟩
    · have hIcc := Finset.mem_Icc.mp (Finset.filter_subset _ _ hiT)
      have hiRef : i ∈ refColoring575 := by
        simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc] at hiT
        simp only [refColoring575, periodicColoring, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hiT.1.1, by omega⟩, hiT.2⟩
      have hiNotR : i ∉ R := fun hiR => hiNotA (Finset.mem_filter.mpr ⟨hiR, hIcc.2⟩)
      exact ⟨⟨hIcc.1, by omega⟩, by simp [hiNotR, hiRef]⟩
    · have hiR : i ∈ R := (Finset.mem_filter.mp hiA).1
      have hi574 : i ≤ 574 := (Finset.mem_filter.mp hiA).2
      have hIcc := Finset.mem_Icc.mp (hR.1 hiR)
      have hiNotRef : i ∉ refColoring575 := by
        intro hiRef
        apply hiNotT
        simp only [refColoring575, periodicColoring, Finset.mem_filter, Finset.mem_Icc] at hiRef
        simp only [T574, periodicColoring, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hiRef.1.1, hi574⟩, hiRef.2⟩
      exact ⟨⟨hIcc.1, by omega⟩, by simp [hiR, hiNotRef]⟩
  calc
    (T574 \ A).card + (A \ T574).card = ((T574 \ A) ∪ (A \ T574)).card :=
      (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ D.card := Finset.card_le_card hsub
    _ = hammingDist 575 R refColoring575 := rfl

/-- Complete unconditional proof of the 30-position Hamming separation bound of Theorem 6.1. -/
theorem separation_575 (R : Finset ℕ) (hR : IsAdmissible 575 15 R) (hne : R ≠ refColoring575) :
    30 ≤ hammingDist 575 R refColoring575 := by
  set A := R.filter (· ≤ 574)
  have hA : IsAdmissible 574 15 A := hR.mono (by omega)
  have hAne : A ≠ T574 := fun heq => hne (eq_refColoring575_of_filter_eq hR heq)
  set C := (Finset.Icc 1 151).filter (fun i => inR41 (i % 41) = false ∧ i ∈ A)
  have hCne : C.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hAne
    apply forcing_574_eq_T574 hA
    intro i hi1 hi151 hblue hiA
    have hmem : i ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hi1, hi151⟩, hblue, hiA⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  set x := C.min' hCne
  have hxC : x ∈ C := Finset.min'_mem C hCne
  simp only [C, Finset.mem_filter, Finset.mem_Icc] at hxC
  obtain ⟨⟨hx1, hx151⟩, hxBlue, hxA⟩ := hxC
  have hmin : ∀ y : ℕ, 1 ≤ y → y < x → inR41 (y % 41) = false → y ∉ A := by
    intro y hy1 hylt hyBlue hyA
    have hyC : y ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hy1, by omega⟩, hyBlue, hyA⟩
    have hle : x ≤ y := Finset.min'_le C y hyC
    omega
  have hxNotT : x ∉ T574 := by
    intro hmem
    simp only [T574, periodicColoring, Finset.mem_filter, mem_redResidues41_iff] at hmem
    rw [hmem.2] at hxBlue
    exact Bool.noConfusion hxBlue
  -- Look up `x` in `allCerts`
  have hcov := allCerts_covers ⟨x - 1, by omega⟩ (by simpa [show x - 1 + 1 = x by omega] using hxBlue)
  have hx_in_keys : x ∈ allCerts.map Prod.fst := by
    have := List.mem_of_elem_eq_true hcov
    simpa [show x - 1 + 1 = x by omega] using this
  obtain ⟨⟨x', cert⟩, hmem_cert, hx'eq⟩ := List.mem_map.mp hx_in_keys
  simp only at hx'eq
  have hchk : checkCase (x, cert) = true := by
    rw [← hx'eq]
    exact (List.all_eq_true.mp allCerts_ok) (x', cert) hmem_cert
  cases cert with
  | empty iw =>
    simp only [checkCase, Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨hiw, hemp⟩ := hchk
    obtain ⟨v, hv, _⟩ := iw_valid_sound hA hx1 hxA hmin iw hiw
    rw [hemp] at hv
    exact False.elim (List.not_mem_nil hv)
  | charge gs iws =>
    simp only [checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨h30, hgs_val⟩, hgs_nodup⟩, hiws_val⟩, hiws_disj⟩ := hchk
    have hdel : gs.length ≤ (T574 \ A).card := by
      have hflat : ∀ l : List SG, (l.map (SG.members x)).flatten = l.flatMap (SG.members x) := by
        intro l
        induction l with
        | nil => rfl
        | cons g gs' ih => simp [List.flatMap_cons, ih]
      have hdisj : pairwiseDisjoint (gs.map (SG.members x)) = true :=
        pairwiseDisjoint_of_nodupBool_flatMap _ (hflat gs ▸ hgs_nodup)
      have hle := card_ge_of_pairwiseDisjoint (gs.map (SG.members x)) (T574 \ A) hdisj
        (fun l hl => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
          obtain ⟨y, hym, hyT, hyA⟩ := sg_valid_sound hA hx1 hxA g (hgs_val g hg)
          exact ⟨y, hym, Finset.mem_sdiff.mpr ⟨hyT, hyA⟩⟩)
      simpa using hle
    have hins : iws.length ≤ ((A \ T574).erase x).card := by
      have hle := card_ge_of_pairwiseDisjoint (iws.map (IW.filt x)) ((A \ T574).erase x) hiws_disj
        (fun l hl => by
          obtain ⟨iw, hiw, rfl⟩ := List.mem_map.mp hl
          obtain ⟨v, hv, hvA, hvNotT, hvx⟩ := iw_valid_sound hA hx1 hxA hmin iw (hiws_val iw hiw)
          exact ⟨v, hv, Finset.mem_erase.mpr ⟨hvx, Finset.mem_sdiff.mpr ⟨hvA, hvNotT⟩⟩⟩)
      simpa using hle
    have hx_sdiff : x ∈ A \ T574 := Finset.mem_sdiff.mpr ⟨hxA, hxNotT⟩
    have hadd1 : ((A \ T574).erase x).card + 1 = (A \ T574).card :=
      Finset.card_erase_add_one hx_sdiff
    have hham : (T574 \ A).card + (A \ T574).card ≤ hammingDist 575 R refColoring575 :=
      hammingDist_ge_sdiff_add hR
    omega

end SchurVDW
