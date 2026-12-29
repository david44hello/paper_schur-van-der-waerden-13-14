-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Exhaustive classification tree modulo 29 (length 14)
-/

@[expose] public section

namespace SchurVDW.Period29Tree

def mkSet (l : List (Fin 29)) : Fin 29 → Bool := fun x => x ∈ l

def sol_0 : Fin 29 → Bool := mkSet [1, 3, 7, 12, 17, 22, 26, 28]
def sol_1 : Fin 29 → Bool := mkSet [1, 3, 7, 12, 17, 22, 28]
def sol_2 : Fin 29 → Bool := mkSet [1, 3, 7, 12, 17, 26, 28]
def sol_3 : Fin 29 → Bool := mkSet [1, 7, 12, 17, 22, 26, 28]
def sol_4 : Fin 29 → Bool := mkSet [1, 4, 10, 12, 17, 19, 25, 28]
def sol_5 : Fin 29 → Bool := mkSet [1, 4, 10, 12, 17, 19, 25]
def sol_6 : Fin 29 → Bool := mkSet [1, 4, 10, 17, 19, 25, 28]
def sol_7 : Fin 29 → Bool := mkSet [1, 3, 12, 17, 22, 26, 28]
def sol_8 : Fin 29 → Bool := mkSet [1, 4, 10, 12, 19, 25, 28]

def isSol (S : Fin 29 → Bool) : Prop := S = sol_0 ∨ S = sol_1 ∨ S = sol_2 ∨ S = sol_3 ∨ S = sol_4 ∨ S = sol_5 ∨ S = sol_6 ∨ S = sol_7 ∨ S = sol_8

private theorem sol_inj_0 {S : Fin 29 → Bool} (h : S = sol_0) : isSol S := Or.inl h
private theorem sol_inj_1 {S : Fin 29 → Bool} (h : S = sol_1) : isSol S := Or.inr (Or.inl h)
private theorem sol_inj_2 {S : Fin 29 → Bool} (h : S = sol_2) : isSol S := Or.inr (Or.inr (Or.inl h))
private theorem sol_inj_3 {S : Fin 29 → Bool} (h : S = sol_3) : isSol S := Or.inr (Or.inr (Or.inr (Or.inl h)))
private theorem sol_inj_4 {S : Fin 29 → Bool} (h : S = sol_4) : isSol S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
private theorem sol_inj_5 {S : Fin 29 → Bool} (h : S = sol_5) : isSol S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
private theorem sol_inj_6 {S : Fin 29 → Bool} (h : S = sol_6) : isSol S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
private theorem sol_inj_7 {S : Fin 29 → Bool} (h : S = sol_7) : isSol S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
private theorem sol_inj_8 {S : Fin 29 → Bool} (h : S = sol_8) : isSol S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))

private theorem bSum {S : Fin 29 → Bool}
    (hsum : ∀ x y : Fin 29, S x = true → S y = true → S (x + y) = false)
    (x y z : Fin 29) (hx : S x = true) (hy : S y = true) (hxy : x + y = z := by rfl) :
    S z = false :=
  hxy ▸ hsum x y hx hy

private theorem cSum {S : Fin 29 → Bool}
    (hsum : ∀ x y : Fin 29, S x = true → S y = true → S (x + y) = false)
    (x y z : Fin 29) (hx : S x = true) (hy : S y = true) (hz : S z = true)
    (hxy : x + y = z := by rfl) : False := by
  have h1 := hsum x y hx hy
  rw [hxy, hz] at h1
  exact Bool.noConfusion h1

private theorem bDiff {S : Fin 29 → Bool}
    (hsum : ∀ x y : Fin 29, S x = true → S y = true → S (x + y) = false)
    (x y z : Fin 29) (hx : S x = true) (hz : S z = true) (hxy : x + y = z := by rfl) :
    S y = false := by
  cases hy : S y
  · rfl
  · exfalso
    have h1 := hsum x y hx hy
    rw [hxy, hz] at h1
    exact Bool.noConfusion h1

private theorem bHalf {S : Fin 29 → Bool}
    (hsum : ∀ x y : Fin 29, S x = true → S y = true → S (x + y) = false)
    (x z : Fin 29) (hz : S z = true) (hxx : x + x = z := by rfl) :
    S x = false := by
  cases hx : S x
  · rfl
  · exfalso
    have h1 := hsum x x hx hx
    rw [hxx, hz] at h1
    exact Bool.noConfusion h1

private theorem cAP {S : Fin 29 → Bool}
    (hap : ∀ a d : Fin 29, d ≠ 0 → ∃ j : Fin 14, S (a + ⟨j.1, by omega⟩ * d) = true)
    (a d : Fin 29) (hd : d ≠ 0)
    (h0 : S (a + 0 * d) = false) (h1 : S (a + 1 * d) = false) (h2 : S (a + 2 * d) = false) (h3 : S (a + 3 * d) = false) (h4 : S (a + 4 * d) = false) (h5 : S (a + 5 * d) = false) (h6 : S (a + 6 * d) = false) (h7 : S (a + 7 * d) = false) (h8 : S (a + 8 * d) = false) (h9 : S (a + 9 * d) = false) (h10 : S (a + 10 * d) = false) (h11 : S (a + 11 * d) = false) (h12 : S (a + 12 * d) = false) (h13 : S (a + 13 * d) = false) : False := by
  obtain ⟨j, hj⟩ := hap a d hd
  fin_cases j <;> simp_all

private theorem eq_of_all {S T : Fin 29 → Bool}
    (h0 : S 0 = T 0) (h1 : S 1 = T 1) (h2 : S 2 = T 2) (h3 : S 3 = T 3) (h4 : S 4 = T 4) (h5 : S 5 = T 5) (h6 : S 6 = T 6) (h7 : S 7 = T 7) (h8 : S 8 = T 8) (h9 : S 9 = T 9) (h10 : S 10 = T 10) (h11 : S 11 = T 11) (h12 : S 12 = T 12) (h13 : S 13 = T 13) (h14 : S 14 = T 14) (h15 : S 15 = T 15) (h16 : S 16 = T 16) (h17 : S 17 = T 17) (h18 : S 18 = T 18) (h19 : S 19 = T 19) (h20 : S 20 = T 20) (h21 : S 21 = T 21) (h22 : S 22 = T 22) (h23 : S 23 = T 23) (h24 : S 24 = T 24) (h25 : S 25 = T 25) (h26 : S 26 = T 26) (h27 : S 27 = T 27) (h28 : S 28 = T 28) : S = T := by
  funext x; fin_cases x <;> assumption

private theorem hd1 : (1 : Fin 29) ≠ 0 := by decide
private theorem hd2 : (2 : Fin 29) ≠ 0 := by decide
private theorem hd3 : (3 : Fin 29) ≠ 0 := by decide
private theorem hd4 : (4 : Fin 29) ≠ 0 := by decide
private theorem hd5 : (5 : Fin 29) ≠ 0 := by decide
private theorem hd6 : (6 : Fin 29) ≠ 0 := by decide
private theorem hd7 : (7 : Fin 29) ≠ 0 := by decide
private theorem hd8 : (8 : Fin 29) ≠ 0 := by decide
private theorem hd9 : (9 : Fin 29) ≠ 0 := by decide
private theorem hd10 : (10 : Fin 29) ≠ 0 := by decide
private theorem hd11 : (11 : Fin 29) ≠ 0 := by decide
private theorem hd12 : (12 : Fin 29) ≠ 0 := by decide
private theorem hd13 : (13 : Fin 29) ≠ 0 := by decide
private theorem hd14 : (14 : Fin 29) ≠ 0 := by decide

theorem classify_mod29 {S : Fin 29 → Bool}
    (h1 : S 1 = true)
    (hsum : ∀ x y : Fin 29, S x = true → S y = true → S (x + y) = false)
    (hap : ∀ a d : Fin 29, d ≠ 0 → ∃ j : Fin 14, S (a + ⟨j.1, by omega⟩ * d) = true) :
    isSol S :=
  let r1 : S 1 = true := h1
  let b0 : S 0 = false := by
    cases h0 : S 0
    · rfl
    · exact False.elim (cSum hsum 0 0 0 h0 h0 h0)
  let b2 := bSum hsum 1 1 2 r1 r1
  let b15 := bHalf hsum 15 1 r1
  match h : S 5 with
  | true =>
    let r5 : S 5 = true := h
    let b6 := bSum hsum 1 5 6 r1 r5
    let b4 := bDiff hsum 1 4 5 r1 r5
    let b10 := bSum hsum 5 5 10 r5 r5
    let b17 := bHalf hsum 17 5 r5
    let b25 := bDiff hsum 5 25 1 r5 r1
    match h : S 8 with
    | true =>
      let r8 : S 8 = true := h
      let b9 := bSum hsum 1 8 9 r1 r8
      let b7 := bDiff hsum 1 7 8 r1 r8
      let b13 := bSum hsum 5 8 13 r5 r8
      let b3 := bDiff hsum 5 3 8 r5 r8
      let b16 := bSum hsum 8 8 16 r8 r8
      let b22 := bDiff hsum 8 22 1 r8 r1
      let b26 := bDiff hsum 8 26 5 r8 r5
      match h : S 12 with
      | true =>
        let r12 : S 12 = true := h
        let b11 := bDiff hsum 1 11 12 r1 r12
        let b20 := bSum hsum 8 12 20 r8 r12
        let b24 := bSum hsum 12 12 24 r12 r12
        let b18 := bDiff hsum 12 18 1 r12 r1
        let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 hr b7)
        let b28 := bSum hsum 1 27 28 r1 r27
        let b19 := bDiff hsum 8 19 27 r8 r27
        let b14 := bDiff hsum 27 14 12 r27 r12
        let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 7 hd7 b19 b26 b4 b11 b18 b25 b3 b10 b17 b24 b2 b9 b16 hr)
        let b21 := bSum hsum 23 27 21 r23 r27
        False.elim (cAP hap 17 9 hd9 b17 b26 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18)
      | false =>
        let b12 : S 12 = false := h
        match h : S 19 with
        | true =>
          let r19 : S 19 = true := h
          let b20 := bSum hsum 1 19 20 r1 r19
          let b18 := bDiff hsum 1 18 19 r1 r19
          let b24 := bSum hsum 5 19 24 r5 r19
          let b14 := bDiff hsum 5 14 19 r5 r19
          let b27 := bSum hsum 8 19 27 r8 r19
          let b11 := bDiff hsum 8 11 19 r8 r19
          False.elim (cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7)
        | false =>
          let b19 : S 19 = false := h
          let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 hr b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
          let b27 := bDiff hsum 1 27 28 r1 r28
          let b23 := bDiff hsum 5 23 28 r5 r28
          let b20 := bDiff hsum 8 20 28 r8 r28
          let b14 := bHalf hsum 14 28 r28
          False.elim (cAP hap 9 13 hd13 b9 b22 b6 b19 b3 b16 b0 b13 b26 b10 b23 b7 b20 b4)
    | false =>
      let b8 : S 8 = false := h
      match h : S 13 with
      | true =>
        let r13 : S 13 = true := h
        let b14 := bSum hsum 1 13 14 r1 r13
        let b12 := bDiff hsum 1 12 13 r1 r13
        let b18 := bSum hsum 5 13 18 r5 r13
        let b26 := bSum hsum 13 13 26 r13 r13
        let b21 := bHalf hsum 21 13 r13
        match h : S 19 with
        | true =>
          let r19 : S 19 = true := h
          let b20 := bSum hsum 1 19 20 r1 r19
          let b24 := bSum hsum 5 19 24 r5 r19
          let b3 := bSum hsum 13 19 3 r13 r19
          let b9 := bSum hsum 19 19 9 r19 r19
          let b11 := bDiff hsum 19 11 1 r19 r1
          let b23 := bDiff hsum 19 23 13 r19 r13
          False.elim (cAP hap 8 3 hd3 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12 b15 b18)
        | false =>
          let b19 : S 19 = false := h
          match h : S 23 with
          | true =>
            let r23 : S 23 = true := h
            let b24 := bSum hsum 1 23 24 r1 r23
            let b22 := bDiff hsum 1 22 23 r1 r23
            let b28 := bSum hsum 5 23 28 r5 r23
            let b7 := bSum hsum 13 23 7 r13 r23
            let b11 := bDiff hsum 23 11 5 r23 r5
            let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 11 hd11 b6 b17 b28 b10 b21 hr b14 b25 b7 b18 b0 b11 b22 b4)
            let b16 := bHalf hsum 16 3 r3
            let b27 := bDiff hsum 3 27 1 r3 r1
            let b20 := bDiff hsum 3 20 23 r3 r23
            let b9 := bDiff hsum 23 9 3 r23 r3
            False.elim (cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26)
          | false =>
            let b23 : S 23 = false := h
            let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 2 hd2 b15 b17 b19 b21 b23 b25 hr b0 b2 b4 b6 b8 b10 b12)
            let b28 := bSum hsum 1 27 28 r1 r27
            let b3 := bSum hsum 5 27 3 r5 r27
            let b22 := bDiff hsum 5 22 27 r5 r27
            let b11 := bSum hsum 13 27 11 r13 r27
            let b7 := bDiff hsum 27 7 5 r27 r5
            False.elim (cAP hap 6 11 hd11 b6 b17 b28 b10 b21 b3 b14 b25 b7 b18 b0 b11 b22 b4)
      | false =>
        let b13 : S 13 = false := h
        match h : S 19 with
        | true =>
          let r19 : S 19 = true := h
          let b20 := bSum hsum 1 19 20 r1 r19
          let b18 := bDiff hsum 1 18 19 r1 r19
          let b24 := bSum hsum 5 19 24 r5 r19
          let b14 := bDiff hsum 5 14 19 r5 r19
          let b9 := bSum hsum 19 19 9 r19 r19
          let b11 := bDiff hsum 19 11 1 r19 r1
          match h : S 22 with
          | true =>
            let r22 : S 22 = true := h
            let b23 := bSum hsum 1 22 23 r1 r22
            let b21 := bDiff hsum 1 21 22 r1 r22
            let b27 := bSum hsum 5 22 27 r5 r22
            let b12 := bSum hsum 19 22 12 r19 r22
            let b3 := bDiff hsum 19 3 22 r19 r22
            let b26 := bDiff hsum 22 26 19 r22 r19
            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10 b12 b14 hr b18)
            False.elim (cAP hap 8 3 hd3 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12 b15 b18)
          | false =>
            let b22 : S 22 = false := h
            let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 9 hd9 b8 b17 hr b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9)
            let b27 := bSum hsum 1 26 27 r1 r26
            let b21 := bDiff hsum 5 21 26 r5 r26
            let b16 := bSum hsum 19 26 16 r19 r26
            let b7 := bDiff hsum 19 7 26 r19 r26
            let b23 := bSum hsum 26 26 23 r26 r26
            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10 hr b14 b16 b18)
            False.elim (cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7)
        | false =>
          let b19 : S 19 = false := h
          match h : S 21 with
          | true =>
            let r21 : S 21 = true := h
            let b22 := bSum hsum 1 21 22 r1 r21
            let b20 := bDiff hsum 1 20 21 r1 r21
            let b26 := bSum hsum 5 21 26 r5 r21
            let b16 := bDiff hsum 5 16 21 r5 r21
            let b9 := bDiff hsum 21 9 1 r21 r1
            match h : S 11 with
            | true =>
              let r11 : S 11 = true := h
              let b12 := bSum hsum 1 11 12 r1 r11
              let b23 := bDiff hsum 11 23 5 r11 r5
              let b3 := bSum hsum 11 21 3 r11 r21
              let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 hr b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
              let b27 := bDiff hsum 1 27 28 r1 r28
              let b7 := bDiff hsum 21 7 28 r21 r28
              let b14 := bHalf hsum 14 28 r28
              let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 2 hd2 b23 b25 b27 b0 b2 b4 b6 b8 b10 b12 b14 b16 hr b20)
              False.elim (cAP hap 9 13 hd13 b9 b22 b6 b19 b3 b16 b0 b13 b26 b10 b23 b7 b20 b4)
            | false =>
              let b11 : S 11 = false := h
              let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 9 hd9 b8 b17 b26 b6 b15 hr b4 b13 b22 b2 b11 b20 b0 b9)
              let b23 := bDiff hsum 1 23 24 r1 r24
              let b3 := bDiff hsum 21 3 24 r21 r24
              let b12 := bHalf hsum 12 24 r24
              let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 hr b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
              let b27 := bDiff hsum 1 27 28 r1 r28
              let b7 := bDiff hsum 21 7 28 r21 r28
              let b14 := bHalf hsum 14 28 r28
              let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 1 hd1 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 hr b19)
              False.elim (cAP hap 9 13 hd13 b9 b22 b6 b19 b3 b16 b0 b13 b26 b10 b23 b7 b20 b4)
          | false =>
            let b21 : S 21 = false := h
            match h : S 23 with
            | true =>
              let r23 : S 23 = true := h
              let b24 := bSum hsum 1 23 24 r1 r23
              let b22 := bDiff hsum 1 22 23 r1 r23
              let b28 := bSum hsum 5 23 28 r5 r23
              let b18 := bDiff hsum 5 18 23 r5 r23
              let b26 := bHalf hsum 26 23 r23
              let b7 := bDiff hsum 23 7 1 r23 r1
              let b11 := bDiff hsum 23 11 5 r23 r5
              False.elim (cAP hap 10 9 hd9 b10 b19 b28 b8 b17 b26 b6 b15 b24 b4 b13 b22 b2 b11)
            | false =>
              let b23 : S 23 = false := h
              let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 2 hd2 b13 b15 b17 b19 b21 b23 b25 hr b0 b2 b4 b6 b8 b10)
              let b28 := bSum hsum 1 27 28 r1 r27
              let b26 := bDiff hsum 1 26 27 r1 r27
              let b3 := bSum hsum 5 27 3 r5 r27
              let b22 := bDiff hsum 5 22 27 r5 r27
              let b7 := bDiff hsum 27 7 5 r27 r5
              match h : S 11 with
              | true =>
                let r11 : S 11 = true := h
                let b12 := bSum hsum 1 11 12 r1 r11
                let b16 := bSum hsum 5 11 16 r5 r11
                let b20 := bHalf hsum 20 11 r11
                let b9 := bSum hsum 11 27 9 r11 r27
                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 4 hd4 b9 b13 b17 b21 b25 b0 b4 b8 b12 b16 b20 hr b28 b3)
                let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 8 hd8 b9 b17 b25 b4 b12 b20 b28 b7 b15 b23 b2 b10 hr b26)
                False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
              | false =>
                let b11 : S 11 = false := h
                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 b8 b17 b26 b6 b15 hr b4 b13 b22 b2 b11)
                let b12 := bHalf hsum 12 24 r24
                match h : S 14 with
                | true =>
                  let r14 : S 14 = true := h
                  let b9 := bDiff hsum 5 9 14 r5 r14
                  let b16 := bDiff hsum 14 16 1 r14 r1
                  let b20 := bDiff hsum 14 20 5 r14 r5
                  let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 8 hd8 b9 b17 b25 b4 b12 b20 b28 b7 b15 b23 b2 b10 hr b26)
                  False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
                | false =>
                  let b14 : S 14 = false := h
                  let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 11 hd11 b6 b17 b28 b10 b21 b3 b14 b25 b7 hr b0 b11 b22 b4)
                  let b9 := bHalf hsum 9 18 r18
                  let b16 := bDiff hsum 18 16 5 r18 r5
                  let b20 := bDiff hsum 27 20 18 r27 r18
                  False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
  | false =>
    let b5 : S 5 = false := h
    match h : S 7 with
    | true =>
      let r7 : S 7 = true := h
      let b8 := bSum hsum 1 7 8 r1 r7
      let b6 := bDiff hsum 1 6 7 r1 r7
      let b14 := bSum hsum 7 7 14 r7 r7
      let b18 := bHalf hsum 18 7 r7
      let b23 := bDiff hsum 7 23 1 r7 r1
      match h : S 4 with
      | true =>
        let r4 : S 4 = true := h
        let b3 := bDiff hsum 1 3 4 r1 r4
        let b26 := bDiff hsum 4 26 1 r4 r1
        let b11 := bSum hsum 4 7 11 r4 r7
        match h : S 9 with
        | true =>
          let r9 : S 9 = true := h
          let b10 := bSum hsum 1 9 10 r1 r9
          let b13 := bSum hsum 4 9 13 r4 r9
          let b16 := bSum hsum 7 9 16 r7 r9
          let b19 := bHalf hsum 19 9 r9
          let b21 := bDiff hsum 9 21 1 r9 r1
          let b24 := bDiff hsum 9 24 4 r9 r4
          let b27 := bDiff hsum 9 27 7 r9 r7
          False.elim (cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
        | false =>
          let b9 : S 9 = false := h
          match h : S 12 with
          | true =>
            let r12 : S 12 = true := h
            let b13 := bSum hsum 1 12 13 r1 r12
            let b16 := bSum hsum 4 12 16 r4 r12
            let b19 := bSum hsum 7 12 19 r7 r12
            let b24 := bSum hsum 12 12 24 r12 r12
            let b21 := bDiff hsum 12 21 4 r12 r4
            let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 8 hd8 b2 hr b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
            let b17 := bSum hsum 7 10 17 r7 r10
            let b20 := bSum hsum 10 10 20 r10 r10
            let b22 := bSum hsum 10 12 22 r10 r12
            let b27 := bDiff hsum 12 27 10 r12 r10
            let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 1 hd1 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 hr b26)
            let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 3 hd3 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9)
            False.elim (cAP hap 5 8 hd8 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19 b27 b6 b14 b22)
          | false =>
            let b12 : S 12 = false := h
            match h : S 17 with
            | true =>
              let r17 : S 17 = true := h
              let b16 := bDiff hsum 1 16 17 r1 r17
              let b21 := bSum hsum 4 17 21 r4 r17
              let b13 := bDiff hsum 4 13 17 r4 r17
              let b24 := bSum hsum 7 17 24 r7 r17
              let b10 := bDiff hsum 7 10 17 r7 r17
              let b19 := bDiff hsum 17 19 7 r17 r7
              False.elim (cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
            | false =>
              let b17 : S 17 = false := h
              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 hr b23 b26 b0 b3 b6 b9 b12)
              let b21 := bSum hsum 1 20 21 r1 r20
              let b19 := bDiff hsum 1 19 20 r1 r20
              let b24 := bSum hsum 4 20 24 r4 r20
              let b16 := bDiff hsum 4 16 20 r4 r20
              let b27 := bSum hsum 7 20 27 r7 r20
              let b13 := bDiff hsum 7 13 20 r7 r20
              let b10 := bHalf hsum 10 20 r20
              False.elim (cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
      | false =>
        let b4 : S 4 = false := h
        match h : S 10 with
        | true =>
          let r10 : S 10 = true := h
          let b11 := bSum hsum 1 10 11 r1 r10
          let b9 := bDiff hsum 1 9 10 r1 r10
          let b17 := bSum hsum 7 10 17 r7 r10
          let b3 := bDiff hsum 7 3 10 r7 r10
          let b20 := bSum hsum 10 10 20 r10 r10
          let b26 := bDiff hsum 10 26 7 r10 r7
          let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 hr)
          let b13 := bSum hsum 1 12 13 r1 r12
          let b19 := bSum hsum 7 12 19 r7 r12
          let b22 := bSum hsum 10 12 22 r10 r12
          let b24 := bSum hsum 12 12 24 r12 r12
          let b27 := bDiff hsum 12 27 10 r12 r10
          let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 3 hd3 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9)
          let b21 := bDiff hsum 7 21 28 r7 r28
          let b16 := bDiff hsum 12 16 28 r12 r28
          let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 1 hd1 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 hr b26)
          False.elim (cAP hap 5 8 hd8 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19 b27 b6 b14 b22)
        | false =>
          let b10 : S 10 = false := h
          match h : S 12 with
          | true =>
            let r12 : S 12 = true := h
            let b13 := bSum hsum 1 12 13 r1 r12
            let b11 := bDiff hsum 1 11 12 r1 r12
            let b19 := bSum hsum 7 12 19 r7 r12
            let b24 := bSum hsum 12 12 24 r12 r12
            match h : S 9 with
            | true =>
              let r9 : S 9 = true := h
              let b16 := bSum hsum 7 9 16 r7 r9
              let b21 := bDiff hsum 9 21 1 r9 r1
              let b27 := bDiff hsum 9 27 7 r9 r7
              let b3 := bDiff hsum 9 3 12 r9 r12
              let b26 := bDiff hsum 12 26 9 r12 r9
              False.elim (cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
            | false =>
              let b9 : S 9 = false := h
              let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 5 hd5 b8 b13 b18 b23 hr b4 b9 b14 b19 b24 b0 b5 b10 b15)
              let b27 := bDiff hsum 1 27 28 r1 r28
              let b21 := bDiff hsum 7 21 28 r7 r28
              let b16 := bDiff hsum 12 16 28 r12 r28
              match h : S 17 with
              | true =>
                let r17 : S 17 = true := h
                match h : S 3 with
                | true =>
                  let r3 : S 3 = true := h
                  let b20 := bSum hsum 3 17 20 r3 r17
                  let b25 := bDiff hsum 3 25 28 r3 r28
                  match h : S 22 with
                  | true =>
                    let r22 : S 22 = true := h
                    match h : S 26 with
                    | true =>
                      let r26 : S 26 = true := h
                      sol_inj_0 (eq_of_all b0 r1 b2 r3 b4 b5 b6 r7 b8 b9 b10 b11 r12 b13 b14 b15 b16 r17 b18 b19 b20 b21 r22 b23 b24 b25 r26 b27 r28)
                    | false =>
                      let b26 : S 26 = false := h
                      sol_inj_1 (eq_of_all b0 r1 b2 r3 b4 b5 b6 r7 b8 b9 b10 b11 r12 b13 b14 b15 b16 r17 b18 b19 b20 b21 r22 b23 b24 b25 b26 b27 r28)
                  | false =>
                    let b22 : S 22 = false := h
                    let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 9 hd9 hr b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27)
                    sol_inj_2 (eq_of_all b0 r1 b2 r3 b4 b5 b6 r7 b8 b9 b10 b11 r12 b13 b14 b15 b16 r17 b18 b19 b20 b21 b22 b23 b24 b25 r26 b27 r28)
                | false =>
                  let b3 : S 3 = false := h
                  let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 8 hd8 b2 b10 b18 hr b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
                  let b25 := bDiff hsum 1 25 26 r1 r26
                  let b20 := bDiff hsum 26 20 17 r26 r17
                  let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 8 hd8 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19 b27 b6 b14 hr)
                  sol_inj_3 (eq_of_all b0 r1 b2 b3 b4 b5 b6 r7 b8 b9 b10 b11 r12 b13 b14 b15 b16 r17 b18 b19 b20 b21 r22 b23 b24 b25 r26 b27 r28)
              | false =>
                let b17 : S 17 = false := h
                let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 2 hd2 b9 b11 b13 b15 b17 b19 b21 b23 hr b27 b0 b2 b4 b6)
                let b26 := bSum hsum 1 25 26 r1 r25
                let b3 := bSum hsum 7 25 3 r7 r25
                False.elim (cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
          | false =>
            let b12 : S 12 = false := h
            match h : S 16 with
            | true =>
              let r16 : S 16 = true := h
              let b17 := bSum hsum 1 16 17 r1 r16
              let b9 := bDiff hsum 7 9 16 r7 r16
              let b3 := bSum hsum 16 16 3 r16 r16
              let b20 := bDiff hsum 16 20 7 r16 r7
              match h : S 11 with
              | true =>
                let r11 : S 11 = true := h
                let b22 := bSum hsum 11 11 22 r11 r11
                let b19 := bDiff hsum 11 19 1 r11 r1
                let b25 := bDiff hsum 11 25 7 r11 r7
                let b27 := bSum hsum 11 16 27 r11 r16
                let b24 := bDiff hsum 16 24 11 r16 r11
                let r21 : S 21 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 2 hd2 b15 b17 b19 hr b23 b25 b27 b0 b2 b4 b6 b8 b10 b12)
                let b28 := bSum hsum 7 21 28 r7 r21
                let b13 := bSum hsum 21 21 13 r21 r21
                False.elim (cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b4 b9 b14 b19 b24 b0 b5 b10)
              | false =>
                let b11 : S 11 = false := h
                let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 hr b0 b3 b6 b9 b12)
                let b27 := bSum hsum 1 26 27 r1 r26
                let b25 := bDiff hsum 1 25 26 r1 r26
                let b19 := bDiff hsum 7 19 26 r7 r26
                let b13 := bSum hsum 16 26 13 r16 r26
                let r21 : S 21 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 2 hd2 b9 b11 b13 b15 b17 b19 hr b23 b25 b27 b0 b2 b4 b6)
                let b22 := bSum hsum 1 21 22 r1 r21
                let b28 := bSum hsum 7 21 28 r7 r21
                let b24 := bDiff hsum 21 24 16 r21 r16
                False.elim (cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b4 b9 b14 b19 b24 b0 b5 b10)
            | false =>
              let b16 : S 16 = false := h
              match h : S 21 with
              | true =>
                let r21 : S 21 = true := h
                let b22 := bSum hsum 1 21 22 r1 r21
                let b20 := bDiff hsum 1 20 21 r1 r21
                let b28 := bSum hsum 7 21 28 r7 r21
                let b13 := bSum hsum 21 21 13 r21 r21
                let b25 := bHalf hsum 25 21 r21
                let b9 := bDiff hsum 21 9 1 r21 r1
                let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 2 hd2 b23 b25 hr b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20)
                let b26 := bDiff hsum 1 26 27 r1 r27
                let b19 := bSum hsum 21 27 19 r21 r27
                let b3 := bDiff hsum 27 3 1 r27 r1
                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26)
                let b17 := bDiff hsum 7 17 24 r7 r24
                let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 hr b14 b17 b20 b23 b26 b0 b3 b6 b9 b12)
                False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
              | false =>
                let b21 : S 21 = false := h
                match h : S 25 with
                | true =>
                  let r25 : S 25 = true := h
                  let b26 := bSum hsum 1 25 26 r1 r25
                  let b24 := bDiff hsum 1 24 25 r1 r25
                  let b3 := bSum hsum 7 25 3 r7 r25
                  let b27 := bHalf hsum 27 25 r25
                  let b11 := bDiff hsum 25 11 7 r25 r7
                  let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 8 hd8 b15 b23 b2 b10 b18 b26 b5 hr b21 b0 b8 b16 b24 b3)
                  let b20 := bSum hsum 7 13 20 r7 r13
                  let b17 := bDiff hsum 13 17 1 r13 r1
                  let b9 := bSum hsum 13 25 9 r13 r25
                  let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 hr b24 b26)
                  False.elim (cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12)
                | false =>
                  let b25 : S 25 = false := h
                  let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 hr b0 b2 b4 b6 b8 b10 b12 b14 b16 b18)
                  let b28 := bSum hsum 1 27 28 r1 r27
                  let b26 := bDiff hsum 1 26 27 r1 r27
                  let b20 := bDiff hsum 7 20 27 r7 r27
                  let b3 := bDiff hsum 27 3 1 r27 r1
                  let b9 := bDiff hsum 27 9 7 r27 r7
                  match h : S 22 with
                  | true =>
                    let r22 : S 22 = true := h
                    let b11 := bHalf hsum 11 22 r22
                    let b24 := bDiff hsum 27 24 22 r27 r22
                    let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 hr b20 b23 b26 b0 b3 b6 b9 b12)
                    let b13 := bDiff hsum 17 13 1 r17 r1
                    let b19 := bDiff hsum 17 19 7 r17 r7
                    False.elim (cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b4 b9 b14 b19 b24 b0 b5 b10)
                  | false =>
                    let b22 : S 22 = false := h
                    let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26)
                    let b17 := bDiff hsum 7 17 24 r7 r24
                    let b19 := bSum hsum 24 24 19 r24 r24
                    let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 hr b14 b17 b20 b23 b26 b0 b3 b6 b9 b12)
                    let b13 := bDiff hsum 11 13 24 r11 r24
                    False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
    | false =>
      let b7 : S 7 = false := h
      match h : S 9 with
      | true =>
        let r9 : S 9 = true := h
        let b10 := bSum hsum 1 9 10 r1 r9
        let b8 := bDiff hsum 1 8 9 r1 r9
        let b18 := bSum hsum 9 9 18 r9 r9
        let b19 := bHalf hsum 19 9 r9
        let b21 := bDiff hsum 9 21 1 r9 r1
        match h : S 13 with
        | true =>
          let r13 : S 13 = true := h
          let b14 := bSum hsum 1 13 14 r1 r13
          let b12 := bDiff hsum 1 12 13 r1 r13
          let b22 := bSum hsum 9 13 22 r9 r13
          let b4 := bDiff hsum 9 4 13 r9 r13
          let b26 := bSum hsum 13 13 26 r13 r13
          let b17 := bDiff hsum 13 17 1 r13 r1
          let b25 := bDiff hsum 13 25 9 r13 r9
          match h : S 3 with
          | true =>
            let r3 : S 3 = true := h
            let b6 := bSum hsum 3 3 6 r3 r3
            let b16 := bHalf hsum 16 3 r3
            let b27 := bDiff hsum 3 27 1 r3 r1
            let b23 := bDiff hsum 9 23 3 r9 r3
            False.elim (cAP hap 15 2 hd2 b15 b17 b19 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10 b12)
          | false =>
            let b3 : S 3 = false := h
            let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 11 hd11 b10 b21 b3 b14 b25 b7 b18 b0 hr b22 b4 b15 b26 b8)
            let b20 := bSum hsum 9 11 20 r9 r11
            let b27 := bDiff hsum 11 27 9 r11 r9
            let b24 := bSum hsum 11 13 24 r11 r13
            False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
        | false =>
          let b13 : S 13 = false := h
          match h : S 16 with
          | true =>
            let r16 : S 16 = true := h
            let b17 := bSum hsum 1 16 17 r1 r16
            let b25 := bSum hsum 9 16 25 r9 r16
            let b3 := bSum hsum 16 16 3 r16 r16
            let b14 := bDiff hsum 16 14 1 r16 r1
            let b22 := bDiff hsum 16 22 9 r16 r9
            match h : S 6 with
            | true =>
              let r6 : S 6 = true := h
              let b12 := bSum hsum 6 6 12 r6 r6
              let b24 := bDiff hsum 6 24 1 r6 r1
              let b26 := bDiff hsum 9 26 6 r9 r6
              let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 hr b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
              let b28 := bSum hsum 1 27 28 r1 r27
              let b4 := bSum hsum 6 27 4 r6 r27
              let b11 := bDiff hsum 16 11 27 r16 r27
              let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 10 hd10 b11 b21 b2 b12 b22 b3 b13 hr b4 b14 b24 b5 b15 b25)
              False.elim (cAP hap 10 11 hd11 b10 b21 b3 b14 b25 b7 b18 b0 b11 b22 b4 b15 b26 b8)
            | false =>
              let b6 : S 6 = false := h
              match h : S 24 with
              | true =>
                let r24 : S 24 = true := h
                let b23 := bDiff hsum 1 23 24 r1 r24
                let b4 := bSum hsum 9 24 4 r9 r24
                let b11 := bSum hsum 16 24 11 r16 r24
                let b12 := bHalf hsum 12 24 r24
                let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 2 hd2 b11 b13 b15 b17 b19 b21 b23 b25 hr b0 b2 b4 b6 b8)
                let b28 := bSum hsum 1 27 28 r1 r27
                let b26 := bDiff hsum 1 26 27 r1 r27
                let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 3 hd3 b19 b22 b25 b28 b2 b5 b8 b11 b14 b17 hr b23 b26 b0)
                False.elim (cAP hap 6 11 hd11 b6 b17 b28 b10 b21 b3 b14 b25 b7 b18 b0 b11 b22 b4)
              | false =>
                let b24 : S 24 = false := h
                let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 b24 b6 b17 hr b10 b21 b3 b14 b25 b7 b18 b0)
                let b27 := bDiff hsum 1 27 28 r1 r28
                let b12 := bDiff hsum 16 12 28 r16 r28
                False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
          | false =>
            let b16 : S 16 = false := h
            match h : S 23 with
            | true =>
              let r23 : S 23 = true := h
              let b24 := bSum hsum 1 23 24 r1 r23
              let b22 := bDiff hsum 1 22 23 r1 r23
              let b3 := bSum hsum 9 23 3 r9 r23
              let b14 := bDiff hsum 9 14 23 r9 r23
              let b17 := bSum hsum 23 23 17 r23 r23
              let b26 := bHalf hsum 26 23 r23
              let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 hr b19)
              let b12 := bSum hsum 1 11 12 r1 r11
              let b20 := bSum hsum 9 11 20 r9 r11
              let b27 := bDiff hsum 11 27 9 r11 r9
              False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
            | false =>
              let b23 : S 23 = false := h
              match h : S 24 with
              | true =>
                let r24 : S 24 = true := h
                let b25 := bSum hsum 1 24 25 r1 r24
                let b4 := bSum hsum 9 24 4 r9 r24
                let b12 := bHalf hsum 12 24 r24
                let b6 := bDiff hsum 24 6 1 r24 r1
                let b14 := bDiff hsum 24 14 9 r24 r9
                let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 b25 hr b0 b2 b4 b6 b8 b10 b12 b14 b16)
                let b28 := bSum hsum 1 27 28 r1 r27
                let b26 := bDiff hsum 1 26 27 r1 r27
                let b22 := bSum hsum 24 27 22 r24 r27
                let b3 := bDiff hsum 24 3 27 r24 r27
                let b11 := bDiff hsum 27 11 9 r27 r9
                False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b2 b5 b8 b11 b14)
              | false =>
                let b24 : S 24 = false := h
                let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b2 b10 b18 hr b5 b13 b21 b0 b8 b16 b24)
                let b27 := bSum hsum 1 26 27 r1 r26
                let b25 := bDiff hsum 1 25 26 r1 r26
                let b6 := bSum hsum 9 26 6 r9 r26
                let b17 := bDiff hsum 9 17 26 r9 r26
                let b4 := bDiff hsum 26 4 1 r26 r1
                let b12 := bDiff hsum 26 12 9 r26 r9
                let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 2 hd2 hr b13 b15 b17 b19 b21 b23 b25 b27 b0 b2 b4 b6 b8)
                let b20 := bSum hsum 9 11 20 r9 r11
                let b22 := bSum hsum 11 11 22 r11 r11
                let b14 := bDiff hsum 26 14 11 r26 r11
                False.elim (cAP hap 12 1 hd1 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25)
      | false =>
        let b9 : S 9 = false := h
        match h : S 11 with
        | true =>
          let r11 : S 11 = true := h
          let b12 := bSum hsum 1 11 12 r1 r11
          let b10 := bDiff hsum 1 10 11 r1 r11
          let b22 := bSum hsum 11 11 22 r11 r11
          let b20 := bHalf hsum 20 11 r11
          let b19 := bDiff hsum 11 19 1 r11 r1
          match h : S 3 with
          | true =>
            let r3 : S 3 = true := h
            let b4 := bSum hsum 1 3 4 r1 r3
            let b6 := bSum hsum 3 3 6 r3 r3
            let b16 := bHalf hsum 16 3 r3
            let b27 := bDiff hsum 3 27 1 r3 r1
            let b14 := bSum hsum 3 11 14 r3 r11
            let b8 := bDiff hsum 3 8 11 r3 r11
            let b21 := bDiff hsum 11 21 3 r11 r3
            match h : S 23 with
            | true =>
              let r23 : S 23 = true := h
              let b24 := bSum hsum 1 23 24 r1 r23
              let b26 := bSum hsum 3 23 26 r3 r23
              let b17 := bSum hsum 23 23 17 r23 r23
              let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 hr b20 b22 b24 b26)
              False.elim (cAP hap 5 12 hd12 b5 b17 b0 b12 b24 b7 b19 b2 b14 b26 b9 b21 b4 b16)
            | false =>
              let b23 : S 23 = false := h
              let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 hr b27 b0 b2 b4 b6 b8 b10 b12 b14 b16)
              let b26 := bSum hsum 1 25 26 r1 r25
              let b24 := bDiff hsum 1 24 25 r1 r25
              let b28 := bSum hsum 3 25 28 r3 r25
              let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 hr b20 b22 b24 b26)
              let b17 := bDiff hsum 1 17 18 r1 r18
              let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 7 hd7 b0 b7 b14 b21 b28 b6 hr b20 b27 b5 b12 b19 b26 b4)
              False.elim (cAP hap 5 12 hd12 b5 b17 b0 b12 b24 b7 b19 b2 b14 b26 b9 b21 b4 b16)
          | false =>
            let b3 : S 3 = false := h
            match h : S 17 with
            | true =>
              let r17 : S 17 = true := h
              let b18 := bSum hsum 1 17 18 r1 r17
              let b16 := bDiff hsum 1 16 17 r1 r17
              let b28 := bSum hsum 11 17 28 r11 r17
              let b6 := bDiff hsum 11 6 17 r11 r17
              let b23 := bHalf hsum 23 17 r17
              let b13 := bDiff hsum 17 13 1 r17 r1
              let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 13 hd13 b5 b18 b2 b15 b28 b12 hr b9 b22 b6 b19 b3 b16 b0)
              let b26 := bSum hsum 1 25 26 r1 r25
              let b24 := bDiff hsum 1 24 25 r1 r25
              let b14 := bDiff hsum 11 14 25 r11 r25
              let b8 := bDiff hsum 17 8 25 r17 r25
              let b21 := bSum hsum 25 25 21 r25 r25
              let b27 := bHalf hsum 27 25 r25
              let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 hr b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26)
              False.elim (cAP hap 8 7 hd7 b8 b15 b22 b0 b7 b14 b21 b28 b6 b13 b20 b27 b5 b12)
            | false =>
              let b17 : S 17 = false := h
              match h : S 24 with
              | true =>
                let r24 : S 24 = true := h
                let b25 := bSum hsum 1 24 25 r1 r24
                let b23 := bDiff hsum 1 23 24 r1 r24
                let b6 := bSum hsum 11 24 6 r11 r24
                let b13 := bDiff hsum 11 13 24 r11 r24
                let b16 := bDiff hsum 24 16 11 r24 r11
                let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 13 hd13 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 hr b10 b23 b7)
                let b27 := bSum hsum 1 26 27 r1 r26
                let b8 := bSum hsum 11 26 8 r11 r26
                let b21 := bSum hsum 24 26 21 r24 r26
                let b4 := bDiff hsum 26 4 1 r26 r1
                let b14 := bDiff hsum 26 14 11 r26 r11
                False.elim (cAP hap 13 2 hd2 b13 b15 b17 b19 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10)
              | false =>
                let b24 : S 24 = false := h
                let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 12 hd12 b20 b3 b15 hr b10 b22 b5 b17 b0 b12 b24 b7 b19 b2)
                let b28 := bSum hsum 1 27 28 r1 r27
                let b26 := bDiff hsum 1 26 27 r1 r27
                let b16 := bDiff hsum 11 16 27 r11 r27
                let b25 := bSum hsum 27 27 25 r27 r27
                let b13 := bDiff hsum 27 13 11 r27 r11
                let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 hr b19 b3 b16 b0 b13 b26)
                let b4 := bSum hsum 6 27 4 r6 r27
                let b21 := bDiff hsum 6 21 27 r6 r27
                let b8 := bDiff hsum 27 8 6 r27 r6
                False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b0 b4 b8 b12 b16 b20 b24 b28)
        | false =>
          let b11 : S 11 = false := h
          match h : S 13 with
          | true =>
            let r13 : S 13 = true := h
            let b14 := bSum hsum 1 13 14 r1 r13
            let b12 := bDiff hsum 1 12 13 r1 r13
            let b26 := bSum hsum 13 13 26 r13 r13
            let b21 := bHalf hsum 21 13 r13
            let b17 := bDiff hsum 13 17 1 r13 r1
            match h : S 4 with
            | true =>
              let r4 : S 4 = true := h
              let b3 := bDiff hsum 1 3 4 r1 r4
              let b8 := bSum hsum 4 4 8 r4 r4
              let b20 := bDiff hsum 13 20 4 r13 r4
              match h : S 6 with
              | true =>
                let r6 : S 6 = true := h
                let b10 := bSum hsum 4 6 10 r4 r6
                let b24 := bDiff hsum 6 24 1 r6 r1
                let b27 := bDiff hsum 6 27 4 r6 r4
                let b19 := bSum hsum 6 13 19 r6 r13
                let b22 := bDiff hsum 13 22 6 r13 r6
                False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
              | false =>
                let b6 : S 6 = false := h
                let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 hr b26 b0 b3 b6 b9 b12)
                let b24 := bSum hsum 1 23 24 r1 r23
                let b22 := bDiff hsum 1 22 23 r1 r23
                let b27 := bSum hsum 4 23 27 r4 r23
                let b19 := bDiff hsum 4 19 23 r4 r23
                let b10 := bDiff hsum 13 10 23 r13 r23
                False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
            | false =>
              let b4 : S 4 = false := h
              match h : S 16 with
              | true =>
                let r16 : S 16 = true := h
                let b3 := bDiff hsum 13 3 16 r13 r16
                let b8 := bHalf hsum 8 16 r16
                match h : S 6 with
                | true =>
                  let r6 : S 6 = true := h
                  let b24 := bDiff hsum 6 24 1 r6 r1
                  let b19 := bSum hsum 6 13 19 r6 r13
                  let b22 := bSum hsum 6 16 22 r6 r16
                  let b10 := bDiff hsum 6 10 16 r6 r16
                  let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 hr b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                  let b28 := bSum hsum 1 27 28 r1 r27
                  let b25 := bSum hsum 27 27 25 r27 r27
                  let b18 := bDiff hsum 27 18 16 r27 r16
                  False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b4 b11 b18 b25 b3 b10 b17 b24 b2 b9)
                | false =>
                  let b6 : S 6 = false := h
                  match h : S 20 with
                  | true =>
                    let r20 : S 20 = true := h
                    let b19 := bDiff hsum 1 19 20 r1 r20
                    let b10 := bHalf hsum 10 20 r20
                    let b22 := bDiff hsum 20 22 13 r20 r13
                    let b25 := bDiff hsum 20 25 16 r20 r16
                    let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 11 hd11 b10 b21 b3 b14 b25 b7 hr b0 b11 b22 b4 b15 b26 b8)
                    let b24 := bDiff hsum 18 24 13 r18 r13
                    let b27 := bDiff hsum 18 27 16 r18 r16
                    let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 2 hd2 b15 b17 b19 b21 hr b25 b27 b0 b2 b4 b6 b8 b10 b12)
                    False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                  | false =>
                    let b20 : S 20 = false := h
                    let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 hr b26 b0 b3 b6 b9 b12)
                    let b24 := bSum hsum 1 23 24 r1 r23
                    let b22 := bDiff hsum 1 22 23 r1 r23
                    let b10 := bDiff hsum 13 10 23 r13 r23
                    let b19 := bDiff hsum 23 19 13 r23 r13
                    let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 hr b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                    let b28 := bSum hsum 1 27 28 r1 r27
                    let b25 := bSum hsum 27 27 25 r27 r27
                    let b18 := bDiff hsum 27 18 16 r27 r16
                    False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b4 b11 b18 b25 b3 b10 b17 b24 b2 b9)
              | false =>
                let b16 : S 16 = false := h
                match h : S 19 with
                | true =>
                  let r19 : S 19 = true := h
                  let b20 := bSum hsum 1 19 20 r1 r19
                  let b18 := bDiff hsum 1 18 19 r1 r19
                  let b3 := bSum hsum 13 19 3 r13 r19
                  let b6 := bDiff hsum 13 6 19 r13 r19
                  let b24 := bHalf hsum 24 19 r19
                  let b23 := bDiff hsum 19 23 13 r19 r13
                  let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 hr b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12)
                  let b22 := bDiff hsum 8 22 1 r8 r1
                  let b27 := bSum hsum 8 19 27 r8 r19
                  False.elim (cAP hap 11 3 hd3 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12 b15 b18 b21)
                | false =>
                  let b19 : S 19 = false := h
                  let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b0 b12 hr b7 b19 b2 b14 b26 b9 b21 b4 b16)
                  let b25 := bSum hsum 1 24 25 r1 r24
                  let b23 := bDiff hsum 1 23 24 r1 r24
                  let b8 := bSum hsum 13 24 8 r13 r24
                  let b6 := bDiff hsum 24 6 1 r24 r1
                  let b18 := bDiff hsum 24 18 13 r24 r13
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 12 hd12 b7 b19 b2 b14 b26 b9 b21 b4 b16 hr b11 b23 b6 b18)
                  let b27 := bDiff hsum 1 27 28 r1 r28
                  let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 2 hd2 b15 b17 b19 b21 b23 b25 b27 b0 b2 b4 b6 b8 hr b12)
                  let b20 := bSum hsum 10 10 20 r10 r10
                  let b3 := bDiff hsum 10 3 13 r10 r13
                  False.elim (cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12)
          | false =>
            let b13 : S 13 = false := h
            match h : S 17 with
            | true =>
              let r17 : S 17 = true := h
              let b18 := bSum hsum 1 17 18 r1 r17
              let b16 := bDiff hsum 1 16 17 r1 r17
              let b23 := bHalf hsum 23 17 r17
              match h : S 8 with
              | true =>
                let r8 : S 8 = true := h
                let b4 := bHalf hsum 4 8 r8
                let b22 := bDiff hsum 8 22 1 r8 r1
                let b25 := bSum hsum 8 17 25 r8 r17
                let b20 := bDiff hsum 17 20 8 r17 r8
                let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 b22 b2 b11 b20 b0 b9 b18 hr b7 b16 b25 b5)
                let b28 := bSum hsum 1 27 28 r1 r27
                let b26 := bDiff hsum 1 26 27 r1 r27
                let b6 := bSum hsum 8 27 6 r8 r27
                let b19 := bDiff hsum 8 19 27 r8 r27
                let b10 := bDiff hsum 17 10 27 r17 r27
                let b3 := bDiff hsum 27 3 1 r27 r1
                let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 8 hd8 b25 b4 hr b20 b28 b7 b15 b23 b2 b10 b18 b26 b5 b13)
                let b24 := bSum hsum 12 12 24 r12 r12
                let b14 := bDiff hsum 27 14 12 r27 r12
                False.elim (cAP hap 13 5 hd5 b13 b18 b23 b28 b4 b9 b14 b19 b24 b0 b5 b10 b15 b20)
              | false =>
                let b8 : S 8 = false := h
                match h : S 10 with
                | true =>
                  let r10 : S 10 = true := h
                  let b20 := bSum hsum 10 10 20 r10 r10
                  let b27 := bSum hsum 10 17 27 r10 r17
                  let b22 := bDiff hsum 17 22 10 r17 r10
                  match h : S 4 with
                  | true =>
                    let r4 : S 4 = true := h
                    let b3 := bDiff hsum 1 3 4 r1 r4
                    let b26 := bDiff hsum 4 26 1 r4 r1
                    let b14 := bSum hsum 4 10 14 r4 r10
                    let b6 := bDiff hsum 4 6 10 r4 r10
                    let b21 := bSum hsum 4 17 21 r4 r17
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 9 hd9 b2 b11 b20 b0 b9 b18 b27 b7 b16 hr b5 b14 b23 b3)
                    let b24 := bDiff hsum 1 24 25 r1 r25
                    let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 8 hd8 b5 b13 b21 b0 b8 b16 b24 b3 b11 hr b27 b6 b14 b22)
                    match h : S 12 with
                    | true =>
                      let r12 : S 12 = true := h
                      match h : S 28 with
                      | true =>
                        let r28 : S 28 = true := h
                        sol_inj_4 (eq_of_all b0 r1 b2 b3 r4 b5 b6 b7 b8 b9 r10 b11 r12 b13 b14 b15 b16 r17 b18 r19 b20 b21 b22 b23 b24 r25 b26 b27 r28)
                      | false =>
                        let b28 : S 28 = false := h
                        sol_inj_5 (eq_of_all b0 r1 b2 b3 r4 b5 b6 b7 b8 b9 r10 b11 r12 b13 b14 b15 b16 r17 b18 r19 b20 b21 b22 b23 b24 r25 b26 b27 b28)
                    | false =>
                      let b12 : S 12 = false := h
                      let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 7 hd7 b8 b15 b22 b0 b7 b14 b21 hr b6 b13 b20 b27 b5 b12)
                      sol_inj_6 (eq_of_all b0 r1 b2 b3 r4 b5 b6 b7 b8 b9 r10 b11 b12 b13 b14 b15 b16 r17 b18 r19 b20 b21 b22 b23 b24 r25 b26 b27 r28)
                  | false =>
                    let b4 : S 4 = false := h
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7 b16 hr b5)
                    let b26 := bSum hsum 1 25 26 r1 r25
                    let b24 := bDiff hsum 1 24 25 r1 r25
                    let b6 := bSum hsum 10 25 6 r10 r25
                    let b21 := bSum hsum 25 25 21 r25 r25
                    let b14 := bDiff hsum 25 14 10 r25 r10
                    False.elim (cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7)
                | false =>
                  let b10 : S 10 = false := h
                  match h : S 21 with
                  | true =>
                    let r21 : S 21 = true := h
                    let b22 := bSum hsum 1 21 22 r1 r21
                    let b20 := bDiff hsum 1 20 21 r1 r21
                    let b4 := bDiff hsum 17 4 21 r17 r21
                    let b25 := bHalf hsum 25 21 r21
                    let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 b22 b2 b11 b20 b0 b9 b18 hr b7 b16 b25 b5)
                    let b28 := bSum hsum 1 27 28 r1 r27
                    let b26 := bDiff hsum 1 26 27 r1 r27
                    let b19 := bSum hsum 21 27 19 r21 r27
                    let b6 := bDiff hsum 21 6 27 r21 r27
                    let b3 := bDiff hsum 27 3 1 r27 r1
                    let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b2 b5 b8 b11 hr)
                    let b12 := bSum hsum 14 27 12 r14 r27
                    let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 hr b28 b3 b7 b11 b15 b19 b23)
                    False.elim (cAP hap 25 8 hd8 b25 b4 b12 b20 b28 b7 b15 b23 b2 b10 b18 b26 b5 b13)
                  | false =>
                    let b21 : S 21 = false := h
                    match h : S 24 with
                    | true =>
                      let r24 : S 24 = true := h
                      let b25 := bSum hsum 1 24 25 r1 r24
                      let b12 := bSum hsum 17 24 12 r17 r24
                      let b19 := bSum hsum 24 24 19 r24 r24
                      let b6 := bDiff hsum 24 6 1 r24 r1
                      let b22 := bDiff hsum 24 22 17 r24 r17
                      match h : S 26 with
                      | true =>
                        let r26 : S 26 = true := h
                        let b27 := bSum hsum 1 26 27 r1 r26
                        let b14 := bSum hsum 17 26 14 r17 r26
                        let b4 := bDiff hsum 26 4 1 r26 r1
                        let b20 := bDiff hsum 26 20 17 r26 r17
                        let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 hr b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
                        False.elim (cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10 b12 b14 b16)
                      | false =>
                        let b26 : S 26 = false := h
                        let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 8 hd8 hr b7 b15 b23 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16)
                        let b27 := bDiff hsum 1 27 28 r1 r28
                        let b4 := bDiff hsum 24 4 28 r24 r28
                        let b14 := bHalf hsum 14 28 r28
                        let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 hr b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
                        let b20 := bSum hsum 3 17 20 r3 r17
                        False.elim (cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10 b12 b14 b16)
                    | false =>
                      let b24 : S 24 = false := h
                      let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b2 b10 b18 hr b5 b13 b21 b0 b8 b16 b24)
                      let b27 := bSum hsum 1 26 27 r1 r26
                      let b25 := bDiff hsum 1 25 26 r1 r26
                      let b14 := bSum hsum 17 26 14 r17 r26
                      let b4 := bDiff hsum 26 4 1 r26 r1
                      let b20 := bDiff hsum 26 20 17 r26 r17
                      let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 9 hd9 b2 b11 b20 b0 b9 b18 b27 b7 b16 b25 b5 b14 b23 hr)
                      let b6 := bSum hsum 3 3 6 r3 r3
                      let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 b27 b0 b2 b4 b6 b8 b10 hr b14 b16 b18)
                      let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 hr b2 b11 b20 b0 b9 b18 b27 b7 b16 b25 b5)
                      let b19 := bDiff hsum 3 19 22 r3 r22
                      let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 5 hd5 b8 b13 b18 b23 hr b4 b9 b14 b19 b24 b0 b5 b10 b15)
                      sol_inj_7 (eq_of_all b0 r1 b2 r3 b4 b5 b6 b7 b8 b9 b10 b11 r12 b13 b14 b15 b16 r17 b18 b19 b20 b21 r22 b23 b24 b25 r26 b27 r28)
            | false =>
              let b17 : S 17 = false := h
              match h : S 19 with
              | true =>
                let r19 : S 19 = true := h
                let b20 := bSum hsum 1 19 20 r1 r19
                let b18 := bDiff hsum 1 18 19 r1 r19
                let b24 := bHalf hsum 24 19 r19
                match h : S 4 with
                | true =>
                  let r4 : S 4 = true := h
                  let b3 := bDiff hsum 1 3 4 r1 r4
                  let b8 := bSum hsum 4 4 8 r4 r4
                  let b26 := bDiff hsum 4 26 1 r4 r1
                  let b23 := bSum hsum 4 19 23 r4 r19
                  let b14 := bDiff hsum 19 14 4 r19 r4
                  match h : S 6 with
                  | true =>
                    let r6 : S 6 = true := h
                    let b10 := bSum hsum 4 6 10 r4 r6
                    let b12 := bSum hsum 6 6 12 r6 r6
                    let b27 := bDiff hsum 6 27 4 r6 r4
                    let b25 := bSum hsum 6 19 25 r6 r19
                    let b16 := bDiff hsum 19 16 6 r19 r6
                    let r21 : S 21 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b2 b10 b18 b26 b5 b13 hr b0 b8 b16 b24)
                    let b22 := bSum hsum 1 21 22 r1 r21
                    let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 3 hd3 b22 b25 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3)
                    False.elim (cAP hap 2 9 hd9 b2 b11 b20 b0 b9 b18 b27 b7 b16 b25 b5 b14 b23 b3)
                  | false =>
                    let b6 : S 6 = false := h
                    let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 hr)
                    let b16 := bSum hsum 4 12 16 r4 r12
                    let b21 := bDiff hsum 12 21 4 r12 r4
                    let b22 := bDiff hsum 19 22 12 r19 r12
                    let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 3 hd3 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9)
                    let b27 := bDiff hsum 1 27 28 r1 r28
                    let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b2 hr b18 b26 b5 b13 b21 b0 b8 b16 b24)
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 9 hd9 b2 b11 b20 b0 b9 b18 b27 b7 b16 hr b5 b14 b23 b3)
                    sol_inj_8 (eq_of_all b0 r1 b2 b3 r4 b5 b6 b7 b8 b9 r10 b11 r12 b13 b14 b15 b16 b17 b18 r19 b20 b21 b22 b23 b24 r25 b26 b27 r28)
                | false =>
                  let b4 : S 4 = false := h
                  match h : S 6 with
                  | true =>
                    let r6 : S 6 = true := h
                    let b12 := bSum hsum 6 6 12 r6 r6
                    let b3 := bHalf hsum 3 6 r6
                    let b25 := bSum hsum 6 19 25 r6 r19
                    let b16 := bDiff hsum 19 16 6 r19 r6
                    match h : S 22 with
                    | true =>
                      let r22 : S 22 = true := h
                      let b23 := bSum hsum 1 22 23 r1 r22
                      let b21 := bDiff hsum 1 21 22 r1 r22
                      let b28 := bSum hsum 6 22 28 r6 r22
                      let b8 := bDiff hsum 22 8 1 r22 r1
                      let b26 := bDiff hsum 22 26 19 r22 r19
                      False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b0 b4 b8 b12 b16 b20 b24 b28)
                    | false =>
                      let b22 : S 22 = false := h
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 b22 b2 b11 b20 b0 b9 b18 hr b7 b16 b25 b5)
                      let b28 := bSum hsum 1 27 28 r1 r27
                      let b26 := bDiff hsum 1 26 27 r1 r27
                      let b21 := bDiff hsum 6 21 27 r6 r27
                      let b8 := bDiff hsum 19 8 27 r19 r27
                      False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b0 b4 b8 b12 b16 b20 b24 b28)
                  | false =>
                    let b6 : S 6 = false := h
                    match h : S 22 with
                    | true =>
                      let r22 : S 22 = true := h
                      let b23 := bSum hsum 1 22 23 r1 r22
                      let b21 := bDiff hsum 1 21 22 r1 r22
                      let b12 := bSum hsum 19 22 12 r19 r22
                      let b3 := bDiff hsum 19 3 22 r19 r22
                      let b8 := bDiff hsum 22 8 1 r22 r1
                      let b26 := bDiff hsum 22 26 19 r22 r19
                      let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 hr b17 b20 b23 b26 b0 b3 b6 b9 b12)
                      let b28 := bSum hsum 14 14 28 r14 r14
                      let b16 := bDiff hsum 14 16 1 r14 r1
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b0 b3 b6 b9 b12 b15 b18 b21 b24 hr)
                      let b25 := bSum hsum 27 27 25 r27 r27
                      False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b0 b4 b8 b12 b16 b20 b24 b28)
                    | false =>
                      let b22 : S 22 = false := h
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 hr b7)
                      let b28 := bSum hsum 1 27 28 r1 r27
                      let b26 := bDiff hsum 1 26 27 r1 r27
                      let b8 := bDiff hsum 19 8 27 r19 r27
                      let b25 := bSum hsum 27 27 25 r27 r27
                      let b3 := bDiff hsum 27 3 1 r27 r1
                      let b21 := bDiff hsum 27 21 19 r27 r19
                      False.elim (cAP hap 8 9 hd9 b8 b17 b26 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9)
              | false =>
                let b19 : S 19 = false := h
                match h : S 21 with
                | true =>
                  let r21 : S 21 = true := h
                  let b22 := bSum hsum 1 21 22 r1 r21
                  let b20 := bDiff hsum 1 20 21 r1 r21
                  let b25 := bHalf hsum 25 21 r21
                  match h : S 4 with
                  | true =>
                    let r4 : S 4 = true := h
                    let b3 := bDiff hsum 1 3 4 r1 r4
                    let b8 := bSum hsum 4 4 8 r4 r4
                    let b26 := bDiff hsum 4 26 1 r4 r1
                    let b12 := bDiff hsum 21 12 4 r21 r4
                    match h : S 6 with
                    | true =>
                      let r6 : S 6 = true := h
                      let b10 := bSum hsum 4 6 10 r4 r6
                      let b24 := bDiff hsum 6 24 1 r6 r1
                      let b27 := bDiff hsum 6 27 4 r6 r4
                      let b14 := bDiff hsum 21 14 6 r21 r6
                      False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                    | false =>
                      let b6 : S 6 = false := h
                      match h : S 14 with
                      | true =>
                        let r14 : S 14 = true := h
                        let b18 := bSum hsum 4 14 18 r4 r14
                        let b10 := bDiff hsum 4 10 14 r4 r14
                        let b28 := bSum hsum 14 14 28 r14 r14
                        let b16 := bDiff hsum 14 16 1 r14 r1
                        let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 10 hd10 b5 b15 b25 b6 b16 b26 b7 b17 hr b8 b18 b28 b9 b19)
                        let b23 := bDiff hsum 4 23 27 r4 r27
                        False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
                      | false =>
                        let b14 : S 14 = false := h
                        let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 hr b26 b0 b3 b6 b9 b12)
                        let b24 := bSum hsum 1 23 24 r1 r23
                        let b27 := bSum hsum 4 23 27 r4 r23
                        let b10 := bDiff hsum 23 10 4 r23 r4
                        False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                  | false =>
                    let b4 : S 4 = false := h
                    match h : S 16 with
                    | true =>
                      let r16 : S 16 = true := h
                      let b3 := bSum hsum 16 16 3 r16 r16
                      let b8 := bHalf hsum 8 16 r16
                      let b14 := bDiff hsum 16 14 1 r16 r1
                      let b24 := bDiff hsum 21 24 16 r21 r16
                      match h : S 6 with
                      | true =>
                        let r6 : S 6 = true := h
                        let b12 := bSum hsum 6 6 12 r6 r6
                        let b10 := bDiff hsum 6 10 16 r6 r16
                        let b27 := bSum hsum 6 21 27 r6 r21
                        False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                      | false =>
                        let b6 : S 6 = false := h
                        let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 9 hd9 b8 b17 hr b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9)
                        let b27 := bSum hsum 1 26 27 r1 r26
                        let b10 := bDiff hsum 16 10 26 r16 r26
                        let b18 := bSum hsum 21 26 18 r21 r26
                        let b23 := bSum hsum 26 26 23 r26 r26
                        let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 hr b13 b14 b15)
                        let b28 := bSum hsum 12 16 28 r12 r16
                        False.elim (cAP hap 20 4 hd4 b20 b24 b28 b3 b7 b11 b15 b19 b23 b27 b2 b6 b10 b14)
                    | false =>
                      let b16 : S 16 = false := h
                      match h : S 18 with
                      | true =>
                        let r18 : S 18 = true := h
                        let b12 := bDiff hsum 18 12 1 r18 r1
                        let b10 := bSum hsum 18 21 10 r18 r21
                        let b3 := bDiff hsum 18 3 21 r18 r21
                        let b26 := bDiff hsum 21 26 18 r21 r18
                        match h : S 24 with
                        | true =>
                          let r24 : S 24 = true := h
                          let b23 := bDiff hsum 1 23 24 r1 r24
                          let b6 := bDiff hsum 18 6 24 r18 r24
                          let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 hr b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
                          let b27 := bDiff hsum 1 27 28 r1 r28
                          let b14 := bHalf hsum 14 28 r28
                          let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15)
                          False.elim (cAP hap 9 13 hd13 b9 b22 b6 b19 b3 b16 b0 b13 b26 b10 b23 b7 b20 b4)
                        | false =>
                          let b24 : S 24 = false := h
                          let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 12 hd12 b20 b3 b15 hr b10 b22 b5 b17 b0 b12 b24 b7 b19 b2)
                          let b28 := bSum hsum 1 27 28 r1 r27
                          let b6 := bDiff hsum 21 6 27 r21 r27
                          let b23 := bDiff hsum 27 23 21 r27 r21
                          let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 hr b12 b16 b20 b24 b28 b3 b7 b11 b15 b19 b23)
                          let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 10 hd10 b2 b12 b22 b3 b13 b23 b4 hr b24 b5 b15 b25 b6 b16)
                          False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
                      | false =>
                        let b18 : S 18 = false := h
                        let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 b22 b2 b11 b20 b0 b9 b18 hr b7 b16 b25 b5)
                        let b28 := bSum hsum 1 27 28 r1 r27
                        let b26 := bDiff hsum 1 26 27 r1 r27
                        let b6 := bDiff hsum 21 6 27 r21 r27
                        let b3 := bDiff hsum 27 3 1 r27 r1
                        let b23 := bDiff hsum 27 23 21 r27 r21
                        let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 9 hd9 b17 b26 b6 b15 hr b4 b13 b22 b2 b11 b20 b0 b9 b18)
                        let b12 := bHalf hsum 12 24 r24
                        let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 8 hd8 b9 b17 b25 b4 b12 b20 b28 b7 b15 b23 b2 hr b18 b26)
                        let b14 := bDiff hsum 10 14 24 r10 r24
                        let b8 := bSum hsum 10 27 8 r10 r27
                        False.elim (cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 b12)
                | false =>
                  let b21 : S 21 = false := h
                  match h : S 23 with
                  | true =>
                    let r23 : S 23 = true := h
                    let b24 := bSum hsum 1 23 24 r1 r23
                    let b22 := bDiff hsum 1 22 23 r1 r23
                    let b26 := bHalf hsum 26 23 r23
                    match h : S 10 with
                    | true =>
                      let r10 : S 10 = true := h
                      let b20 := bSum hsum 10 10 20 r10 r10
                      let b4 := bSum hsum 10 23 4 r10 r23
                      let b16 := bDiff hsum 23 16 10 r23 r10
                      match h : S 6 with
                      | true =>
                        let r6 : S 6 = true := h
                        let b12 := bSum hsum 6 6 12 r6 r6
                        let b3 := bHalf hsum 3 6 r6
                        let b25 := bDiff hsum 10 25 6 r10 r6
                        let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b0 b12 b24 b7 b19 b2 hr b26 b9 b21 b4 b16)
                        let b8 := bDiff hsum 6 8 14 r6 r14
                        let b28 := bSum hsum 14 14 28 r14 r14
                        False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b0 b4 b8 b12 b16 b20 b24 b28)
                      | false =>
                        let b6 : S 6 = false := h
                        let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 9 hd9 hr b17 b26 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9)
                        let b18 := bSum hsum 8 10 18 r8 r10
                        let b27 := bDiff hsum 10 27 8 r10 r8
                        let b14 := bDiff hsum 23 14 8 r23 r8
                        let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 9 hd9 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7 b16 hr b5)
                        let b12 := bDiff hsum 25 12 8 r25 r8
                        let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 7 hd7 b0 b7 b14 b21 hr b6 b13 b20 b27 b5 b12 b19 b26 b4)
                        let b3 := bDiff hsum 25 3 28 r25 r28
                        False.elim (cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7)
                    | false =>
                      let b10 : S 10 = false := h
                      match h : S 12 with
                      | true =>
                        let r12 : S 12 = true := h
                        let b6 := bHalf hsum 6 12 r12
                        let b18 := bDiff hsum 12 18 1 r12 r1
                        match h : S 4 with
                        | true =>
                          let r4 : S 4 = true := h
                          let b3 := bDiff hsum 1 3 4 r1 r4
                          let b8 := bSum hsum 4 4 8 r4 r4
                          let b16 := bSum hsum 4 12 16 r4 r12
                          let b27 := bSum hsum 4 23 27 r4 r23
                          False.elim (cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19)
                        | false =>
                          let b4 : S 4 = false := h
                          let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 9 hd9 b17 b26 b6 b15 b24 b4 b13 b22 b2 b11 hr b0 b9 b18)
                          let b3 := bSum hsum 12 20 3 r12 r20
                          let b8 := bDiff hsum 12 8 20 r12 r20
                          let b14 := bSum hsum 20 23 14 r20 r23
                          let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 8 hd8 b2 b10 b18 b26 b5 b13 b21 b0 b8 hr b24 b3 b11 b19)
                          let b28 := bSum hsum 12 16 28 r12 r16
                          let b25 := bDiff hsum 16 25 12 r16 r12
                          False.elim (cAP hap 10 9 hd9 b10 b19 b28 b8 b17 b26 b6 b15 b24 b4 b13 b22 b2 b11)
                      | false =>
                        let b12 : S 12 = false := h
                        let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 12 hd12 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 hr b26 b9 b21)
                        let b28 := bSum hsum 14 14 28 r14 r14
                        let b16 := bDiff hsum 14 16 1 r14 r1
                        let b8 := bSum hsum 14 23 8 r14 r23
                        let b20 := bDiff hsum 23 20 14 r23 r14
                        match h : S 4 with
                        | true =>
                          let r4 : S 4 = true := h
                          let b3 := bDiff hsum 1 3 4 r1 r4
                          let b18 := bSum hsum 4 14 18 r4 r14
                          let b27 := bSum hsum 4 23 27 r4 r23
                          let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 hr b11 b16 b21 b26 b2 b7 b12 b17 b22 b27 b3 b8 b13)
                          False.elim (cAP hap 11 5 hd5 b11 b16 b21 b26 b2 b7 b12 b17 b22 b27 b3 b8 b13 b18)
                        | false =>
                          let b4 : S 4 = false := h
                          let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 hr b0 b4 b8 b12 b16 b20 b24 b28)
                          let b27 := bHalf hsum 27 25 r25
                          let b18 := bDiff hsum 25 18 14 r25 r14
                          let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 5 hd5 b11 b16 b21 b26 b2 b7 b12 b17 b22 b27 hr b8 b13 b18)
                          let b6 := bSum hsum 3 3 6 r3 r3
                          False.elim (cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7)
                  | false =>
                    let b23 : S 23 = false := h
                    match h : S 25 with
                    | true =>
                      let r25 : S 25 = true := h
                      let b26 := bSum hsum 1 25 26 r1 r25
                      let b24 := bDiff hsum 1 24 25 r1 r25
                      let b27 := bHalf hsum 27 25 r25
                      match h : S 8 with
                      | true =>
                        let r8 : S 8 = true := h
                        let b16 := bSum hsum 8 8 16 r8 r8
                        let b4 := bHalf hsum 4 8 r8
                        let b22 := bDiff hsum 8 22 1 r8 r1
                        let b12 := bDiff hsum 25 12 8 r25 r8
                        let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b0 b12 b24 b7 b19 b2 hr b26 b9 b21 b4 b16)
                        let b6 := bDiff hsum 8 6 14 r8 r14
                        let b28 := bSum hsum 14 14 28 r14 r14
                        let b10 := bSum hsum 14 25 10 r14 r25
                        let b18 := bDiff hsum 25 18 14 r25 r14
                        let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 6 hd6 hr b9 b15 b21 b27 b4 b10 b16 b22 b28 b5 b11 b17 b23)
                        False.elim (cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b5 b11 b17 b23 b0 b6 b12 b18 b24)
                      | false =>
                        let b8 : S 8 = false := h
                        match h : S 10 with
                        | true =>
                          let r10 : S 10 = true := h
                          let b20 := bSum hsum 10 10 20 r10 r10
                          let b6 := bSum hsum 10 25 6 r10 r25
                          let b14 := bDiff hsum 25 14 10 r25 r10
                          match h : S 3 with
                          | true =>
                            let r3 : S 3 = true := h
                            let b4 := bSum hsum 1 3 4 r1 r3
                            let b16 := bHalf hsum 16 3 r3
                            let b28 := bSum hsum 3 25 28 r3 r25
                            let b22 := bDiff hsum 3 22 25 r3 r25
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 7 hd7 b0 b7 b14 b21 b28 b6 b13 b20 b27 b5 hr b19 b26 b4)
                            let b18 := bDiff hsum 12 18 1 r12 r1
                            False.elim (cAP hap 6 9 hd9 b6 b15 b24 b4 b13 b22 b2 b11 b20 b0 b9 b18 b27 b7)
                          | false =>
                            let b3 : S 3 = false := h
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9 hr)
                            let b22 := bSum hsum 10 12 22 r10 r12
                            let b18 := bDiff hsum 12 18 1 r12 r1
                            let b16 := bDiff hsum 25 16 12 r25 r12
                            let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 3 hd3 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 b6 b9)
                            False.elim (cAP hap 5 8 hd8 b5 b13 b21 b0 b8 b16 b24 b3 b11 b19 b27 b6 b14 b22)
                        | false =>
                          let b10 : S 10 = false := h
                          match h : S 16 with
                          | true =>
                            let r16 : S 16 = true := h
                            let b3 := bSum hsum 16 16 3 r16 r16
                            let b14 := bDiff hsum 16 14 1 r16 r1
                            let b12 := bSum hsum 16 25 12 r16 r25
                            let b20 := bDiff hsum 25 20 16 r25 r16
                            let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 hr b9 b12)
                            let b22 := bSum hsum 6 16 22 r6 r16
                            False.elim (cAP hap 3 12 hd12 b3 b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                          | false =>
                            let b16 : S 16 = false := h
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b2 b10 hr b26 b5 b13 b21 b0 b8 b16 b24)
                            let b12 := bDiff hsum 18 12 1 r18 r1
                            let b14 := bSum hsum 18 25 14 r18 r25
                            let b22 := bDiff hsum 25 22 18 r25 r18
                            let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 hr b15 b27 b10 b22 b5 b17 b0 b12 b24 b7 b19 b2 b14)
                            let b4 := bSum hsum 1 3 4 r1 r3
                            let b6 := bSum hsum 3 3 6 r3 r3
                            let b28 := bSum hsum 3 25 28 r3 r25
                            False.elim (cAP hap 4 1 hd1 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17)
                    | false =>
                      let b25 : S 25 = false := h
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 2 hd2 b5 b7 b9 b11 b13 b15 b17 b19 b21 b23 b25 hr b0 b2)
                      let b28 := bSum hsum 1 27 28 r1 r27
                      let b26 := bDiff hsum 1 26 27 r1 r27
                      let b3 := bDiff hsum 27 3 1 r27 r1
                      match h : S 8 with
                      | true =>
                        let r8 : S 8 = true := h
                        let b16 := bSum hsum 8 8 16 r8 r8
                        let b4 := bHalf hsum 4 8 r8
                        let b22 := bDiff hsum 8 22 1 r8 r1
                        let b6 := bSum hsum 8 27 6 r8 r27
                        let b10 := bDiff hsum 27 10 8 r27 r8
                        let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 hr b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
                        let b20 := bSum hsum 8 12 20 r8 r12
                        let b24 := bSum hsum 12 12 24 r12 r12
                        let b18 := bDiff hsum 12 18 1 r12 r1
                        let b14 := bDiff hsum 27 14 12 r27 r12
                        False.elim (cAP hap 13 1 hd1 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26)
                      | false =>
                        let b8 : S 8 = false := h
                        match h : S 14 with
                        | true =>
                          let r14 : S 14 = true := h
                          let b16 := bDiff hsum 14 16 1 r14 r1
                          let b12 := bSum hsum 14 27 12 r14 r27
                          match h : S 10 with
                          | true =>
                            let r10 : S 10 = true := h
                            let b20 := bSum hsum 10 10 20 r10 r10
                            let b24 := bSum hsum 10 14 24 r10 r14
                            let b4 := bDiff hsum 10 4 14 r10 r14
                            False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b3 b7 b11 b15 b19 b23)
                          | false =>
                            let b10 : S 10 = false := h
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 8 hd8 b28 b7 b15 b23 b2 b10 hr b26 b5 b13 b21 b0 b8 b16)
                            let b4 := bDiff hsum 14 4 18 r14 r18
                            let b20 := bDiff hsum 27 20 18 r27 r18
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 hr b28 b3 b7 b11 b15 b19 b23)
                            let b6 := bDiff hsum 18 6 24 r18 r24
                            let b22 := bSum hsum 24 27 22 r24 r27
                            False.elim (cAP hap 2 13 hd13 b2 b15 b28 b12 b25 b9 b22 b6 b19 b3 b16 b0 b13 b26)
                        | false =>
                          let b14 : S 14 = false := h
                          match h : S 20 with
                          | true =>
                            let r20 : S 20 = true := h
                            let b10 := bHalf hsum 10 20 r20
                            let b18 := bSum hsum 20 27 18 r20 r27
                            let b22 := bDiff hsum 27 22 20 r27 r20
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 hr b19 b22 b25 b28 b2 b5 b8 b11 b14 b17)
                            let b4 := bDiff hsum 16 4 20 r16 r20
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b4 b9 b14 b19 hr b0 b5 b10)
                            let b12 := bHalf hsum 12 24 r24
                            let b6 := bDiff hsum 24 6 1 r24 r1
                            False.elim (cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
                          | false =>
                            let b20 : S 20 = false := h
                            let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 3 hd3 b19 hr b25 b28 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0)
                            let b24 := bDiff hsum 27 24 22 r27 r22
                            let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 3 hd3 b25 b28 b2 b5 b8 b11 b14 b17 b20 b23 b26 b0 b3 hr)
                            let b12 := bSum hsum 6 6 12 r6 r6
                            let b16 := bDiff hsum 6 16 22 r6 r22
                            let b4 := bSum hsum 6 27 4 r6 r27
                            False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b3 b7 b11 b15 b19 b23)

end SchurVDW.Period29Tree
