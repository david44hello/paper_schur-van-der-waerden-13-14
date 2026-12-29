-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Exhaustive classification tree modulo 41 (length 15)
-/

@[expose] public section

namespace SchurVDW.Period41Tree

def mkSet (l : List (Fin 41)) : Fin 41 → Bool := fun x => x ∈ l

def sol_0 : Fin 41 → Bool := mkSet [1, 4, 10, 16, 18, 23, 25, 31, 37, 40]

abbrev isSol (S : Fin 41 → Bool) : Prop := S = sol_0

private theorem bSum {S : Fin 41 → Bool}
    (hsum : ∀ x y : Fin 41, S x = true → S y = true → S (x + y) = false)
    (x y z : Fin 41) (hx : S x = true) (hy : S y = true) (hxy : x + y = z := by rfl) :
    S z = false :=
  hxy ▸ hsum x y hx hy

private theorem cSum {S : Fin 41 → Bool}
    (hsum : ∀ x y : Fin 41, S x = true → S y = true → S (x + y) = false)
    (x y z : Fin 41) (hx : S x = true) (hy : S y = true) (hz : S z = true)
    (hxy : x + y = z := by rfl) : False := by
  have h1 := hsum x y hx hy
  rw [hxy, hz] at h1
  exact Bool.noConfusion h1

private theorem bDiff {S : Fin 41 → Bool}
    (hsum : ∀ x y : Fin 41, S x = true → S y = true → S (x + y) = false)
    (x y z : Fin 41) (hx : S x = true) (hz : S z = true) (hxy : x + y = z := by rfl) :
    S y = false := by
  cases hy : S y
  · rfl
  · exfalso
    have h1 := hsum x y hx hy
    rw [hxy, hz] at h1
    exact Bool.noConfusion h1

private theorem bHalf {S : Fin 41 → Bool}
    (hsum : ∀ x y : Fin 41, S x = true → S y = true → S (x + y) = false)
    (x z : Fin 41) (hz : S z = true) (hxx : x + x = z := by rfl) :
    S x = false := by
  cases hx : S x
  · rfl
  · exfalso
    have h1 := hsum x x hx hx
    rw [hxx, hz] at h1
    exact Bool.noConfusion h1

private theorem cAP {S : Fin 41 → Bool}
    (hap : ∀ a d : Fin 41, d ≠ 0 → ∃ j : Fin 15, S (a + ⟨j.1, by omega⟩ * d) = true)
    (a d : Fin 41) (hd : d ≠ 0)
    (h0 : S (a + 0 * d) = false) (h1 : S (a + 1 * d) = false) (h2 : S (a + 2 * d) = false) (h3 : S (a + 3 * d) = false) (h4 : S (a + 4 * d) = false) (h5 : S (a + 5 * d) = false) (h6 : S (a + 6 * d) = false) (h7 : S (a + 7 * d) = false) (h8 : S (a + 8 * d) = false) (h9 : S (a + 9 * d) = false) (h10 : S (a + 10 * d) = false) (h11 : S (a + 11 * d) = false) (h12 : S (a + 12 * d) = false) (h13 : S (a + 13 * d) = false) (h14 : S (a + 14 * d) = false) : False := by
  obtain ⟨j, hj⟩ := hap a d hd
  fin_cases j <;> simp_all

private theorem eq_of_all {S T : Fin 41 → Bool}
    (h0 : S 0 = T 0) (h1 : S 1 = T 1) (h2 : S 2 = T 2) (h3 : S 3 = T 3) (h4 : S 4 = T 4) (h5 : S 5 = T 5) (h6 : S 6 = T 6) (h7 : S 7 = T 7) (h8 : S 8 = T 8) (h9 : S 9 = T 9) (h10 : S 10 = T 10) (h11 : S 11 = T 11) (h12 : S 12 = T 12) (h13 : S 13 = T 13) (h14 : S 14 = T 14) (h15 : S 15 = T 15) (h16 : S 16 = T 16) (h17 : S 17 = T 17) (h18 : S 18 = T 18) (h19 : S 19 = T 19) (h20 : S 20 = T 20) (h21 : S 21 = T 21) (h22 : S 22 = T 22) (h23 : S 23 = T 23) (h24 : S 24 = T 24) (h25 : S 25 = T 25) (h26 : S 26 = T 26) (h27 : S 27 = T 27) (h28 : S 28 = T 28) (h29 : S 29 = T 29) (h30 : S 30 = T 30) (h31 : S 31 = T 31) (h32 : S 32 = T 32) (h33 : S 33 = T 33) (h34 : S 34 = T 34) (h35 : S 35 = T 35) (h36 : S 36 = T 36) (h37 : S 37 = T 37) (h38 : S 38 = T 38) (h39 : S 39 = T 39) (h40 : S 40 = T 40) : S = T := by
  funext x; fin_cases x <;> assumption

private theorem hd1 : (1 : Fin 41) ≠ 0 := by decide
private theorem hd2 : (2 : Fin 41) ≠ 0 := by decide
private theorem hd3 : (3 : Fin 41) ≠ 0 := by decide
private theorem hd4 : (4 : Fin 41) ≠ 0 := by decide
private theorem hd5 : (5 : Fin 41) ≠ 0 := by decide
private theorem hd6 : (6 : Fin 41) ≠ 0 := by decide
private theorem hd7 : (7 : Fin 41) ≠ 0 := by decide
private theorem hd8 : (8 : Fin 41) ≠ 0 := by decide
private theorem hd9 : (9 : Fin 41) ≠ 0 := by decide
private theorem hd10 : (10 : Fin 41) ≠ 0 := by decide
private theorem hd11 : (11 : Fin 41) ≠ 0 := by decide
private theorem hd12 : (12 : Fin 41) ≠ 0 := by decide
private theorem hd13 : (13 : Fin 41) ≠ 0 := by decide
private theorem hd14 : (14 : Fin 41) ≠ 0 := by decide
private theorem hd15 : (15 : Fin 41) ≠ 0 := by decide
private theorem hd16 : (16 : Fin 41) ≠ 0 := by decide
private theorem hd17 : (17 : Fin 41) ≠ 0 := by decide
private theorem hd18 : (18 : Fin 41) ≠ 0 := by decide
private theorem hd19 : (19 : Fin 41) ≠ 0 := by decide
private theorem hd20 : (20 : Fin 41) ≠ 0 := by decide

theorem classify_mod41 {S : Fin 41 → Bool}
    (h1 : S 1 = true)
    (hsum : ∀ x y : Fin 41, S x = true → S y = true → S (x + y) = false)
    (hap : ∀ a d : Fin 41, d ≠ 0 → ∃ j : Fin 15, S (a + ⟨j.1, by omega⟩ * d) = true) :
    isSol S :=
  let r1 : S 1 = true := h1
  let b0 : S 0 = false := by
    cases h0 : S 0
    · rfl
    · exact False.elim (cSum hsum 0 0 0 h0 h0 h0)
  let b2 := bSum hsum 1 1 2 r1 r1
  let b21 := bHalf hsum 21 1 r1
  match h : S 15 with
  | true =>
    let r15 : S 15 = true := h
    let b16 := bSum hsum 1 15 16 r1 r15
    let b14 := bDiff hsum 1 14 15 r1 r15
    let b30 := bSum hsum 15 15 30 r15 r15
    let b28 := bHalf hsum 28 15 r15
    let b27 := bDiff hsum 15 27 1 r15 r1
    match h : S 5 with
    | true =>
      let r5 : S 5 = true := h
      let b6 := bSum hsum 1 5 6 r1 r5
      let b4 := bDiff hsum 1 4 5 r1 r5
      let b10 := bSum hsum 5 5 10 r5 r5
      let b23 := bHalf hsum 23 5 r5
      let b37 := bDiff hsum 5 37 1 r5 r1
      let b20 := bSum hsum 5 15 20 r5 r15
      let b31 := bDiff hsum 15 31 5 r15 r5
      match h : S 8 with
      | true =>
        let r8 : S 8 = true := h
        let b9 := bSum hsum 1 8 9 r1 r8
        let b7 := bDiff hsum 1 7 8 r1 r8
        let b13 := bSum hsum 5 8 13 r5 r8
        let b3 := bDiff hsum 5 3 8 r5 r8
        let b34 := bDiff hsum 8 34 1 r8 r1
        let b38 := bDiff hsum 8 38 5 r8 r5
        match h : S 17 with
        | true =>
          let r17 : S 17 = true := h
          let b18 := bSum hsum 1 17 18 r1 r17
          let b22 := bSum hsum 5 17 22 r5 r17
          let b12 := bDiff hsum 5 12 17 r5 r17
          let b25 := bSum hsum 8 17 25 r8 r17
          let b32 := bSum hsum 15 17 32 r15 r17
          let b29 := bHalf hsum 29 17 r17
          let b39 := bDiff hsum 17 39 15 r17 r15
          let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 hr b20 b29 b38 b6)
          let b19 := bSum hsum 8 11 19 r8 r11
          let b26 := bHalf hsum 26 11 r11
          let b35 := bDiff hsum 11 35 5 r11 r5
          let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 18 1 hd1 b18 b19 b20 b21 b22 b23 hr b25 b26 b27 b28 b29 b30 b31 b32)
          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6)
          False.elim (cAP hap 19 4 hd4 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30 b34)
        | false =>
          let b17 : S 17 = false := h
          let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 17 hd17 b4 b21 b38 b14 b31 b7 hr b0 b17 b34 b10 b27 b3 b20 b37)
          let b25 := bSum hsum 1 24 25 r1 r24
          let b29 := bSum hsum 5 24 29 r5 r24
          let b19 := bDiff hsum 5 19 24 r5 r24
          let b32 := bSum hsum 8 24 32 r8 r24
          let b39 := bSum hsum 15 24 39 r15 r24
          let b12 := bHalf hsum 12 24 r24
          let b18 := bDiff hsum 24 18 1 r24 r1
          let b22 := bDiff hsum 24 22 5 r24 r5
          let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 hr b20 b29 b38 b6)
          let b26 := bHalf hsum 26 11 r11
          let b35 := bDiff hsum 11 35 5 r11 r5
          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 2 hd2 b17 b19 b21 b23 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4)
          False.elim (cAP hap 19 4 hd4 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30 b34)
      | false =>
        let b8 : S 8 = false := h
        match h : S 12 with
        | true =>
          let r12 : S 12 = true := h
          let b13 := bSum hsum 1 12 13 r1 r12
          let b11 := bDiff hsum 1 11 12 r1 r12
          let b17 := bSum hsum 5 12 17 r5 r12
          let b7 := bDiff hsum 5 7 12 r5 r12
          let b24 := bSum hsum 12 12 24 r12 r12
          let b34 := bDiff hsum 12 34 5 r12 r5
          let b3 := bDiff hsum 12 3 15 r12 r15
          let b38 := bDiff hsum 15 38 12 r15 r12
          False.elim (cAP hap 4 17 hd17 b4 b21 b38 b14 b31 b7 b24 b0 b17 b34 b10 b27 b3 b20 b37)
        | false =>
          let b12 : S 12 = false := h
          match h : S 18 with
          | true =>
            let r18 : S 18 = true := h
            let b19 := bSum hsum 1 18 19 r1 r18
            let b17 := bDiff hsum 1 17 18 r1 r18
            let b13 := bDiff hsum 5 13 18 r5 r18
            let b33 := bSum hsum 15 18 33 r15 r18
            let b3 := bDiff hsum 15 3 18 r15 r18
            let b36 := bSum hsum 18 18 36 r18 r18
            let b9 := bHalf hsum 9 18 r18
            let b24 := bDiff hsum 18 24 1 r18 r1
            let b38 := bDiff hsum 18 38 15 r18 r15
            let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 7 hd7 hr b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4)
            let b34 := bSum hsum 5 29 34 r5 r29
            let b11 := bDiff hsum 18 11 29 r18 r29
            let b35 := bHalf hsum 35 29 r29
            False.elim (cAP hap 36 7 hd7 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11)
          | false =>
            let b18 : S 18 = false := h
            match h : S 22 with
            | true =>
              let r22 : S 22 = true := h
              let b17 := bDiff hsum 5 17 22 r5 r22
              let b7 := bDiff hsum 15 7 22 r15 r22
              let b3 := bSum hsum 22 22 3 r22 r22
              let b11 := bHalf hsum 11 22 r22
              let b24 := bDiff hsum 22 24 5 r22 r5
              let b34 := bDiff hsum 22 34 15 r22 r15
              let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 17 hd17 b4 b21 hr b14 b31 b7 b24 b0 b17 b34 b10 b27 b3 b20 b37)
              let b39 := bSum hsum 1 38 39 r1 r38
              let b33 := bDiff hsum 5 33 38 r5 r38
              let b19 := bSum hsum 22 38 19 r22 r38
              let b35 := bSum hsum 38 38 35 r38 r38
              let b25 := bDiff hsum 38 25 22 r38 r22
              let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 2 hd2 b17 b19 b21 b23 b25 b27 hr b31 b33 b35 b37 b39 b0 b2 b4)
              let b13 := bDiff hsum 29 13 1 r29 r1
              let b26 := bSum hsum 29 38 26 r29 r38
              let b9 := bDiff hsum 29 9 38 r29 r38
              let b32 := bDiff hsum 38 32 29 r38 r29
              False.elim (cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18)
            | false =>
              let b22 : S 22 = false := h
              match h : S 24 with
              | true =>
                let r24 : S 24 = true := h
                let b25 := bSum hsum 1 24 25 r1 r24
                let b29 := bSum hsum 5 24 29 r5 r24
                let b19 := bDiff hsum 5 19 24 r5 r24
                let b39 := bSum hsum 15 24 39 r15 r24
                let b9 := bDiff hsum 15 9 24 r15 r24
                let b7 := bSum hsum 24 24 7 r24 r24
                let b32 := bDiff hsum 24 32 15 r24 r15
                let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 hr b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
                let b36 := bSum hsum 1 35 36 r1 r35
                let b34 := bDiff hsum 1 34 35 r1 r35
                let b40 := bSum hsum 5 35 40 r5 r35
                let b11 := bDiff hsum 24 11 35 r24 r35
                let b38 := bHalf hsum 38 35 r35
                let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 hr b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 10 hd10 b0 b10 b20 b30 b40 b9 b19 b29 b39 b8 b18 b28 b38 b7 hr)
                False.elim (cAP hap 11 10 hd10 b11 b21 b31 b0 b10 b20 b30 b40 b9 b19 b29 b39 b8 b18 b28)
              | false =>
                let b24 : S 24 = false := h
                let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 hr b28)
                let b25 := bDiff hsum 1 25 26 r1 r26
                let b11 := bDiff hsum 15 11 26 r15 r26
                let b13 := bHalf hsum 13 26 r26
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 2 hd2 b37 hr b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24)
                let b40 := bSum hsum 1 39 40 r1 r39
                let b38 := bDiff hsum 1 38 39 r1 r39
                let b3 := bSum hsum 5 39 3 r5 r39
                let b34 := bDiff hsum 5 34 39 r5 r39
                let b7 := bDiff hsum 39 7 5 r39 r5
                let b17 := bDiff hsum 39 17 15 r39 r15
                let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 hr b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                let b33 := bDiff hsum 9 33 1 r9 r1
                let b35 := bSum hsum 9 26 35 r9 r26
                let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 4 hd4 b13 b17 b21 b25 hr b33 b37 b0 b4 b8 b12 b16 b20 b24 b28)
                let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 hr)
                False.elim (cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40 b16 b33)
    | false =>
      let b5 : S 5 = false := h
      match h : S 8 with
      | true =>
        let r8 : S 8 = true := h
        let b9 := bSum hsum 1 8 9 r1 r8
        let b7 := bDiff hsum 1 7 8 r1 r8
        let b4 := bHalf hsum 4 8 r8
        let b34 := bDiff hsum 8 34 1 r8 r1
        let b23 := bSum hsum 8 15 23 r8 r15
        match h : S 18 with
        | true =>
          let r18 : S 18 = true := h
          let b19 := bSum hsum 1 18 19 r1 r18
          let b17 := bDiff hsum 1 17 18 r1 r18
          let b26 := bSum hsum 8 18 26 r8 r18
          let b10 := bDiff hsum 8 10 18 r8 r18
          let b33 := bSum hsum 15 18 33 r15 r18
          let b3 := bDiff hsum 15 3 18 r15 r18
          let b36 := bSum hsum 18 18 36 r18 r18
          let b24 := bDiff hsum 18 24 1 r18 r1
          let b31 := bDiff hsum 18 31 8 r18 r8
          let b38 := bDiff hsum 18 38 15 r18 r15
          let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 12 hd12 b0 hr b24 b36 b7 b19 b31 b2 b14 b26 b38 b9 b21 b33 b4)
          let b13 := bSum hsum 1 12 13 r1 r12
          let b11 := bDiff hsum 1 11 12 r1 r12
          let b20 := bSum hsum 8 12 20 r8 r12
          let b6 := bHalf hsum 6 12 r12
          let b37 := bDiff hsum 12 37 8 r12 r8
          let b35 := bDiff hsum 18 35 12 r18 r12
          let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 7 hd7 b19 b26 b33 hr b6 b13 b20 b27 b34 b0 b7 b14 b21 b28 b35)
          let b39 := bDiff hsum 1 39 40 r1 r40
          let b32 := bDiff hsum 8 32 40 r8 r40
          let b25 := bDiff hsum 15 25 40 r15 r40
          let b22 := bDiff hsum 18 22 40 r18 r40
          let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 1 hd1 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 hr b30 b31 b32 b33)
          False.elim (cAP hap 36 7 hd7 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11)
        | false =>
          let b18 : S 18 = false := h
          match h : S 25 with
          | true =>
            let r25 : S 25 = true := h
            let b26 := bSum hsum 1 25 26 r1 r25
            let b24 := bDiff hsum 1 24 25 r1 r25
            let b33 := bSum hsum 8 25 33 r8 r25
            let b17 := bDiff hsum 8 17 25 r8 r25
            let b40 := bSum hsum 15 25 40 r15 r25
            let b10 := bDiff hsum 15 10 25 r15 r25
            let b31 := bDiff hsum 25 31 15 r25 r15
            match h : S 11 with
            | true =>
              let r11 : S 11 = true := h
              let b12 := bSum hsum 1 11 12 r1 r11
              let b19 := bSum hsum 8 11 19 r8 r11
              let b3 := bDiff hsum 8 3 11 r8 r11
              let b22 := bSum hsum 11 11 22 r11 r11
              let b38 := bDiff hsum 11 38 8 r11 r8
              let b36 := bSum hsum 11 25 36 r11 r25
              let b37 := bDiff hsum 15 37 11 r15 r11
              let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 7 hd7 b22 hr b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38)
              let b13 := bSum hsum 25 29 13 r25 r29
              let b35 := bHalf hsum 35 29 r29
              let b20 := bDiff hsum 29 20 8 r29 r8
              let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 2 hd2 b10 b12 b14 b16 b18 b20 b22 b24 b26 b28 b30 hr b34 b36 b38)
              let b6 := bSum hsum 15 32 6 r15 r32
              let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 4 hd4 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18 b22 b26 b30 b34)
              False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
            | false =>
              let b11 : S 11 = false := h
              match h : S 22 with
              | true =>
                let r22 : S 22 = true := h
                let b37 := bSum hsum 15 22 37 r15 r22
                let b3 := bSum hsum 22 22 3 r22 r22
                let b20 := bDiff hsum 22 20 1 r22 r1
                let b6 := bSum hsum 22 25 6 r22 r25
                let b38 := bDiff hsum 25 38 22 r25 r22
                False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
              | false =>
                let b22 : S 22 = false := h
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 6 hd6 b21 b27 b33 hr b4 b10 b16 b22 b28 b34 b40 b5 b11 b17 b23)
                let b38 := bDiff hsum 1 38 39 r1 r39
                let b6 := bSum hsum 8 39 6 r8 r39
                let b13 := bSum hsum 15 39 13 r15 r39
                let b37 := bSum hsum 39 39 37 r39 r39
                let b3 := bDiff hsum 39 3 1 r39 r1
                False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
          | false =>
            let b25 : S 25 = false := h
            match h : S 32 with
            | true =>
              let r32 : S 32 = true := h
              let b33 := bSum hsum 1 32 33 r1 r32
              let b31 := bDiff hsum 1 31 32 r1 r32
              let b40 := bSum hsum 8 32 40 r8 r32
              let b24 := bDiff hsum 8 24 32 r8 r32
              let b6 := bSum hsum 15 32 6 r15 r32
              let b17 := bDiff hsum 15 17 32 r15 r32
              let b10 := bDiff hsum 32 10 1 r32 r1
              match h : S 11 with
              | true =>
                let r11 : S 11 = true := h
                let b12 := bSum hsum 1 11 12 r1 r11
                let b19 := bSum hsum 8 11 19 r8 r11
                let b3 := bDiff hsum 8 3 11 r8 r11
                let b22 := bSum hsum 11 11 22 r11 r11
                let b26 := bHalf hsum 26 11 r11
                let b38 := bDiff hsum 11 38 8 r11 r8
                let b37 := bDiff hsum 15 37 11 r15 r11
                let b20 := bDiff hsum 32 20 11 r32 r11
                let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 1 hd1 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 hr b30)
                let b35 := bHalf hsum 35 29 r29
                let b13 := bDiff hsum 29 13 1 r29 r1
                False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
              | false =>
                let b11 : S 11 = false := h
                match h : S 22 with
                | true =>
                  let r22 : S 22 = true := h
                  let b37 := bSum hsum 15 22 37 r15 r22
                  let b3 := bSum hsum 22 22 3 r22 r22
                  let b20 := bDiff hsum 22 20 1 r22 r1
                  let b13 := bSum hsum 22 32 13 r22 r32
                  let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 hr b4 b11 b18)
                  let b39 := bSum hsum 1 38 39 r1 r38
                  let b12 := bSum hsum 15 38 12 r15 r38
                  let b19 := bSum hsum 22 38 19 r22 r38
                  let b29 := bSum hsum 32 38 29 r32 r38
                  let b35 := bSum hsum 38 38 35 r38 r38
                  False.elim (cAP hap 17 2 hd2 b17 b19 b21 b23 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4)
                | false =>
                  let b22 : S 22 = false := h
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 6 hd6 b21 b27 b33 hr b4 b10 b16 b22 b28 b34 b40 b5 b11 b17 b23)
                  let b38 := bDiff hsum 1 38 39 r1 r39
                  let b13 := bSum hsum 15 39 13 r15 r39
                  let b37 := bSum hsum 39 39 37 r39 r39
                  let b3 := bDiff hsum 39 3 1 r39 r1
                  let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 hr b22 b25 b28 b31 b34 b37 b40 b2 b5)
                  let b20 := bSum hsum 1 19 20 r1 r19
                  False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
            | false =>
              let b32 : S 32 = false := h
              let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
              let b40 := bSum hsum 1 39 40 r1 r39
              let b38 := bDiff hsum 1 38 39 r1 r39
              let b6 := bSum hsum 8 39 6 r8 r39
              let b31 := bDiff hsum 8 31 39 r8 r39
              let b13 := bSum hsum 15 39 13 r15 r39
              let b24 := bDiff hsum 15 24 39 r15 r39
              let b37 := bSum hsum 39 39 37 r39 r39
              let b3 := bDiff hsum 39 3 1 r39 r1
              let b10 := bDiff hsum 39 10 8 r39 r8
              let b17 := bDiff hsum 39 17 15 r39 r15
              let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 hr b18)
              let b12 := bSum hsum 1 11 12 r1 r11
              let b19 := bSum hsum 8 11 19 r8 r11
              let b22 := bSum hsum 11 11 22 r11 r11
              let b26 := bHalf hsum 26 11 r11
              False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
      | false =>
        let b8 : S 8 = false := h
        match h : S 10 with
        | true =>
          let r10 : S 10 = true := h
          let b11 := bSum hsum 1 10 11 r1 r10
          let b9 := bDiff hsum 1 9 10 r1 r10
          let b20 := bSum hsum 10 10 20 r10 r10
          let b32 := bDiff hsum 10 32 1 r10 r1
          let b25 := bSum hsum 10 15 25 r10 r15
          let b36 := bDiff hsum 15 36 10 r15 r10
          match h : S 3 with
          | true =>
            let r3 : S 3 = true := h
            let b4 := bSum hsum 1 3 4 r1 r3
            let b6 := bSum hsum 3 3 6 r3 r3
            let b22 := bHalf hsum 22 3 r3
            let b39 := bDiff hsum 3 39 1 r3 r1
            let b13 := bSum hsum 3 10 13 r3 r10
            let b7 := bDiff hsum 3 7 10 r3 r10
            let b18 := bSum hsum 3 15 18 r3 r15
            let b12 := bDiff hsum 3 12 15 r3 r15
            let b34 := bDiff hsum 10 34 3 r10 r3
            let b29 := bDiff hsum 15 29 3 r15 r3
            let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 hr b39 b14 b30 b5 b21)
            let b24 := bSum hsum 1 23 24 r1 r23
            let b26 := bSum hsum 3 23 26 r3 r23
            let b33 := bSum hsum 10 23 33 r10 r23
            let b38 := bSum hsum 15 23 38 r15 r23
            let b19 := bDiff hsum 23 19 1 r23 r1
            let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 2 hd2 b12 b14 b16 b18 b20 b22 b24 b26 b28 b30 b32 b34 b36 b38 hr)
            let b37 := bDiff hsum 3 37 40 r3 r40
            let b17 := bDiff hsum 23 17 40 r23 r40
            False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
          | false =>
            let b3 : S 3 = false := h
            match h : S 19 with
            | true =>
              let r19 : S 19 = true := h
              let b18 := bDiff hsum 1 18 19 r1 r19
              let b29 := bSum hsum 10 19 29 r10 r19
              let b34 := bSum hsum 15 19 34 r15 r19
              let b4 := bDiff hsum 15 4 19 r15 r19
              let b38 := bSum hsum 19 19 38 r19 r19
              let b23 := bDiff hsum 19 23 1 r19 r1
              let b37 := bDiff hsum 19 37 15 r19 r15
              let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 16 hd16 b4 b20 b36 b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 hr b23)
              let b6 := bDiff hsum 1 6 7 r1 r7
              let b24 := bHalf hsum 24 7 r7
              let b35 := bDiff hsum 7 35 1 r7 r1
              let b17 := bSum hsum 7 10 17 r7 r10
              let b22 := bSum hsum 7 15 22 r7 r15
              let b26 := bSum hsum 7 19 26 r7 r19
              let b12 := bDiff hsum 7 12 19 r7 r19
              let b33 := bDiff hsum 15 33 7 r15 r7
              let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 1 hd1 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 hr b32 b33 b34)
              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 2 hd2 b12 b14 b16 b18 b20 b22 b24 b26 b28 b30 b32 b34 b36 b38 hr)
              let b39 := bDiff hsum 1 39 40 r1 r40
              False.elim (cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3)
            | false =>
              let b19 : S 19 = false := h
              match h : S 22 with
              | true =>
                let r22 : S 22 = true := h
                let b23 := bSum hsum 1 22 23 r1 r22
                let b12 := bDiff hsum 10 12 22 r10 r22
                let b37 := bSum hsum 15 22 37 r15 r22
                let b7 := bDiff hsum 15 7 22 r15 r22
                let b29 := bDiff hsum 22 29 10 r22 r10
                let b34 := bDiff hsum 22 34 15 r22 r15
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 16 hd16 b0 b16 b32 b7 b23 hr b14 b30 b5 b21 b37 b12 b28 b3 b19)
                let b40 := bSum hsum 1 39 40 r1 r39
                let b38 := bDiff hsum 1 38 39 r1 r39
                let b13 := bSum hsum 15 39 13 r15 r39
                let b24 := bDiff hsum 15 24 39 r15 r39
                let b17 := bDiff hsum 22 17 39 r22 r39
                let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 4 hd4 b37 b0 hr b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11)
                let b6 := bDiff hsum 4 6 10 r4 r10
                let b26 := bSum hsum 4 22 26 r4 r22
                let b18 := bDiff hsum 4 18 22 r4 r22
                let b35 := bDiff hsum 4 35 39 r4 r39
                False.elim (cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3)
              | false =>
                let b22 : S 22 = false := h
                match h : S 33 with
                | true =>
                  let r33 : S 33 = true := h
                  let b34 := bSum hsum 1 33 34 r1 r33
                  let b23 := bDiff hsum 10 23 33 r10 r33
                  let b7 := bSum hsum 15 33 7 r15 r33
                  let b18 := bDiff hsum 15 18 33 r15 r33
                  let b37 := bHalf hsum 37 33 r33
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                  let b40 := bSum hsum 1 39 40 r1 r39
                  let b38 := bDiff hsum 1 38 39 r1 r39
                  let b29 := bDiff hsum 10 29 39 r10 r39
                  let b13 := bSum hsum 15 39 13 r15 r39
                  let b24 := bDiff hsum 15 24 39 r15 r39
                  let b31 := bSum hsum 33 39 31 r33 r39
                  let b6 := bDiff hsum 33 6 39 r33 r39
                  let b12 := bDiff hsum 39 12 10 r39 r10
                  let b17 := bDiff hsum 39 17 15 r39 r15
                  let b35 := bDiff hsum 39 35 33 r39 r33
                  let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 1 hd1 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 hr b27 b28 b29 b30)
                  False.elim (cAP hap 13 3 hd3 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11 b14)
                | false =>
                  let b33 : S 33 = false := h
                  let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 hr b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                  let b39 := bSum hsum 1 38 39 r1 r38
                  let b37 := bDiff hsum 1 37 38 r1 r38
                  let b7 := bSum hsum 10 38 7 r10 r38
                  let b12 := bSum hsum 15 38 12 r15 r38
                  let b23 := bDiff hsum 15 23 38 r15 r38
                  let b35 := bSum hsum 38 38 35 r38 r38
                  let b4 := bDiff hsum 38 4 1 r38 r1
                  let b13 := bDiff hsum 38 13 10 r38 r10
                  let b18 := bDiff hsum 38 18 15 r38 r15
                  let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 8 hd8 b5 b13 b21 hr b37 b4 b12 b20 b28 b36 b3 b11 b19 b27 b35)
                  let b17 := bSum hsum 29 29 17 r29 r29
                  let b26 := bSum hsum 29 38 26 r29 r38
                  let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 b25 hr b2 b11)
                  let b24 := bDiff hsum 10 24 34 r10 r34
                  let b31 := bSum hsum 34 38 31 r34 r38
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 33 4 hd4 b33 b37 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7)
                  let b6 := bDiff hsum 34 6 40 r34 r40
                  False.elim (cAP hap 19 9 hd9 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13 b22)
        | false =>
          let b10 : S 10 = false := h
          match h : S 13 with
          | true =>
            let r13 : S 13 = true := h
            let b12 := bDiff hsum 1 12 13 r1 r13
            let b26 := bSum hsum 13 13 26 r13 r13
            let b29 := bDiff hsum 13 29 1 r13 r1
            let b39 := bDiff hsum 15 39 13 r15 r13
            match h : S 4 with
            | true =>
              let r4 : S 4 = true := h
              let b3 := bDiff hsum 1 3 4 r1 r4
              let b38 := bDiff hsum 4 38 1 r4 r1
              let b17 := bSum hsum 4 13 17 r4 r13
              let b9 := bDiff hsum 4 9 13 r4 r13
              let b19 := bSum hsum 4 15 19 r4 r15
              let b11 := bDiff hsum 4 11 15 r4 r15
              let b32 := bDiff hsum 13 32 4 r13 r4
              match h : S 20 with
              | true =>
                let r20 : S 20 = true := h
                let b24 := bSum hsum 4 20 24 r4 r20
                let b33 := bSum hsum 13 20 33 r13 r20
                let b7 := bDiff hsum 13 7 20 r13 r20
                let b35 := bSum hsum 15 20 35 r15 r20
                let b40 := bSum hsum 20 20 40 r20 r20
                let b22 := bDiff hsum 20 22 1 r20 r1
                let b25 := bDiff hsum 20 25 4 r20 r4
                let b34 := bDiff hsum 20 34 13 r20 r13
                let b36 := bDiff hsum 20 36 15 r20 r15
                False.elim (cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11)
              | false =>
                let b20 : S 20 = false := h
                match h : S 23 with
                | true =>
                  let r23 : S 23 = true := h
                  let b24 := bSum hsum 1 23 24 r1 r23
                  let b22 := bDiff hsum 1 22 23 r1 r23
                  let b36 := bSum hsum 13 23 36 r13 r23
                  let b31 := bDiff hsum 23 31 13 r23 r13
                  let b33 := bDiff hsum 23 33 15 r23 r15
                  let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 hr b36)
                  let b40 := bSum hsum 15 25 40 r15 r25
                  let b7 := bSum hsum 23 25 7 r23 r25
                  let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 10 hd10 b0 b10 b20 b30 b40 b9 b19 b29 b39 b8 hr b28 b38 b7 b17)
                  let b34 := bDiff hsum 25 34 18 r25 r18
                  let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 11 hd11 b24 hr b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14)
                  False.elim (cAP hap 5 12 hd12 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2 b14 b26 b38 b9)
                | false =>
                  let b23 : S 23 = false := h
                  let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32 hr b38 b0 b3)
                  let b36 := bSum hsum 1 35 36 r1 r35
                  let b34 := bDiff hsum 1 34 35 r1 r35
                  let b31 := bDiff hsum 4 31 35 r4 r35
                  let b7 := bSum hsum 13 35 7 r13 r35
                  let b22 := bDiff hsum 13 22 35 r13 r35
                  let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 hr b36 b7 b19 b31 b2 b14 b26 b38 b9)
                  let b25 := bSum hsum 1 24 25 r1 r24
                  let b37 := bSum hsum 13 24 37 r13 r24
                  let b18 := bDiff hsum 24 18 1 r24 r1
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 3 hd3 b16 b19 b22 b25 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17)
                  let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 hr)
                  let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
                  False.elim (cAP hap 0 16 hd16 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21 b37 b12 b28 b3 b19)
            | false =>
              let b4 : S 4 = false := h
              match h : S 6 with
              | true =>
                let r6 : S 6 = true := h
                let b7 := bSum hsum 1 6 7 r1 r6
                let b3 := bHalf hsum 3 6 r6
                let b36 := bDiff hsum 6 36 1 r6 r1
                let b19 := bSum hsum 6 13 19 r6 r13
                let b9 := bDiff hsum 6 9 15 r6 r15
                let b34 := bDiff hsum 13 34 6 r13 r6
                let b32 := bDiff hsum 15 32 6 r15 r6
                match h : S 23 with
                | true =>
                  let r23 : S 23 = true := h
                  let b24 := bSum hsum 1 23 24 r1 r23
                  let b22 := bDiff hsum 1 22 23 r1 r23
                  let b17 := bDiff hsum 6 17 23 r6 r23
                  let b38 := bSum hsum 15 23 38 r15 r23
                  let b31 := bDiff hsum 23 31 13 r23 r13
                  let b33 := bDiff hsum 23 33 15 r23 r15
                  False.elim (cAP hap 0 12 hd12 b0 b12 b24 b36 b7 b19 b31 b2 b14 b26 b38 b9 b21 b33 b4)
                | false =>
                  let b23 : S 23 = false := h
                  let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 16 hd16 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21 hr b12 b28 b3 b19)
                  let b38 := bSum hsum 1 37 38 r1 r37
                  let b31 := bDiff hsum 6 31 37 r6 r37
                  let b24 := bDiff hsum 13 24 37 r13 r37
                  let b11 := bSum hsum 15 37 11 r15 r37
                  let b22 := bDiff hsum 15 22 37 r15 r37
                  let b33 := bSum hsum 37 37 33 r37 r37
                  let b17 := bDiff hsum 37 17 13 r37 r13
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 6 hd6 b21 b27 b33 b39 b4 b10 b16 b22 b28 b34 hr b5 b11 b17 b23)
                  let b25 := bDiff hsum 15 25 40 r15 r40
                  let b20 := bHalf hsum 20 40 r40
                  let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 1 hd1 b16 b17 hr b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30)
                  False.elim (cAP hap 19 1 hd1 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33)
              | false =>
                let b6 : S 6 = false := h
                match h : S 18 with
                | true =>
                  let r18 : S 18 = true := h
                  let b19 := bSum hsum 1 18 19 r1 r18
                  let b17 := bDiff hsum 1 17 18 r1 r18
                  let b31 := bSum hsum 13 18 31 r13 r18
                  let b33 := bSum hsum 15 18 33 r15 r18
                  let b3 := bDiff hsum 15 3 18 r15 r18
                  let b36 := bSum hsum 18 18 36 r18 r18
                  let b9 := bHalf hsum 9 18 r18
                  let b24 := bDiff hsum 18 24 1 r18 r1
                  let b38 := bDiff hsum 18 38 15 r18 r15
                  let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 12 hd12 b0 b12 b24 b36 hr b19 b31 b2 b14 b26 b38 b9 b21 b33 b4)
                  let b35 := bDiff hsum 7 35 1 r7 r1
                  let b20 := bSum hsum 7 13 20 r7 r13
                  let b22 := bSum hsum 7 15 22 r7 r15
                  let b25 := bSum hsum 7 18 25 r7 r18
                  let b11 := bDiff hsum 7 11 18 r7 r18
                  let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 2 hd2 b25 b27 b29 b31 b33 b35 hr b39 b0 b2 b4 b6 b8 b10 b12)
                  False.elim (cAP hap 0 11 hd11 b0 b11 b22 b33 b3 b14 b25 b36 b6 b17 b28 b39 b9 b20 b31)
                | false =>
                  let b18 : S 18 = false := h
                  match h : S 20 with
                  | true =>
                    let r20 : S 20 = true := h
                    let b19 := bDiff hsum 1 19 20 r1 r20
                    let b33 := bSum hsum 13 20 33 r13 r20
                    let b7 := bDiff hsum 13 7 20 r13 r20
                    let b35 := bSum hsum 15 20 35 r15 r20
                    let b40 := bSum hsum 20 20 40 r20 r20
                    let b22 := bDiff hsum 20 22 1 r20 r1
                    let b34 := bDiff hsum 20 34 13 r20 r13
                    let b36 := bDiff hsum 20 36 15 r20 r15
                    match h : S 31 with
                    | true =>
                      let r31 : S 31 = true := h
                      let b32 := bSum hsum 1 31 32 r1 r31
                      let b3 := bSum hsum 13 31 3 r13 r31
                      let b11 := bDiff hsum 20 11 31 r20 r31
                      let b23 := bDiff hsum 31 23 13 r31 r13
                      let b25 := bDiff hsum 31 25 15 r31 r15
                      let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b34 b40 b5 b11 hr b23 b29 b35 b0 b6)
                      let b37 := bDiff hsum 17 37 13 r17 r13
                      let b38 := bDiff hsum 20 38 17 r20 r17
                      False.elim (cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                    | false =>
                      let b31 : S 31 = false := h
                      let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 b29 b31 b33 b35 hr b39 b0 b2 b4 b6 b8 b10 b12 b14)
                      let b38 := bSum hsum 1 37 38 r1 r37
                      let b9 := bSum hsum 13 37 9 r13 r37
                      let b24 := bDiff hsum 13 24 37 r13 r37
                      let b11 := bSum hsum 15 37 11 r15 r37
                      let b17 := bDiff hsum 20 17 37 r20 r37
                      let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 4 hd4 b19 hr b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30 b34)
                      let b3 := bDiff hsum 20 3 23 r20 r23
                      let b32 := bHalf hsum 32 23 r23
                      let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 7 hd7 b3 b10 b17 b24 b31 b38 b4 b11 b18 hr b32 b39 b5 b12 b19)
                      False.elim (cAP hap 24 11 hd11 b24 b35 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14)
                  | false =>
                    let b20 : S 20 = false := h
                    match h : S 22 with
                    | true =>
                      let r22 : S 22 = true := h
                      let b23 := bSum hsum 1 22 23 r1 r22
                      let b35 := bSum hsum 13 22 35 r13 r22
                      let b9 := bDiff hsum 13 9 22 r13 r22
                      let b37 := bSum hsum 15 22 37 r15 r22
                      let b7 := bDiff hsum 15 7 22 r15 r22
                      let b3 := bSum hsum 22 22 3 r22 r22
                      let b11 := bHalf hsum 11 22 r22
                      let b32 := bDiff hsum 22 32 13 r22 r13
                      let b34 := bDiff hsum 22 34 15 r22 r15
                      let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 33 2 hd2 hr b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20)
                      let b25 := bSum hsum 33 33 25 r33 r33
                      let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 hr b6)
                      let b19 := bSum hsum 22 38 19 r22 r38
                      let b36 := bDiff hsum 38 36 33 r38 r33
                      False.elim (cAP hap 4 8 hd8 b4 b12 b20 b28 b36 b3 b11 b19 b27 b35 b2 b10 b18 b26 b34)
                    | false =>
                      let b22 : S 22 = false := h
                      let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26 b28)
                      let b25 := bSum hsum 1 24 25 r1 r24
                      let b23 := bDiff hsum 1 23 24 r1 r24
                      let b37 := bSum hsum 13 24 37 r13 r24
                      let b11 := bDiff hsum 13 11 24 r13 r24
                      let b9 := bDiff hsum 15 9 24 r15 r24
                      let b7 := bSum hsum 24 24 7 r24 r24
                      let b32 := bDiff hsum 24 32 15 r24 r15
                      let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 hr b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
                      let b36 := bSum hsum 1 35 36 r1 r35
                      let b34 := bDiff hsum 1 34 35 r1 r35
                      let b38 := bHalf hsum 38 35 r35
                      let b19 := bDiff hsum 35 19 13 r35 r13
                      let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 hr b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                      let b31 := bDiff hsum 13 31 3 r13 r3
                      let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 10 hd10 b9 b19 b29 b39 b8 b18 b28 b38 b7 hr b27 b37 b6 b16 b26)
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 10 hd10 b11 b21 b31 b0 b10 b20 b30 hr b9 b19 b29 b39 b8 b18 b28)
                      False.elim (cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
          | false =>
            let b13 : S 13 = false := h
            match h : S 19 with
            | true =>
              let r19 : S 19 = true := h
              let b20 := bSum hsum 1 19 20 r1 r19
              let b18 := bDiff hsum 1 18 19 r1 r19
              let b34 := bSum hsum 15 19 34 r15 r19
              let b4 := bDiff hsum 15 4 19 r15 r19
              let b38 := bSum hsum 19 19 38 r19 r19
              let b23 := bDiff hsum 19 23 1 r19 r1
              let b37 := bDiff hsum 19 37 15 r19 r15
              match h : S 6 with
              | true =>
                let r6 : S 6 = true := h
                let b7 := bSum hsum 1 6 7 r1 r6
                let b12 := bSum hsum 6 6 12 r6 r6
                let b3 := bHalf hsum 3 6 r6
                let b36 := bDiff hsum 6 36 1 r6 r1
                let b9 := bDiff hsum 6 9 15 r6 r15
                let b25 := bSum hsum 6 19 25 r6 r19
                let b32 := bDiff hsum 15 32 6 r15 r6
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                let b40 := bSum hsum 1 39 40 r1 r39
                let b33 := bDiff hsum 6 33 39 r6 r39
                let b24 := bDiff hsum 15 24 39 r15 r39
                let b17 := bSum hsum 19 39 17 r19 r39
                let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 hr b33 b37 b0 b4 b8 b12 b16 b20)
                let b35 := bSum hsum 6 29 35 r6 r29
                let b31 := bDiff hsum 29 31 19 r29 r19
                False.elim (cAP hap 33 4 hd4 b33 b37 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7)
              | false =>
                let b6 : S 6 = false := h
                match h : S 12 with
                | true =>
                  let r12 : S 12 = true := h
                  let b11 := bDiff hsum 1 11 12 r1 r12
                  let b24 := bSum hsum 12 12 24 r12 r12
                  let b3 := bDiff hsum 12 3 15 r12 r15
                  let b31 := bSum hsum 12 19 31 r12 r19
                  let b7 := bDiff hsum 12 7 19 r12 r19
                  let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 17 hd17 b4 b21 b38 b14 b31 b7 b24 b0 hr b34 b10 b27 b3 b20 b37)
                  let b29 := bSum hsum 12 17 29 r12 r17
                  let b32 := bSum hsum 15 17 32 r15 r17
                  let b25 := bDiff hsum 17 25 1 r17 r1
                  let b36 := bDiff hsum 17 36 12 r17 r12
                  let b39 := bDiff hsum 17 39 15 r17 r15
                  let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 hr b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                  let b33 := bDiff hsum 9 33 1 r9 r1
                  let b26 := bSum hsum 9 17 26 r9 r17
                  let b35 := bDiff hsum 15 35 9 r15 r9
                  let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 1 hd1 b20 b21 hr b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34)
                  False.elim (cAP hap 23 1 hd1 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37)
                | false =>
                  let b12 : S 12 = false := h
                  match h : S 22 with
                  | true =>
                    let r22 : S 22 = true := h
                    let b7 := bDiff hsum 15 7 22 r15 r22
                    let b3 := bDiff hsum 19 3 22 r19 r22
                    let b11 := bHalf hsum 11 22 r22
                    match h : S 33 with
                    | true =>
                      let r33 : S 33 = true := h
                      let b32 := bDiff hsum 1 32 33 r1 r33
                      let b25 := bSum hsum 33 33 25 r33 r33
                      let b9 := bDiff hsum 33 9 1 r33 r1
                      let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                      let b40 := bSum hsum 1 39 40 r1 r39
                      let b24 := bDiff hsum 15 24 39 r15 r39
                      let b17 := bSum hsum 19 39 17 r19 r39
                      let b31 := bSum hsum 33 39 31 r33 r39
                      let b35 := bDiff hsum 39 35 33 r39 r33
                      let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 3 hd3 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11 b14 b17 b20 b23 hr)
                      let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 4 hd4 b37 b0 b4 b8 b12 b16 b20 b24 b28 b32 hr b40 b3 b7 b11)
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 6 hd6 b28 b34 b40 b5 b11 b17 b23 hr b35 b0 b6 b12 b18 b24 b30)
                      False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                    | false =>
                      let b33 : S 33 = false := h
                      match h : S 35 with
                      | true =>
                        let r35 : S 35 = true := h
                        let b36 := bSum hsum 1 35 36 r1 r35
                        let b9 := bSum hsum 15 35 9 r15 r35
                        let b29 := bSum hsum 35 35 29 r35 r35
                        let b25 := bDiff hsum 35 25 19 r35 r19
                        let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 hr b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                        let b32 := bSum hsum 15 17 32 r15 r17
                        let b39 := bDiff hsum 17 39 15 r17 r15
                        let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 4 hd4 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20 hr b28 b32 b36)
                        False.elim (cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                      | false =>
                        let b35 : S 35 = false := h
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 33 2 hd2 b33 b35 b37 hr b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b24 := bDiff hsum 15 24 39 r15 r39
                        let b17 := bSum hsum 19 39 17 r19 r39
                        let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 6 hd6 b28 b34 b40 b5 b11 b17 b23 hr b35 b0 b6 b12 b18 b24 b30)
                        let b31 := bDiff hsum 29 31 19 r29 r19
                        let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 hr b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                        let b25 := bHalf hsum 25 9 r9
                        let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 3 hd3 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11 b14 b17 b20 b23 hr)
                        let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 7 hd7 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18 b25 hr)
                        False.elim (cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40 b16 b33)
                  | false =>
                    let b22 : S 22 = false := h
                    match h : S 24 with
                    | true =>
                      let r24 : S 24 = true := h
                      let b25 := bSum hsum 1 24 25 r1 r24
                      let b39 := bSum hsum 15 24 39 r15 r24
                      let b9 := bDiff hsum 15 9 24 r15 r24
                      let b7 := bSum hsum 24 24 7 r24 r24
                      let b32 := bDiff hsum 24 32 15 r24 r15
                      let b36 := bDiff hsum 24 36 19 r24 r19
                      let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 hr b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
                      let b11 := bDiff hsum 24 11 35 r24 r35
                      let b29 := bSum hsum 35 35 29 r35 r35
                      False.elim (cAP hap 6 8 hd8 b6 b14 b22 b30 b38 b5 b13 b21 b29 b37 b4 b12 b20 b28 b36)
                    | false =>
                      let b24 : S 24 = false := h
                      let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 hr b28)
                      let b25 := bDiff hsum 1 25 26 r1 r26
                      let b11 := bDiff hsum 15 11 26 r15 r26
                      let b7 := bDiff hsum 19 7 26 r19 r26
                      let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 2 hd2 b37 hr b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24)
                      let b40 := bSum hsum 1 39 40 r1 r39
                      let b17 := bSum hsum 19 39 17 r19 r39
                      let b3 := bDiff hsum 39 3 1 r39 r1
                      let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 3 hd3 b22 b25 b28 hr b34 b37 b40 b2 b5 b8 b11 b14 b17 b20 b23)
                      let b32 := bSum hsum 1 31 32 r1 r31
                      let b9 := bSum hsum 19 31 9 r19 r31
                      let b36 := bHalf hsum 36 31 r31
                      let b29 := bDiff hsum 31 29 19 r31 r19
                      let b33 := bDiff hsum 39 33 31 r39 r31
                      False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
            | false =>
              let b19 : S 19 = false := h
              match h : S 24 with
              | true =>
                let r24 : S 24 = true := h
                let b25 := bSum hsum 1 24 25 r1 r24
                let b23 := bDiff hsum 1 23 24 r1 r24
                let b39 := bSum hsum 15 24 39 r15 r24
                let b9 := bDiff hsum 15 9 24 r15 r24
                let b7 := bSum hsum 24 24 7 r24 r24
                let b12 := bHalf hsum 12 24 r24
                let b18 := bDiff hsum 24 18 1 r24 r1
                let b32 := bDiff hsum 24 32 15 r24 r15
                let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 hr b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                let b35 := bSum hsum 1 34 35 r1 r34
                let b33 := bDiff hsum 1 33 34 r1 r34
                let b17 := bSum hsum 24 34 17 r24 r34
                let b22 := bDiff hsum 34 22 15 r34 r15
                let b31 := bDiff hsum 34 31 24 r34 r24
                let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 16 hd16 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21 hr b12 b28)
                let b38 := bSum hsum 1 37 38 r1 r37
                let b36 := bDiff hsum 1 36 37 r1 r37
                let b11 := bSum hsum 15 37 11 r15 r37
                let b20 := bSum hsum 24 37 20 r24 r37
                let b3 := bDiff hsum 34 3 37 r34 r37
                False.elim (cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 b32)
              | false =>
                let b24 : S 24 = false := h
                match h : S 32 with
                | true =>
                  let r32 : S 32 = true := h
                  let b33 := bSum hsum 1 32 33 r1 r32
                  let b31 := bDiff hsum 1 31 32 r1 r32
                  let b6 := bSum hsum 15 32 6 r15 r32
                  let b17 := bDiff hsum 15 17 32 r15 r32
                  let b23 := bSum hsum 32 32 23 r32 r32
                  match h : S 11 with
                  | true =>
                    let r11 : S 11 = true := h
                    let b12 := bSum hsum 1 11 12 r1 r11
                    let b22 := bSum hsum 11 11 22 r11 r11
                    let b26 := bHalf hsum 26 11 r11
                    let b4 := bDiff hsum 11 4 15 r11 r15
                    let b37 := bDiff hsum 15 37 11 r15 r11
                    let b20 := bDiff hsum 32 20 11 r32 r11
                    let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 hr b20 b22 b24 b26 b28)
                    let b29 := bSum hsum 11 18 29 r11 r18
                    let b7 := bDiff hsum 11 7 18 r11 r18
                    let b3 := bDiff hsum 15 3 18 r15 r18
                    let b36 := bSum hsum 18 18 36 r18 r18
                    let b9 := bHalf hsum 9 18 r18
                    let b34 := bDiff hsum 18 34 11 r18 r11
                    let b38 := bDiff hsum 18 38 15 r18 r15
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 hr b29 b33 b37 b0 b4 b8 b12 b16 b20)
                    let b40 := bSum hsum 15 25 40 r15 r25
                    False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
                  | false =>
                    let b11 : S 11 = false := h
                    match h : S 22 with
                    | true =>
                      let r22 : S 22 = true := h
                      let b37 := bSum hsum 15 22 37 r15 r22
                      let b7 := bDiff hsum 15 7 22 r15 r22
                      let b3 := bSum hsum 22 22 3 r22 r22
                      let b20 := bDiff hsum 22 20 1 r22 r1
                      let b34 := bDiff hsum 22 34 15 r22 r15
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 hr b16 b33)
                      let b39 := bDiff hsum 1 39 40 r1 r40
                      let b25 := bDiff hsum 15 25 40 r15 r40
                      let b18 := bDiff hsum 22 18 40 r22 r40
                      False.elim (cAP hap 14 17 hd17 b14 b31 b7 b24 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6)
                    | false =>
                      let b22 : S 22 = false := h
                      match h : S 35 with
                      | true =>
                        let r35 : S 35 = true := h
                        let b36 := bSum hsum 1 35 36 r1 r35
                        let b34 := bDiff hsum 1 34 35 r1 r35
                        let b9 := bSum hsum 15 35 9 r15 r35
                        let b20 := bDiff hsum 15 20 35 r15 r35
                        let b26 := bSum hsum 32 35 26 r32 r35
                        let b3 := bDiff hsum 32 3 35 r32 r35
                        let b29 := bSum hsum 35 35 29 r35 r35
                        let b38 := bHalf hsum 38 35 r35
                        let b7 := bDiff hsum 35 7 1 r35 r1
                        let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 7 hd7 b22 b29 b36 b2 b9 b16 b23 b30 hr b3 b10 b17 b24 b31 b38)
                        let b39 := bHalf hsum 39 37 r37
                        let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 5 hd5 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 hr b23 b28 b33 b38)
                        let b12 := bSum hsum 18 35 12 r18 r35
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 7 hd7 b5 b12 b19 b26 b33 hr b6 b13 b20 b27 b34 b0 b7 b14 b21)
                        let b25 := bDiff hsum 15 25 40 r15 r40
                        False.elim (cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                      | false =>
                        let b35 : S 35 = false := h
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 b24 b35 b5 b16 b27 hr b8 b19 b30 b0 b11 b22 b33)
                        let b39 := bSum hsum 1 38 39 r1 r38
                        let b37 := bDiff hsum 1 37 38 r1 r38
                        let b12 := bSum hsum 15 38 12 r15 r38
                        let b29 := bSum hsum 32 38 29 r32 r38
                        let b4 := bDiff hsum 38 4 1 r38 r1
                        let b18 := bDiff hsum 38 18 15 r38 r15
                        let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 2 hd2 b17 b19 b21 b23 hr b27 b29 b31 b33 b35 b37 b39 b0 b2 b4)
                        let b26 := bSum hsum 1 25 26 r1 r25
                        let b40 := bSum hsum 15 25 40 r15 r25
                        let b9 := bSum hsum 25 25 9 r25 r25
                        let b7 := bDiff hsum 25 7 32 r25 r32
                        let b34 := bDiff hsum 32 34 25 r32 r25
                        let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 hr b22 b24 b26 b28)
                        let b36 := bDiff hsum 20 36 15 r20 r15
                        False.elim (cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                | false =>
                  let b32 : S 32 = false := h
                  match h : S 35 with
                  | true =>
                    let r35 : S 35 = true := h
                    let b36 := bSum hsum 1 35 36 r1 r35
                    let b34 := bDiff hsum 1 34 35 r1 r35
                    let b9 := bSum hsum 15 35 9 r15 r35
                    let b20 := bDiff hsum 15 20 35 r15 r35
                    let b29 := bSum hsum 35 35 29 r35 r35
                    let b38 := bHalf hsum 38 35 r35
                    let b7 := bDiff hsum 35 7 1 r35 r1
                    match h : S 12 with
                    | true =>
                      let r12 : S 12 = true := h
                      let b11 := bDiff hsum 1 11 12 r1 r12
                      let b6 := bHalf hsum 6 12 r12
                      let b3 := bDiff hsum 12 3 15 r12 r15
                      let b23 := bDiff hsum 12 23 35 r12 r35
                      let b18 := bDiff hsum 35 18 12 r35 r12
                      match h : S 33 with
                      | true =>
                        let r33 : S 33 = true := h
                        let b4 := bSum hsum 12 33 4 r12 r33
                        let b25 := bSum hsum 33 33 25 r33 r33
                        let b37 := bHalf hsum 37 33 r33
                        let b39 := bDiff hsum 35 39 33 r35 r33
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 40 5 hd5 hr b4 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28)
                        False.elim (cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                      | false =>
                        let b33 : S 33 = false := h
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 5 hd5 b9 b14 b19 b24 b29 b34 hr b3 b8 b13 b18 b23 b28 b33 b38)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b4 := bDiff hsum 35 4 39 r35 r39
                        let b37 := bSum hsum 39 39 37 r39 r39
                        let b17 := bDiff hsum 39 17 15 r39 r15
                        let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 hr b38 b4 b11 b18)
                        let b22 := bDiff hsum 31 22 12 r31 r12
                        let b25 := bDiff hsum 31 25 15 r31 r15
                        let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 1 hd1 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 hr b27 b28 b29 b30)
                        False.elim (cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                    | false =>
                      let b12 : S 12 = false := h
                      match h : S 18 with
                      | true =>
                        let r18 : S 18 = true := h
                        let b17 := bDiff hsum 1 17 18 r1 r18
                        let b33 := bSum hsum 15 18 33 r15 r18
                        let b3 := bDiff hsum 15 3 18 r15 r18
                        match h : S 26 with
                        | true =>
                          let r26 : S 26 = true := h
                          let b25 := bDiff hsum 1 25 26 r1 r26
                          let b11 := bDiff hsum 15 11 26 r15 r26
                          let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 hr b33 b3 b14 b25 b36)
                          let b23 := bSum hsum 1 22 23 r1 r22
                          let b37 := bSum hsum 15 22 37 r15 r22
                          let b40 := bSum hsum 18 22 40 r18 r22
                          let b4 := bDiff hsum 18 4 22 r18 r22
                          False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                        | false =>
                          let b26 : S 26 = false := h
                          let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 b24 b36 b7 b19 hr b2 b14 b26 b38 b9)
                          let b11 := bDiff hsum 31 11 1 r31 r1
                          let b25 := bDiff hsum 31 25 15 r31 r15
                          let b4 := bDiff hsum 31 4 35 r31 r35
                          let b37 := bDiff hsum 35 37 31 r35 r31
                          False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                      | false =>
                        let b18 : S 18 = false := h
                        match h : S 22 with
                        | true =>
                          let r22 : S 22 = true := h
                          let b23 := bSum hsum 1 22 23 r1 r22
                          let b37 := bSum hsum 15 22 37 r15 r22
                          let b3 := bSum hsum 22 22 3 r22 r22
                          let b11 := bHalf hsum 11 22 r22
                          let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 30 8 hd8 b30 b38 b5 b13 b21 b29 b37 hr b12 b20 b28 b36 b3 b11 b19)
                          let b26 := bSum hsum 4 22 26 r4 r22
                          let b39 := bSum hsum 4 35 39 r4 r35
                          let b31 := bDiff hsum 4 31 35 r4 r35
                          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 5 hd5 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 hr b38)
                          let b25 := bSum hsum 33 33 25 r33 r33
                          False.elim (cAP hap 7 6 hd6 b7 b13 b19 b25 b31 b37 b2 b8 b14 b20 b26 b32 b38 b3 b9)
                        | false =>
                          let b22 : S 22 = false := h
                          let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 2 hd2 b8 b10 b12 b14 b16 b18 b20 b22 b24 hr b28 b30 b32 b34 b36)
                          let b25 := bDiff hsum 1 25 26 r1 r26
                          let b11 := bDiff hsum 15 11 26 r15 r26
                          let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 16 hd16 b13 b29 hr b20 b36 b11 b27 b2 b18 b34 b9 b25 b0 b16 b32)
                          let b3 := bDiff hsum 1 3 4 r1 r4
                          let b39 := bSum hsum 4 35 39 r4 r35
                          let b31 := bDiff hsum 4 31 35 r4 r35
                          let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 hr)
                          let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 10 hd10 b11 b21 b31 b0 b10 b20 b30 hr b9 b19 b29 b39 b8 b18 b28)
                          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
                          let b37 := bSum hsum 4 33 37 r4 r33
                          let b23 := bDiff hsum 33 23 15 r33 r15
                          let r17 : S 17 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 7 hd7 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 hr b24 b31 b38)
                          False.elim (cAP hap 0 16 hd16 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21 b37 b12 b28 b3 b19)
                  | false =>
                    let b35 : S 35 = false := h
                    let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 11 hd11 b10 b21 b32 b2 b13 b24 b35 b5 b16 b27 hr b8 b19 b30 b0)
                    let b39 := bSum hsum 1 38 39 r1 r38
                    let b37 := bDiff hsum 1 37 38 r1 r38
                    let b12 := bSum hsum 15 38 12 r15 r38
                    let b23 := bDiff hsum 15 23 38 r15 r38
                    let b4 := bDiff hsum 38 4 1 r38 r1
                    let b18 := bDiff hsum 38 18 15 r38 r15
                    match h : S 9 with
                    | true =>
                      let r9 : S 9 = true := h
                      let b25 := bHalf hsum 25 9 r9
                      let b33 := bDiff hsum 9 33 1 r9 r1
                      let b6 := bDiff hsum 9 6 15 r9 r15
                      let b29 := bDiff hsum 9 29 38 r9 r38
                      let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 hr b33 b35 b37 b39 b0 b2 b4 b6)
                      let b40 := bSum hsum 9 31 40 r9 r31
                      let b22 := bDiff hsum 9 22 31 r9 r31
                      let b36 := bHalf hsum 36 31 r31
                      let b11 := bDiff hsum 31 11 1 r31 r1
                      let b7 := bDiff hsum 31 7 38 r31 r38
                      let b34 := bDiff hsum 38 34 31 r38 r31
                      let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 33 2 hd2 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 hr)
                      let b17 := bSum hsum 20 38 17 r20 r38
                      False.elim (cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 b6)
                    | false =>
                      let b9 : S 9 = false := h
                      let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 hr b4 b13)
                      let b31 := bSum hsum 36 36 31 r36 r36
                      let b6 := bDiff hsum 36 6 1 r36 r1
                      let b20 := bDiff hsum 36 20 15 r36 r15
                      let b33 := bSum hsum 36 38 33 r36 r38
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 hr b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                      let b3 := bSum hsum 15 29 3 r15 r29
                      let b17 := bSum hsum 29 29 17 r29 r29
                      let b7 := bDiff hsum 29 7 36 r29 r36
                      let b26 := bSum hsum 29 38 26 r29 r38
                      let b34 := bDiff hsum 36 34 29 r36 r29
                      let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 hr b24 b26 b28)
                      let b11 := bHalf hsum 11 22 r22
                      let b25 := bDiff hsum 38 25 22 r38 r22
                      False.elim (cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18)
  | false =>
    let b15 : S 15 = false := h
    match h : S 17 with
    | true =>
      let r17 : S 17 = true := h
      let b18 := bSum hsum 1 17 18 r1 r17
      let b16 := bDiff hsum 1 16 17 r1 r17
      let b34 := bSum hsum 17 17 34 r17 r17
      let b29 := bHalf hsum 29 17 r17
      let b25 := bDiff hsum 17 25 1 r17 r1
      match h : S 6 with
      | true =>
        let r6 : S 6 = true := h
        let b7 := bSum hsum 1 6 7 r1 r6
        let b5 := bDiff hsum 1 5 6 r1 r6
        let b12 := bSum hsum 6 6 12 r6 r6
        let b3 := bHalf hsum 3 6 r6
        let b36 := bDiff hsum 6 36 1 r6 r1
        let b23 := bSum hsum 6 17 23 r6 r17
        let b11 := bDiff hsum 6 11 17 r6 r17
        let b30 := bDiff hsum 17 30 6 r17 r6
        match h : S 20 with
        | true =>
          let r20 : S 20 = true := h
          let b19 := bDiff hsum 1 19 20 r1 r20
          let b26 := bSum hsum 6 20 26 r6 r20
          let b14 := bDiff hsum 6 14 20 r6 r20
          let b37 := bSum hsum 17 20 37 r17 r20
          let b40 := bSum hsum 20 20 40 r20 r20
          let b10 := bHalf hsum 10 20 r20
          let b22 := bDiff hsum 20 22 1 r20 r1
          let b27 := bDiff hsum 20 27 6 r20 r6
          let b38 := bDiff hsum 20 38 17 r20 r17
          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 15 hd15 b10 b25 b40 b14 b29 b3 b18 hr b7 b22 b37 b11 b26 b0 b15)
          let b32 := bDiff hsum 1 32 33 r1 r33
          let b39 := bSum hsum 6 33 39 r6 r33
          let b9 := bSum hsum 17 33 9 r17 r33
          let b13 := bDiff hsum 20 13 33 r20 r33
          let b28 := bDiff hsum 33 28 20 r33 r20
          let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 hr b13)
          let b8 := bSum hsum 4 4 8 r4 r4
          let b24 := bSum hsum 4 20 24 r4 r20
          let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 hr b34 b37 b40 b2 b5 b8)
          let b35 := bSum hsum 4 31 35 r4 r31
          False.elim (cAP hap 7 11 hd11 b7 b18 b29 b40 b10 b21 b32 b2 b13 b24 b35 b5 b16 b27 b38)
        | false =>
          let b20 : S 20 = false := h
          match h : S 26 with
          | true =>
            let r26 : S 26 = true := h
            let b27 := bSum hsum 1 26 27 r1 r26
            let b32 := bSum hsum 6 26 32 r6 r26
            let b9 := bDiff hsum 17 9 26 r17 r26
            let b13 := bHalf hsum 13 26 r26
            let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 16 hd16 hr b20 b36 b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23)
            let b8 := bSum hsum 4 4 8 r4 r4
            let b38 := bDiff hsum 4 38 1 r4 r1
            let b10 := bSum hsum 4 6 10 r4 r6
            let b22 := bDiff hsum 4 22 26 r4 r26
            let b39 := bDiff hsum 6 39 4 r6 r4
            let b28 := bDiff hsum 17 28 4 r17 r4
            let b19 := bDiff hsum 26 19 4 r26 r4
            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 9 hd9 hr b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38)
            let b31 := bDiff hsum 4 31 35 r4 r35
            let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 10 hd10 b11 b21 b31 b0 b10 b20 b30 hr b9 b19 b29 b39 b8 b18 b28)
            let b14 := bDiff hsum 26 14 40 r26 r40
            let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
            let b37 := bSum hsum 4 33 37 r4 r33
            False.elim (cAP hap 0 16 hd16 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21 b37 b12 b28 b3 b19)
          | false =>
            let b26 : S 26 = false := h
            match h : S 35 with
            | true =>
              let r35 : S 35 = true := h
              let b38 := bHalf hsum 38 35 r35
              match h : S 10 with
              | true =>
                let r10 : S 10 = true := h
                let b9 := bDiff hsum 1 9 10 r1 r10
                let b4 := bDiff hsum 6 4 10 r6 r10
                let b32 := bDiff hsum 10 32 1 r10 r1
                let b37 := bDiff hsum 10 37 6 r10 r6
                let b27 := bSum hsum 10 17 27 r10 r17
                False.elim (cAP hap 4 16 hd16 b4 b20 b36 b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23)
              | false =>
                let b10 : S 10 = false := h
                match h : S 28 with
                | true =>
                  let r28 : S 28 = true := h
                  let b27 := bDiff hsum 1 27 28 r1 r28
                  let b22 := bDiff hsum 6 22 28 r6 r28
                  let b4 := bSum hsum 17 28 4 r17 r28
                  let b14 := bHalf hsum 14 28 r28
                  let b19 := bDiff hsum 28 19 6 r28 r6
                  match h : S 8 with
                  | true =>
                    let r8 : S 8 = true := h
                    let b9 := bSum hsum 1 8 9 r1 r8
                    let b39 := bDiff hsum 8 39 6 r8 r6
                    let b32 := bDiff hsum 17 32 8 r17 r8
                    let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 6 hd6 b14 b20 b26 b32 b38 b3 b9 b15 b21 b27 hr b39 b4 b10 b16)
                    let b37 := bHalf hsum 37 33 r33
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 hr b10 b21 b32 b2)
                    False.elim (cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                  | false =>
                    let b8 : S 8 = false := h
                    let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
                    let b32 := bDiff hsum 1 32 33 r1 r33
                    let b39 := bSum hsum 6 33 39 r6 r33
                    let b9 := bSum hsum 17 33 9 r17 r33
                    let b37 := bHalf hsum 37 33 r33
                    let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 6 hd6 b19 b25 hr b37 b2 b8 b14 b20 b26 b32 b38 b3 b9 b15 b21)
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 hr b10 b21 b32 b2)
                    False.elim (cAP hap 7 15 hd15 b7 b22 b37 b11 b26 b0 b15 b30 b4 b19 b34 b8 b23 b38 b12)
                | false =>
                  let b28 : S 28 = false := h
                  let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 18 hd18 b12 b30 b7 b25 b2 b20 b38 b15 hr b10 b28 b5 b23 b0 b18)
                  let b32 := bDiff hsum 1 32 33 r1 r33
                  let b39 := bSum hsum 6 33 39 r6 r33
                  let b27 := bDiff hsum 6 27 33 r6 r33
                  let b9 := bSum hsum 17 33 9 r17 r33
                  let b37 := bHalf hsum 37 33 r33
                  let b14 := bDiff hsum 33 14 6 r33 r6
                  let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 16 hd16 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21 b37 b12 b28 b3 hr)
                  let b13 := bDiff hsum 6 13 19 r6 r19
                  False.elim (cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
            | false =>
              let b35 : S 35 = false := h
              let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 9 hd9 b26 b35 b3 b12 b21 b30 hr b7 b16 b25 b34 b2 b11 b20 b29)
              let b40 := bSum hsum 1 39 40 r1 r39
              let b38 := bDiff hsum 1 38 39 r1 r39
              let b4 := bSum hsum 6 39 4 r6 r39
              let b33 := bDiff hsum 6 33 39 r6 r39
              let b22 := bDiff hsum 17 22 39 r17 r39
              let b37 := bSum hsum 39 39 37 r39 r39
              let b8 := bDiff hsum 39 8 6 r39 r6
              let b19 := bDiff hsum 39 19 17 r39 r17
              False.elim (cAP hap 3 15 hd15 b3 b18 b33 b7 b22 b37 b11 b26 b0 b15 b30 b4 b19 b34 b8)
      | false =>
        let b6 : S 6 = false := h
        match h : S 7 with
        | true =>
          let r7 : S 7 = true := h
          let b8 := bSum hsum 1 7 8 r1 r7
          let b14 := bSum hsum 7 7 14 r7 r7
          let b24 := bHalf hsum 24 7 r7
          let b35 := bDiff hsum 7 35 1 r7 r1
          let b10 := bDiff hsum 7 10 17 r7 r17
          let b31 := bDiff hsum 17 31 7 r17 r7
          match h : S 4 with
          | true =>
            let r4 : S 4 = true := h
            let b5 := bSum hsum 1 4 5 r1 r4
            let b3 := bDiff hsum 1 3 4 r1 r4
            let b38 := bDiff hsum 4 38 1 r4 r1
            let b11 := bSum hsum 4 7 11 r4 r7
            let b13 := bDiff hsum 4 13 17 r4 r17
            let b28 := bDiff hsum 17 28 4 r17 r4
            match h : S 27 with
            | true =>
              let r27 : S 27 = true := h
              let b26 := bDiff hsum 1 26 27 r1 r27
              let b23 := bDiff hsum 4 23 27 r4 r27
              let b20 := bDiff hsum 7 20 27 r7 r27
              match h : S 30 with
              | true =>
                let r30 : S 30 = true := h
                let b37 := bSum hsum 7 30 37 r7 r30
                let b19 := bSum hsum 30 30 19 r30 r30
                let b12 := bDiff hsum 30 12 1 r30 r1
                match h : S 22 with
                | true =>
                  let r22 : S 22 = true := h
                  let b39 := bSum hsum 17 22 39 r17 r22
                  let b36 := bDiff hsum 22 36 17 r22 r17
                  let b33 := bDiff hsum 30 33 22 r30 r22
                  let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 5 hd5 hr b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38)
                  False.elim (cAP hap 14 5 hd5 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2)
                | false =>
                  let b22 : S 22 = false := h
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 3 hd3 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 hr b2 b5 b8 b11)
                  let b39 := bDiff hsum 1 39 40 r1 r40
                  let b36 := bDiff hsum 4 36 40 r4 r40
                  let b33 := bDiff hsum 7 33 40 r7 r40
                  let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 5 hd5 hr b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38)
                  False.elim (cAP hap 14 5 hd5 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2)
              | false =>
                let b30 : S 30 = false := h
                let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 hr b0 b5 b10 b15 b20 b25 b30 b35)
                let b37 := bSum hsum 1 36 37 r1 r36
                let b40 := bSum hsum 4 36 40 r4 r36
                let b32 := bDiff hsum 4 32 36 r4 r36
                let b12 := bSum hsum 17 36 12 r17 r36
                let b19 := bDiff hsum 17 19 36 r17 r36
                let b22 := bSum hsum 27 36 22 r27 r36
                let b9 := bDiff hsum 27 9 36 r27 r36
                False.elim (cAP hap 6 2 hd2 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26 b28 b30 b32 b34)
            | false =>
              let b27 : S 27 = false := h
              match h : S 32 with
              | true =>
                let r32 : S 32 = true := h
                let b33 := bSum hsum 1 32 33 r1 r32
                let b36 := bSum hsum 4 32 36 r4 r32
                let b39 := bSum hsum 7 32 39 r7 r32
                let b23 := bSum hsum 32 32 23 r32 r32
                let b26 := bDiff hsum 32 26 17 r32 r17
                let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 5 hd5 b14 hr b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2)
                let b20 := bSum hsum 1 19 20 r1 r19
                let b12 := bDiff hsum 7 12 19 r7 r19
                let b30 := bHalf hsum 30 19 r19
                let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 3 hd3 b35 b38 b0 b3 b6 hr b12 b15 b18 b21 b24 b27 b30 b33 b36)
                let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 4 hd4 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 hr b26 b30 b34 b38)
                False.elim (cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
              | false =>
                let b32 : S 32 = false := h
                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 18 11 hd11 b18 b29 hr b10 b21 b32 b2 b13 b24 b35 b5 b16 b27 b38 b8)
                let b39 := bDiff hsum 1 39 40 r1 r40
                let b36 := bDiff hsum 4 36 40 r4 r40
                let b33 := bDiff hsum 7 33 40 r7 r40
                let b23 := bDiff hsum 17 23 40 r17 r40
                let b20 := bHalf hsum 20 40 r40
                let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 5 hd5 b14 hr b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2)
                let b26 := bSum hsum 7 19 26 r7 r19
                let b12 := bDiff hsum 7 12 19 r7 r19
                let b30 := bHalf hsum 30 19 r19
                let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 1 hd1 b20 b21 hr b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34)
                let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 1 hd1 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 hr)
                let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 hr b12 b15 b18 b21)
                False.elim (cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
          | false =>
            let b4 : S 4 = false := h
            match h : S 12 with
            | true =>
              let r12 : S 12 = true := h
              let b13 := bSum hsum 1 12 13 r1 r12
              let b11 := bDiff hsum 1 11 12 r1 r12
              let b19 := bSum hsum 7 12 19 r7 r12
              let b5 := bDiff hsum 7 5 12 r7 r12
              let b30 := bDiff hsum 12 30 1 r12 r1
              let b36 := bDiff hsum 12 36 7 r12 r7
              match h : S 20 with
              | true =>
                let r20 : S 20 = true := h
                let b27 := bSum hsum 7 20 27 r7 r20
                let b32 := bSum hsum 12 20 32 r12 r20
                let b37 := bSum hsum 17 20 37 r17 r20
                let b3 := bDiff hsum 17 3 20 r17 r20
                let b40 := bSum hsum 20 20 40 r20 r20
                let b22 := bDiff hsum 20 22 1 r20 r1
                let b28 := bDiff hsum 20 28 7 r20 r7
                let b33 := bDiff hsum 20 33 12 r20 r12
                let b38 := bDiff hsum 20 38 17 r20 r17
                let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 1 hd1 b24 b25 hr b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38)
                let b9 := bDiff hsum 17 9 26 r17 r26
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 1 hd1 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 hr b40 b0)
                False.elim (cAP hap 10 3 hd3 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11)
              | false =>
                let b20 : S 20 = false := h
                let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 hr b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                let b27 := bSum hsum 1 26 27 r1 r26
                let b33 := bSum hsum 7 26 33 r7 r26
                let b38 := bSum hsum 12 26 38 r12 r26
                let b9 := bDiff hsum 17 9 26 r17 r26
                let b22 := bDiff hsum 26 22 7 r26 r7
                let b32 := bDiff hsum 26 32 17 r26 r17
                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 hr b4 b9 b14 b19 b24 b29)
                let b39 := bDiff hsum 1 39 40 r1 r40
                let b28 := bDiff hsum 12 28 40 r12 r40
                let b23 := bDiff hsum 17 23 40 r17 r40
                let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 b33 b35 hr b39 b0 b2 b4 b6)
                let b3 := bSum hsum 7 37 3 r7 r37
                False.elim (cAP hap 4 5 hd5 b4 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33)
            | false =>
              let b12 : S 12 = false := h
              match h : S 33 with
              | true =>
                let r33 : S 33 = true := h
                let b32 := bDiff hsum 1 32 33 r1 r33
                let b40 := bSum hsum 7 33 40 r7 r33
                let b26 := bDiff hsum 7 26 33 r7 r33
                let b9 := bSum hsum 17 33 9 r17 r33
                let b37 := bHalf hsum 37 33 r33
                match h : S 5 with
                | true =>
                  let r5 : S 5 = true := h
                  let b23 := bHalf hsum 23 5 r5
                  let b22 := bSum hsum 5 17 22 r5 r17
                  let b38 := bSum hsum 5 33 38 r5 r33
                  let b28 := bDiff hsum 5 28 33 r5 r33
                  let b39 := bDiff hsum 7 39 5 r7 r5
                  let b13 := bDiff hsum 33 13 5 r33 r5
                  let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 hr b22 b24 b26 b28)
                  let b19 := bDiff hsum 1 19 20 r1 r20
                  let b27 := bSum hsum 7 20 27 r7 r20
                  let b3 := bDiff hsum 17 3 20 r17 r20
                  False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                | false =>
                  let b5 : S 5 = false := h
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 19 hd19 b5 b24 b2 b21 b40 b18 b37 b15 b34 b12 b31 b9 hr b6 b25)
                  let b27 := bDiff hsum 1 27 28 r1 r28
                  let b11 := bDiff hsum 17 11 28 r17 r28
                  let b20 := bDiff hsum 28 20 7 r28 r7
                  let b30 := bDiff hsum 28 30 17 r28 r17
                  let b36 := bDiff hsum 33 36 28 r33 r28
                  let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 b40 b4 b9 b14 hr b24 b29)
                  let b38 := bSum hsum 19 19 38 r19 r19
                  let b23 := bDiff hsum 19 23 1 r19 r1
                  let b39 := bDiff hsum 19 39 17 r19 r17
                  let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 hr)
                  let b3 := bDiff hsum 19 3 22 r19 r22
                  False.elim (cAP hap 20 3 hd3 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
              | false =>
                let b33 : S 33 = false := h
                match h : S 37 with
                | true =>
                  let r37 : S 37 = true := h
                  let b38 := bSum hsum 1 37 38 r1 r37
                  let b36 := bDiff hsum 1 36 37 r1 r37
                  let b3 := bSum hsum 7 37 3 r7 r37
                  let b30 := bDiff hsum 7 30 37 r7 r37
                  let b13 := bSum hsum 17 37 13 r17 r37
                  let b20 := bDiff hsum 17 20 37 r17 r37
                  let b39 := bHalf hsum 39 37 r37
                  let b5 := bDiff hsum 37 5 1 r37 r1
                  let b11 := bDiff hsum 37 11 7 r37 r7
                  let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 hr b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                  let b27 := bSum hsum 1 26 27 r1 r26
                  let b19 := bDiff hsum 7 19 26 r7 r26
                  let b9 := bDiff hsum 17 9 26 r17 r26
                  let b22 := bDiff hsum 26 22 7 r26 r7
                  let b32 := bDiff hsum 26 32 17 r26 r17
                  False.elim (cAP hap 29 3 hd3 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30)
                | false =>
                  let b37 : S 37 = false := h
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 2 hd2 b29 b31 b33 b35 b37 hr b0 b2 b4 b6 b8 b10 b12 b14 b16)
                  let b40 := bSum hsum 1 39 40 r1 r39
                  let b38 := bDiff hsum 1 38 39 r1 r39
                  let b5 := bSum hsum 7 39 5 r7 r39
                  let b32 := bDiff hsum 7 32 39 r7 r39
                  let b22 := bDiff hsum 17 22 39 r17 r39
                  let b3 := bDiff hsum 39 3 1 r39 r1
                  let b9 := bDiff hsum 39 9 7 r39 r7
                  let b19 := bDiff hsum 39 19 17 r39 r17
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 b31 b9 hr b6 b25 b3 b22)
                  let b27 := bDiff hsum 1 27 28 r1 r28
                  let b11 := bDiff hsum 17 11 28 r17 r28
                  let b20 := bDiff hsum 28 20 7 r28 r7
                  let b30 := bDiff hsum 28 30 17 r28 r17
                  let b26 := bSum hsum 28 39 26 r28 r39
                  let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 hr b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
                  let b36 := bDiff hsum 28 36 23 r28 r23
                  False.elim (cAP hap 26 3 hd3 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27)
        | false =>
          let b7 : S 7 = false := h
          match h : S 11 with
          | true =>
            let r11 : S 11 = true := h
            let b12 := bSum hsum 1 11 12 r1 r11
            let b10 := bDiff hsum 1 10 11 r1 r11
            let b22 := bSum hsum 11 11 22 r11 r11
            let b26 := bHalf hsum 26 11 r11
            let b31 := bDiff hsum 11 31 1 r11 r1
            let b28 := bSum hsum 11 17 28 r11 r17
            let b35 := bDiff hsum 17 35 11 r17 r11
            match h : S 3 with
            | true =>
              let r3 : S 3 = true := h
              let b4 := bSum hsum 1 3 4 r1 r3
              let b39 := bDiff hsum 3 39 1 r3 r1
              let b14 := bSum hsum 3 11 14 r3 r11
              let b8 := bDiff hsum 3 8 11 r3 r11
              let b20 := bSum hsum 3 17 20 r3 r17
              let b33 := bDiff hsum 11 33 3 r11 r3
              let b27 := bDiff hsum 17 27 3 r17 r3
              let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26 b28)
              let b23 := bDiff hsum 1 23 24 r1 r24
              let b13 := bDiff hsum 11 13 24 r11 r24
              let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 b27 b29 b31 b33 b35 hr b39 b0 b2 b4 b6 b8)
              let b38 := bSum hsum 1 37 38 r1 r37
              let b36 := bDiff hsum 1 36 37 r1 r37
              let b40 := bSum hsum 3 37 40 r3 r37
              let b5 := bDiff hsum 37 5 1 r37 r1
              let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 4 hd4 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 hr b34 b38)
              let b19 := bDiff hsum 11 19 30 r11 r30
              False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
            | false =>
              let b3 : S 3 = false := h
              match h : S 9 with
              | true =>
                let r9 : S 9 = true := h
                let b8 := bDiff hsum 1 8 9 r1 r9
                let b33 := bDiff hsum 9 33 1 r9 r1
                let b20 := bSum hsum 9 11 20 r9 r11
                let b39 := bDiff hsum 11 39 9 r11 r9
                match h : S 4 with
                | true =>
                  let r4 : S 4 = true := h
                  let b5 := bSum hsum 1 4 5 r1 r4
                  let b38 := bDiff hsum 4 38 1 r4 r1
                  let b13 := bSum hsum 4 9 13 r4 r9
                  let b36 := bDiff hsum 9 36 4 r9 r4
                  let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 hr b0 b18 b36 b13 b31 b8)
                  let b24 := bSum hsum 1 23 24 r1 r23
                  let b27 := bSum hsum 4 23 27 r4 r23
                  let b19 := bDiff hsum 4 19 23 r4 r23
                  let b32 := bSum hsum 9 23 32 r9 r23
                  let b14 := bDiff hsum 9 14 23 r9 r23
                  let b40 := bSum hsum 17 23 40 r17 r23
                  let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 2 hd2 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26 b28 hr b32 b34)
                  let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 hr b40 b2 b5 b8)
                  False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
                | false =>
                  let b4 : S 4 = false := h
                  match h : S 14 with
                  | true =>
                    let r14 : S 14 = true := h
                    let b13 := bDiff hsum 1 13 14 r1 r14
                    let b23 := bSum hsum 9 14 23 r9 r14
                    let b5 := bDiff hsum 9 5 14 r9 r14
                    let b36 := bDiff hsum 14 36 9 r14 r9
                    let b38 := bDiff hsum 14 38 11 r14 r11
                    let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 5 hd5 hr b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12)
                    False.elim (cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8)
                  | false =>
                    let b14 : S 14 = false := h
                    let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26 b28)
                    let b23 := bDiff hsum 1 23 24 r1 r24
                    let b13 := bDiff hsum 11 13 24 r11 r24
                    let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 2 hd2 b29 b31 b33 b35 hr b39 b0 b2 b4 b6 b8 b10 b12 b14 b16)
                    let b38 := bSum hsum 1 37 38 r1 r37
                    let b36 := bDiff hsum 1 36 37 r1 r37
                    let b5 := bSum hsum 9 37 5 r9 r37
                    False.elim (cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8)
              | false =>
                let b9 : S 9 = false := h
                match h : S 37 with
                | true =>
                  let r37 : S 37 = true := h
                  let b38 := bSum hsum 1 37 38 r1 r37
                  let b36 := bDiff hsum 1 36 37 r1 r37
                  let b13 := bSum hsum 17 37 13 r17 r37
                  let b20 := bDiff hsum 17 20 37 r17 r37
                  let b33 := bSum hsum 37 37 33 r37 r37
                  let b39 := bHalf hsum 39 37 r37
                  let b5 := bDiff hsum 37 5 1 r37 r1
                  let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 18 hd18 b7 b25 b2 b20 b38 b15 b33 b10 b28 b5 hr b0 b18 b36 b13)
                  let b24 := bSum hsum 1 23 24 r1 r23
                  let b40 := bSum hsum 17 23 40 r17 r23
                  let b32 := bHalf hsum 32 23 r23
                  let b19 := bDiff hsum 23 19 1 r23 r1
                  let b14 := bDiff hsum 23 14 37 r23 r37
                  let b27 := bDiff hsum 37 27 23 r37 r23
                  let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 2 hd2 b10 b12 b14 b16 b18 b20 b22 b24 b26 b28 hr b32 b34 b36 b38)
                  False.elim (cAP hap 26 3 hd3 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27)
                | false =>
                  let b37 : S 37 = false := h
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 hr b18 b37 b15 b34 b12 b31 b9 b28 b6 b25 b3 b22)
                  let b39 := bDiff hsum 1 39 40 r1 r40
                  let b23 := bDiff hsum 17 23 40 r17 r40
                  let b20 := bHalf hsum 20 40 r40
                  match h : S 32 with
                  | true =>
                    let r32 : S 32 = true := h
                    let b33 := bSum hsum 1 32 33 r1 r32
                    let b8 := bSum hsum 17 32 8 r17 r32
                    match h : S 4 with
                    | true =>
                      let r4 : S 4 = true := h
                      let b5 := bSum hsum 1 4 5 r1 r4
                      let b38 := bDiff hsum 4 38 1 r4 r1
                      let b13 := bDiff hsum 4 13 17 r4 r17
                      let b36 := bSum hsum 4 32 36 r4 r32
                      let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 5 hd5 hr b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12)
                      let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 14 hd14 b5 hr b33 b6 b20 b34 b7 b21 b35 b8 b22 b36 b9 b23 b37)
                      let b30 := bSum hsum 11 19 30 r11 r19
                      let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b31 b39 b6 hr b22 b30 b38 b5 b13 b21 b29 b37)
                      False.elim (cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8)
                    | false =>
                      let b4 : S 4 = false := h
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 hr b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8)
                      let b38 := bSum hsum 11 27 38 r11 r27
                      let b13 := bSum hsum 27 27 13 r27 r27
                      let b5 := bDiff hsum 27 5 32 r27 r32
                      let b36 := bDiff hsum 32 36 27 r32 r27
                      let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 2 hd2 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 hr b16)
                      let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 5 hd5 hr b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12)
                      let r19 : S 19 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 14 hd14 b5 hr b33 b6 b20 b34 b7 b21 b35 b8 b22 b36 b9 b23 b37)
                      let b30 := bSum hsum 11 19 30 r11 r19
                      False.elim (cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8)
                  | false =>
                    let b32 : S 32 = false := h
                    let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 b23 b26 b29 b32 b35 hr b0 b3 b6 b9 b12 b15 b18 b21)
                    let b8 := bSum hsum 11 38 8 r11 r38
                    let b27 := bDiff hsum 11 27 38 r11 r38
                    let b14 := bSum hsum 17 38 14 r17 r38
                    let b19 := bHalf hsum 19 38 r38
                    let b4 := bDiff hsum 38 4 1 r38 r1
                    let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26 b28)
                    let b13 := bDiff hsum 11 13 24 r11 r24
                    let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6)
                    let b30 := bSum hsum 33 38 30 r33 r38
                    let b5 := bDiff hsum 33 5 38 r33 r38
                    let b36 := bDiff hsum 38 36 33 r38 r33
                    False.elim (cAP hap 35 2 hd2 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
          | false =>
            let b11 : S 11 = false := h
            match h : S 12 with
            | true =>
              let r12 : S 12 = true := h
              let b13 := bSum hsum 1 12 13 r1 r12
              let b24 := bSum hsum 12 12 24 r12 r12
              let b30 := bDiff hsum 12 30 1 r12 r1
              let b5 := bDiff hsum 12 5 17 r12 r17
              let b36 := bDiff hsum 17 36 12 r17 r12
              match h : S 20 with
              | true =>
                let r20 : S 20 = true := h
                let b19 := bDiff hsum 1 19 20 r1 r20
                let b32 := bSum hsum 12 20 32 r12 r20
                let b8 := bDiff hsum 12 8 20 r12 r20
                let b37 := bSum hsum 17 20 37 r17 r20
                let b3 := bDiff hsum 17 3 20 r17 r20
                let b40 := bSum hsum 20 20 40 r20 r20
                let b10 := bHalf hsum 10 20 r20
                let b22 := bDiff hsum 20 22 1 r20 r1
                let b33 := bDiff hsum 20 33 12 r20 r12
                let b38 := bDiff hsum 20 38 17 r20 r17
                let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 15 hd15 b6 b21 b36 b10 b25 b40 hr b29 b3 b18 b33 b7 b22 b37 b11)
                let b26 := bSum hsum 12 14 26 r12 r14
                let b28 := bSum hsum 14 14 28 r14 r14
                let b39 := bDiff hsum 14 39 12 r14 r12
                let b31 := bSum hsum 14 17 31 r14 r17
                let b35 := bDiff hsum 20 35 14 r20 r14
                let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 1 hd1 b24 b25 b26 hr b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38)
                let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 hr b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                let b23 := bDiff hsum 4 23 27 r4 r27
                False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
              | false =>
                let b20 : S 20 = false := h
                match h : S 38 with
                | true =>
                  let r38 : S 38 = true := h
                  let b39 := bSum hsum 1 38 39 r1 r38
                  let b37 := bDiff hsum 1 37 38 r1 r38
                  let b9 := bSum hsum 12 38 9 r12 r38
                  let b26 := bDiff hsum 12 26 38 r12 r38
                  let b14 := bSum hsum 17 38 14 r17 r38
                  let b35 := bSum hsum 38 38 35 r38 r38
                  let b19 := bHalf hsum 19 38 r38
                  let b4 := bDiff hsum 38 4 1 r38 r1
                  let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 10 hd10 b37 b6 b16 b26 b36 b5 b15 b25 b35 b4 b14 b24 b34 hr b13)
                  let b22 := bHalf hsum 22 3 r3
                  let b32 := bDiff hsum 12 32 3 r12 r3
                  let b27 := bDiff hsum 17 27 3 r17 r3
                  let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 hr b5 b18)
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 hr b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20)
                  let b31 := bSum hsum 3 28 31 r3 r28
                  let b40 := bSum hsum 12 28 40 r12 r28
                  let b10 := bDiff hsum 28 10 38 r28 r38
                  let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 4 hd4 b7 b11 b15 b19 hr b27 b31 b35 b39 b2 b6 b10 b14 b18 b22)
                  False.elim (cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 b40 b4 b9 b14 b19 b24 b29)
                | false =>
                  let b38 : S 38 = false := h
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 9 hd9 b21 b30 hr b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15 b24)
                  let b40 := bSum hsum 1 39 40 r1 r39
                  let b10 := bSum hsum 12 39 10 r12 r39
                  let b27 := bDiff hsum 12 27 39 r12 r39
                  let b22 := bDiff hsum 17 22 39 r17 r39
                  let b37 := bSum hsum 39 39 37 r39 r39
                  let b3 := bDiff hsum 39 3 1 r39 r1
                  let b14 := bDiff hsum 39 14 12 r39 r12
                  let b19 := bDiff hsum 39 19 17 r39 r17
                  let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 15 hd15 b6 b21 b36 b10 b25 b40 b14 b29 b3 b18 hr b7 b22 b37 b11)
                  let b32 := bDiff hsum 1 32 33 r1 r33
                  let b4 := bSum hsum 12 33 4 r12 r33
                  let b9 := bSum hsum 17 33 9 r17 r33
                  let b31 := bSum hsum 33 39 31 r33 r39
                  let b35 := bDiff hsum 39 35 33 r39 r33
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 hr b31 b34 b37 b40 b2 b5)
                  let b26 := bSum hsum 28 39 26 r28 r39
                  False.elim (cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 b40 b4 b9 b14 b19 b24 b29)
            | false =>
              let b12 : S 12 = false := h
              match h : S 20 with
              | true =>
                let r20 : S 20 = true := h
                let b19 := bDiff hsum 1 19 20 r1 r20
                let b37 := bSum hsum 17 20 37 r17 r20
                let b3 := bDiff hsum 17 3 20 r17 r20
                let b40 := bSum hsum 20 20 40 r20 r20
                let b10 := bHalf hsum 10 20 r20
                let b22 := bDiff hsum 20 22 1 r20 r1
                let b38 := bDiff hsum 20 38 17 r20 r17
                match h : S 14 with
                | true =>
                  let r14 : S 14 = true := h
                  let b13 := bDiff hsum 1 13 14 r1 r14
                  let b28 := bSum hsum 14 14 28 r14 r14
                  let b31 := bSum hsum 14 17 31 r14 r17
                  let b35 := bDiff hsum 20 35 14 r20 r14
                  let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 b31 hr b28 b6 b25 b3 b22)
                  let b8 := bDiff hsum 1 8 9 r1 r9
                  let b33 := bDiff hsum 9 33 1 r9 r1
                  let b23 := bSum hsum 9 14 23 r9 r14
                  let b5 := bDiff hsum 9 5 14 r9 r14
                  let b26 := bSum hsum 9 17 26 r9 r17
                  let b36 := bDiff hsum 14 36 9 r14 r9
                  let b30 := bDiff hsum 20 30 9 r20 r9
                  let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 hr b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                  let b24 := bSum hsum 4 20 24 r4 r20
                  False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
                | false =>
                  let b14 : S 14 = false := h
                  match h : S 33 with
                  | true =>
                    let r33 : S 33 = true := h
                    let b32 := bDiff hsum 1 32 33 r1 r33
                    let b9 := bSum hsum 17 33 9 r17 r33
                    let b13 := bDiff hsum 20 13 33 r20 r33
                    let b28 := bDiff hsum 33 28 20 r33 r20
                    let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 hr b9 b28 b6 b25 b3 b22)
                    let b30 := bDiff hsum 1 30 31 r1 r31
                    let b36 := bHalf hsum 36 31 r31
                    let b27 := bDiff hsum 31 27 17 r31 r17
                    let b23 := bSum hsum 31 33 23 r31 r33
                    let b39 := bDiff hsum 33 39 31 r33 r31
                    let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 13 hd13 b14 b27 b40 b12 b25 b38 b10 b23 b36 hr b21 b34 b6 b19 b32)
                    let b4 := bHalf hsum 4 8 r8
                    let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 b37 hr b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                    let b26 := bDiff hsum 5 26 31 r5 r31
                    False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                  | false =>
                    let b33 : S 33 = false := h
                    let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 15 hd15 b6 b21 hr b10 b25 b40 b14 b29 b3 b18 b33 b7 b22 b37 b11)
                    let b35 := bDiff hsum 1 35 36 r1 r36
                    let b31 := bSum hsum 36 36 31 r36 r36
                    let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 15 hd15 b10 b25 b40 b14 b29 b3 b18 b33 b7 b22 b37 b11 hr b0 b15)
                    let b27 := bSum hsum 1 26 27 r1 r26
                    let b9 := bDiff hsum 17 9 26 r17 r26
                    let b5 := bSum hsum 20 26 5 r20 r26
                    let b13 := bHalf hsum 13 26 r26
                    let b32 := bDiff hsum 26 32 17 r26 r17
                    let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 11 hd11 b7 b18 b29 b40 b10 b21 b32 b2 b13 hr b35 b5 b16 b27 b38)
                    let b23 := bDiff hsum 1 23 24 r1 r24
                    let b4 := bDiff hsum 20 4 24 r20 r24
                    let b39 := bDiff hsum 26 39 24 r26 r24
                    let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                    let b28 := bSum hsum 8 20 28 r8 r20
                    False.elim (cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6)
              | false =>
                let b20 : S 20 = false := h
                match h : S 30 with
                | true =>
                  let r30 : S 30 = true := h
                  let b31 := bSum hsum 1 30 31 r1 r30
                  let b13 := bDiff hsum 17 13 30 r17 r30
                  let b19 := bSum hsum 30 30 19 r30 r30
                  let b28 := bDiff hsum 30 28 17 r30 r17
                  match h : S 14 with
                  | true =>
                    let r14 : S 14 = true := h
                    let b3 := bDiff hsum 14 3 17 r14 r17
                    let b38 := bDiff hsum 17 38 14 r17 r14
                    match h : S 9 with
                    | true =>
                      let r9 : S 9 = true := h
                      let b10 := bSum hsum 1 9 10 r1 r9
                      let b8 := bDiff hsum 1 8 9 r1 r9
                      let b33 := bDiff hsum 9 33 1 r9 r1
                      let b23 := bSum hsum 9 14 23 r9 r14
                      let b5 := bDiff hsum 9 5 14 r9 r14
                      let b26 := bSum hsum 9 17 26 r9 r17
                      let b39 := bSum hsum 9 30 39 r9 r30
                      let b36 := bDiff hsum 14 36 9 r14 r9
                      let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 5 hd5 b19 hr b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                      let b35 := bDiff hsum 30 35 24 r30 r24
                      False.elim (cAP hap 0 18 hd18 b0 b18 b36 b13 b31 b8 b26 b3 b21 b39 b16 b34 b11 b29 b6)
                    | false =>
                      let b9 : S 9 = false := h
                      match h : S 22 with
                      | true =>
                        let r22 : S 22 = true := h
                        let b23 := bSum hsum 1 22 23 r1 r22
                        let b36 := bSum hsum 14 22 36 r14 r22
                        let b8 := bDiff hsum 14 8 22 r14 r22
                        let b39 := bSum hsum 17 22 39 r17 r22
                        let b5 := bDiff hsum 17 5 22 r17 r22
                        let b33 := bDiff hsum 22 33 14 r22 r14
                        let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 5 hd5 b19 hr b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                        let b10 := bDiff hsum 14 10 24 r14 r24
                        let b35 := bDiff hsum 30 35 24 r30 r24
                        let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 18 hd18 b0 b18 b36 b13 b31 b8 hr b3 b21 b39 b16 b34 b11 b29 b6)
                        let b27 := bSum hsum 1 26 27 r1 r26
                        let b40 := bSum hsum 14 26 40 r14 r26
                        let b4 := bDiff hsum 22 4 26 r22 r26
                        let b32 := bDiff hsum 26 32 17 r26 r17
                        let b37 := bDiff hsum 26 37 22 r26 r22
                        False.elim (cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6)
                      | false =>
                        let b22 : S 22 = false := h
                        let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 19 hd19 b15 b34 b12 b31 b9 b28 b6 b25 b3 b22 b0 b19 b38 b16 hr)
                        let b36 := bSum hsum 1 35 36 r1 r35
                        let b8 := bSum hsum 14 35 8 r14 r35
                        let b24 := bSum hsum 30 35 24 r30 r35
                        let b5 := bDiff hsum 30 5 35 r30 r35
                        let b23 := bDiff hsum 35 23 17 r35 r17
                        let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 18 19 hd19 b18 hr b15 b34 b12 b31 b9 b28 b6 b25 b3 b22 b0 b19 b38)
                        let b10 := bSum hsum 14 37 10 r14 r37
                        let b26 := bSum hsum 30 37 26 r30 r37
                        let b33 := bSum hsum 37 37 33 r37 r37
                        let b39 := bHalf hsum 39 37 r37
                        False.elim (cAP hap 19 5 hd5 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                  | false =>
                    let b14 : S 14 = false := h
                    match h : S 26 with
                    | true =>
                      let r26 : S 26 = true := h
                      let b27 := bSum hsum 1 26 27 r1 r26
                      let b9 := bDiff hsum 17 9 26 r17 r26
                      let b32 := bDiff hsum 26 32 17 r26 r17
                      let b4 := bDiff hsum 26 4 30 r26 r30
                      let b37 := bDiff hsum 30 37 26 r30 r26
                      let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 16 hd16 b13 b29 b4 b20 hr b11 b27 b2 b18 b34 b9 b25 b0 b16 b32)
                      let b35 := bDiff hsum 1 35 36 r1 r36
                      let b10 := bDiff hsum 26 10 36 r26 r36
                      let b22 := bDiff hsum 36 22 17 r36 r17
                      match h : S 8 with
                      | true =>
                        let r8 : S 8 = true := h
                        let b38 := bSum hsum 8 30 38 r8 r30
                        let b3 := bSum hsum 8 36 3 r8 r36
                        let b23 := bDiff hsum 26 23 8 r26 r8
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b24 := bSum hsum 26 39 24 r26 r39
                        let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                        let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 10 hd10 b15 b25 b35 b4 b14 b24 b34 b3 b13 b23 hr b2 b12 b22 b32)
                        False.elim (cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 b31 b9 b28 b6 b25 b3 b22)
                      | false =>
                        let b8 : S 8 = false := h
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 b35 b37 hr b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b38 := bDiff hsum 1 38 39 r1 r39
                        let b24 := bSum hsum 26 39 24 r26 r39
                        let b3 := bDiff hsum 36 3 39 r36 r39
                        let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 hr b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16)
                        let b23 := bHalf hsum 23 5 r5
                        let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 10 hd10 b15 b25 b35 b4 b14 b24 b34 b3 b13 b23 hr b2 b12 b22 b32)
                        False.elim (cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 b31 b9 b28 b6 b25 b3 b22)
                    | false =>
                      let b26 : S 26 = false := h
                      match h : S 27 with
                      | true =>
                        let r27 : S 27 = true := h
                        let b3 := bSum hsum 17 27 3 r17 r27
                        let b10 := bDiff hsum 17 10 27 r17 r27
                        let b38 := bDiff hsum 30 38 27 r30 r27
                        match h : S 8 with
                        | true =>
                          let r8 : S 8 = true := h
                          let b9 := bSum hsum 1 8 9 r1 r8
                          let b4 := bHalf hsum 4 8 r8
                          let b35 := bSum hsum 8 27 35 r8 r27
                          let b22 := bDiff hsum 8 22 30 r8 r30
                          let b32 := bDiff hsum 17 32 8 r17 r8
                          let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 hr b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
                          let b24 := bSum hsum 1 23 24 r1 r23
                          let b40 := bSum hsum 17 23 40 r17 r23
                          let b5 := bSum hsum 23 23 5 r23 r23
                          let b37 := bDiff hsum 27 37 23 r27 r23
                          False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                        | false =>
                          let b8 : S 8 = false := h
                          match h : S 36 with
                          | true =>
                            let r36 : S 36 = true := h
                            let b37 := bSum hsum 1 36 37 r1 r36
                            let b35 := bDiff hsum 1 35 36 r1 r36
                            let b22 := bSum hsum 27 36 22 r27 r36
                            let b9 := bDiff hsum 27 9 36 r27 r36
                            let b32 := bDiff hsum 36 32 27 r36 r27
                            let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 hr b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
                            let b24 := bSum hsum 1 23 24 r1 r23
                            let b40 := bSum hsum 17 23 40 r17 r23
                            let b5 := bSum hsum 23 23 5 r23 r23
                            let b4 := bDiff hsum 23 4 27 r23 r27
                            False.elim (cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16)
                          | false =>
                            let b36 : S 36 = false := h
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 18 hd18 b0 b18 b36 b13 b31 b8 b26 b3 b21 hr b16 b34 b11 b29 b6)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            let b22 := bDiff hsum 17 22 39 r17 r39
                            let b9 := bDiff hsum 30 9 39 r30 r39
                            let b37 := bSum hsum 39 39 37 r39 r39
                            let b32 := bDiff hsum 39 32 30 r39 r30
                            let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr b8)
                            let b4 := bDiff hsum 1 4 5 r1 r5
                            let b23 := bHalf hsum 23 5 r5
                            let b35 := bSum hsum 5 30 35 r5 r30
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 hr b26 b28)
                            False.elim (cAP hap 20 3 hd3 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
                      | false =>
                        let b27 : S 27 = false := h
                        match h : S 33 with
                        | true =>
                          let r33 : S 33 = true := h
                          let b32 := bDiff hsum 1 32 33 r1 r33
                          let b9 := bSum hsum 17 33 9 r17 r33
                          let b22 := bSum hsum 30 33 22 r30 r33
                          let b3 := bDiff hsum 30 3 33 r30 r33
                          let b37 := bHalf hsum 37 33 r33
                          let b38 := bDiff hsum 33 38 30 r33 r30
                          let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 6 hd6 b7 b13 b19 b25 b31 b37 b2 hr b14 b20 b26 b32 b38 b3 b9)
                          let b4 := bHalf hsum 4 8 r8
                          let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 16 hd16 b6 b22 b38 b13 b29 b4 b20 hr b11 b27 b2 b18 b34 b9 b25)
                          let b35 := bDiff hsum 1 35 36 r1 r36
                          let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 hr b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
                          let b24 := bSum hsum 1 23 24 r1 r23
                          let b40 := bSum hsum 17 23 40 r17 r23
                          let b5 := bSum hsum 23 23 5 r23 r23
                          let b10 := bDiff hsum 23 10 33 r23 r33
                          False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                        | false =>
                          let b33 : S 33 = false := h
                          let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 7 hd7 b12 b19 b26 b33 hr b6 b13 b20 b27 b34 b0 b7 b14 b21 b28)
                          let b39 := bDiff hsum 1 39 40 r1 r40
                          let b23 := bDiff hsum 17 23 40 r17 r40
                          let b10 := bDiff hsum 30 10 40 r30 r40
                          match h : S 3 with
                          | true =>
                            let r3 : S 3 = true := h
                            let b4 := bSum hsum 1 3 4 r1 r3
                            let b22 := bHalf hsum 22 3 r3
                            let b37 := bDiff hsum 3 37 40 r3 r40
                            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 b33 hr b37 b39 b0 b2 b4 b6)
                            let b36 := bSum hsum 1 35 36 r1 r35
                            let b38 := bSum hsum 3 35 38 r3 r35
                            let b32 := bDiff hsum 3 32 35 r3 r35
                            let b24 := bSum hsum 30 35 24 r30 r35
                            let b5 := bDiff hsum 30 5 35 r30 r35
                            let b9 := bDiff hsum 35 9 3 r35 r3
                            let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 hr b10 b12 b14 b16 b18 b20 b22 b24 b26 b28)
                            False.elim (cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                          | false =>
                            let b3 : S 3 = false := h
                            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 hr b39 b2 b6 b10 b14 b18)
                            let b36 := bSum hsum 1 35 36 r1 r35
                            let b24 := bSum hsum 30 35 24 r30 r35
                            let b5 := bDiff hsum 30 5 35 r30 r35
                            let b38 := bHalf hsum 38 35 r35
                            let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 5 hd5 b14 b19 b24 b29 b34 b39 b3 hr b13 b18 b23 b28 b33 b38 b2)
                            let b9 := bSum hsum 1 8 9 r1 r8
                            let b4 := bHalf hsum 4 8 r8
                            let b22 := bDiff hsum 8 22 30 r8 r30
                            let b32 := bDiff hsum 8 32 40 r8 r40
                            False.elim (cAP hap 14 6 hd6 b14 b20 b26 b32 b38 b3 b9 b15 b21 b27 b33 b39 b4 b10 b16)
                | false =>
                  let b30 : S 30 = false := h
                  match h : S 38 with
                  | true =>
                    let r38 : S 38 = true := h
                    let b39 := bSum hsum 1 38 39 r1 r38
                    let b37 := bDiff hsum 1 37 38 r1 r38
                    let b14 := bSum hsum 17 38 14 r17 r38
                    let b35 := bSum hsum 38 38 35 r38 r38
                    let b19 := bHalf hsum 19 38 r38
                    let b4 := bDiff hsum 38 4 1 r38 r1
                    match h : S 3 with
                    | true =>
                      let r3 : S 3 = true := h
                      let b22 := bHalf hsum 22 3 r3
                      let b27 := bDiff hsum 17 27 3 r17 r3
                      match h : S 8 with
                      | true =>
                        let r8 : S 8 = true := h
                        let b9 := bSum hsum 1 8 9 r1 r8
                        let b5 := bDiff hsum 3 5 8 r3 r8
                        let b36 := bDiff hsum 8 36 3 r8 r3
                        let b32 := bDiff hsum 17 32 8 r17 r8
                        let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 hr b39 b14 b30 b5 b21)
                        let b24 := bSum hsum 1 23 24 r1 r23
                        let b26 := bSum hsum 3 23 26 r3 r23
                        let b31 := bSum hsum 8 23 31 r8 r23
                        let b40 := bSum hsum 17 23 40 r17 r23
                        let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 5 hd5 b0 b5 hr b15 b20 b25 b30 b35 b40 b4 b9 b14 b19 b24 b29)
                        let b13 := bSum hsum 3 10 13 r3 r10
                        let b33 := bSum hsum 10 23 33 r10 r23
                        let b28 := bDiff hsum 10 28 38 r10 r38
                        False.elim (cAP hap 4 7 hd7 b4 b11 b18 b25 b32 b39 b5 b12 b19 b26 b33 b40 b6 b13 b20)
                      | false =>
                        let b8 : S 8 = false := h
                        let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 b35 b37 b39 b0 b2 b4 b6 b8 hr b12 b14 b16 b18 b20 b22)
                        let b9 := bDiff hsum 1 9 10 r1 r10
                        let b13 := bSum hsum 3 10 13 r3 r10
                        let b5 := bHalf hsum 5 10 r10
                        let b32 := bDiff hsum 10 32 1 r10 r1
                        let b28 := bDiff hsum 10 28 38 r10 r38
                        let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 hr b39 b14 b30 b5 b21)
                        let b24 := bSum hsum 1 23 24 r1 r23
                        let b26 := bSum hsum 3 23 26 r3 r23
                        let b33 := bSum hsum 10 23 33 r10 r23
                        let b40 := bSum hsum 17 23 40 r17 r23
                        let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 3 hd3 b13 b16 b19 b22 b25 b28 hr b34 b37 b40 b2 b5 b8 b11 b14)
                        let b36 := bHalf hsum 36 31 r31
                        False.elim (cAP hap 21 4 hd4 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36)
                    | false =>
                      let b3 : S 3 = false := h
                      let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 9 hd9 hr b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29)
                      let b27 := bSum hsum 1 26 27 r1 r26
                      let b9 := bDiff hsum 17 9 26 r17 r26
                      let b13 := bHalf hsum 13 26 r26
                      let b32 := bDiff hsum 26 32 17 r26 r17
                      let b23 := bSum hsum 26 38 23 r26 r38
                      let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 hr b21)
                      let b10 := bSum hsum 5 5 10 r5 r5
                      let b22 := bSum hsum 5 17 22 r5 r17
                      let b31 := bSum hsum 5 26 31 r5 r26
                      let b33 := bDiff hsum 5 33 38 r5 r38
                      let b8 := bDiff hsum 38 8 5 r38 r5
                      False.elim (cAP hap 19 2 hd2 b19 b21 b23 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6)
                  | false =>
                    let b38 : S 38 = false := h
                    let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 9 hd9 b12 b21 b30 hr b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15)
                    let b40 := bSum hsum 1 39 40 r1 r39
                    let b22 := bDiff hsum 17 22 39 r17 r39
                    let b37 := bSum hsum 39 39 37 r39 r39
                    let b3 := bDiff hsum 39 3 1 r39 r1
                    let b19 := bDiff hsum 39 19 17 r39 r17
                    match h : S 14 with
                    | true =>
                      let r14 : S 14 = true := h
                      let b13 := bDiff hsum 1 13 14 r1 r14
                      let b28 := bSum hsum 14 14 28 r14 r14
                      let b31 := bSum hsum 14 17 31 r14 r17
                      let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 b31 hr b28 b6 b25 b3 b22)
                      let b10 := bSum hsum 1 9 10 r1 r9
                      let b8 := bDiff hsum 1 8 9 r1 r9
                      let b33 := bDiff hsum 9 33 1 r9 r1
                      let b23 := bSum hsum 9 14 23 r9 r14
                      let b5 := bDiff hsum 9 5 14 r9 r14
                      let b26 := bSum hsum 9 17 26 r9 r17
                      let b36 := bDiff hsum 14 36 9 r14 r9
                      let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 hr b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                      let b35 := bDiff hsum 4 35 39 r4 r39
                      False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
                    | false =>
                      let b14 : S 14 = false := h
                      match h : S 26 with
                      | true =>
                        let r26 : S 26 = true := h
                        let b27 := bSum hsum 1 26 27 r1 r26
                        let b9 := bDiff hsum 17 9 26 r17 r26
                        let b13 := bHalf hsum 13 26 r26
                        let b32 := bDiff hsum 26 32 17 r26 r17
                        let b24 := bSum hsum 26 39 24 r26 r39
                        let b28 := bDiff hsum 39 28 26 r39 r26
                        let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 3 hd3 b29 b32 hr b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30)
                        let b36 := bSum hsum 1 35 36 r1 r35
                        let b23 := bDiff hsum 35 23 17 r35 r17
                        let b33 := bSum hsum 35 39 33 r35 r39
                        let b4 := bDiff hsum 35 4 39 r35 r39
                        let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 hr b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                        let b31 := bDiff hsum 8 31 39 r8 r39
                        let b10 := bDiff hsum 39 10 8 r39 r8
                        let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                        False.elim (cAP hap 12 4 hd4 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27)
                      | false =>
                        let b26 : S 26 = false := h
                        let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 15 hd15 b25 b40 b14 b29 b3 b18 hr b7 b22 b37 b11 b26 b0 b15 b30)
                        let b32 := bDiff hsum 1 32 33 r1 r33
                        let b9 := bSum hsum 17 33 9 r17 r33
                        let b31 := bSum hsum 33 39 31 r33 r39
                        let b35 := bDiff hsum 39 35 33 r39 r33
                        let r23 : S 23 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 3 hd3 b20 hr b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21)
                        let b24 := bSum hsum 1 23 24 r1 r23
                        let b5 := bSum hsum 23 23 5 r23 r23
                        let b10 := bDiff hsum 23 10 33 r23 r33
                        let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 3 hd3 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 hr)
                        let b28 := bSum hsum 1 27 28 r1 r27
                        let b4 := bDiff hsum 23 4 27 r23 r27
                        let b13 := bSum hsum 27 27 13 r27 r27
                        let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                        let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 2 hd2 b10 b12 b14 b16 b18 b20 b22 b24 b26 b28 b30 b32 b34 hr b38)
                        False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
    | false =>
      let b17 : S 17 = false := h
      match h : S 19 with
      | true =>
        let r19 : S 19 = true := h
        let b20 := bSum hsum 1 19 20 r1 r19
        let b18 := bDiff hsum 1 18 19 r1 r19
        let b38 := bSum hsum 19 19 38 r19 r19
        let b30 := bHalf hsum 30 19 r19
        let b23 := bDiff hsum 19 23 1 r19 r1
        match h : S 5 with
        | true =>
          let r5 : S 5 = true := h
          let b6 := bSum hsum 1 5 6 r1 r5
          let b4 := bDiff hsum 1 4 5 r1 r5
          let b10 := bSum hsum 5 5 10 r5 r5
          let b37 := bDiff hsum 5 37 1 r5 r1
          let b24 := bSum hsum 5 19 24 r5 r19
          let b14 := bDiff hsum 5 14 19 r5 r19
          let b27 := bDiff hsum 19 27 5 r19 r5
          match h : S 3 with
          | true =>
            let r3 : S 3 = true := h
            let b22 := bHalf hsum 22 3 r3
            let b39 := bDiff hsum 3 39 1 r3 r1
            let b8 := bSum hsum 3 5 8 r3 r5
            let b16 := bDiff hsum 3 16 19 r3 r19
            let b25 := bDiff hsum 19 25 3 r19 r3
            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 2 hd2 b37 b39 b0 b2 b4 b6 b8 b10 hr b14 b16 b18 b20 b22 b24)
            let b13 := bSum hsum 1 12 13 r1 r12
            let b11 := bDiff hsum 1 11 12 r1 r12
            let b9 := bDiff hsum 3 9 12 r3 r12
            let b7 := bDiff hsum 5 7 12 r5 r12
            let b32 := bDiff hsum 12 32 3 r12 r3
            let b34 := bDiff hsum 12 34 5 r12 r5
            let b31 := bSum hsum 12 19 31 r12 r19
            let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 8 hd8 b0 b8 b16 b24 b32 hr b7 b15 b23 b31 b39 b6 b14 b22 b30)
            let b35 := bDiff hsum 5 35 40 r5 r40
            let b28 := bDiff hsum 12 28 40 r12 r40
            let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 4 hd4 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 hr b30 b34 b38)
            let b29 := bSum hsum 3 26 29 r3 r26
            let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6 b8)
            let b36 := bSum hsum 3 33 36 r3 r33
            False.elim (cAP hap 21 9 hd9 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15 b24)
          | false =>
            let b3 : S 3 = false := h
            match h : S 7 with
            | true =>
              let r7 : S 7 = true := h
              let b8 := bSum hsum 1 7 8 r1 r7
              let b12 := bSum hsum 5 7 12 r5 r7
              let b35 := bDiff hsum 7 35 1 r7 r1
              let b39 := bDiff hsum 7 39 5 r7 r5
              let b26 := bSum hsum 7 19 26 r7 r19
              let b29 := bDiff hsum 19 29 7 r19 r7
              match h : S 31 with
              | true =>
                let r31 : S 31 = true := h
                let b32 := bSum hsum 1 31 32 r1 r31
                let b36 := bSum hsum 5 31 36 r5 r31
                let b9 := bSum hsum 19 31 9 r19 r31
                let b11 := bDiff hsum 31 11 1 r31 r1
                False.elim (cAP hap 8 3 hd3 b8 b11 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9)
              | false =>
                let b31 : S 31 = false := h
                let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                let b34 := bSum hsum 1 33 34 r1 r33
                let b32 := bDiff hsum 1 32 33 r1 r33
                let b28 := bDiff hsum 5 28 33 r5 r33
                let b40 := bSum hsum 7 33 40 r7 r33
                let b11 := bSum hsum 19 33 11 r19 r33
                let b25 := bSum hsum 33 33 25 r33 r33
                let b9 := bDiff hsum 33 9 1 r33 r1
                let b13 := bDiff hsum 33 13 5 r33 r5
                False.elim (cAP hap 8 3 hd3 b8 b11 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9)
            | false =>
              let b7 : S 7 = false := h
              match h : S 31 with
              | true =>
                let r31 : S 31 = true := h
                let b32 := bSum hsum 1 31 32 r1 r31
                let b36 := bSum hsum 5 31 36 r5 r31
                let b26 := bDiff hsum 5 26 31 r5 r31
                let b9 := bSum hsum 19 31 9 r19 r31
                let b12 := bDiff hsum 19 12 31 r19 r31
                let b11 := bDiff hsum 31 11 1 r31 r1
                let b29 := bDiff hsum 31 29 19 r31 r19
                let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 3 hd3 b11 b14 b17 b20 b23 b26 b29 b32 hr b38 b0 b3 b6 b9 b12)
                let b34 := bDiff hsum 1 34 35 r1 r35
                let b40 := bSum hsum 5 35 40 r5 r35
                let b13 := bSum hsum 19 35 13 r19 r35
                let b16 := bDiff hsum 19 16 35 r19 r35
                let b25 := bSum hsum 31 35 25 r31 r35
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 b3 b12 b21 b30 hr b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                let b8 := bDiff hsum 31 8 39 r31 r39
                let b33 := bSum hsum 35 39 33 r35 r39
                let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 hr b32 b36 b40 b3 b7 b11 b15)
                let b22 := bSum hsum 28 35 22 r28 r35
                False.elim (cAP hap 9 4 hd4 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20 b24)
              | false =>
                let b31 : S 31 = false := h
                let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 17 hd17 b4 b21 b38 b14 b31 b7 b24 b0 b17 hr b10 b27 b3 b20 b37)
                let b35 := bSum hsum 1 34 35 r1 r34
                let b33 := bDiff hsum 1 33 34 r1 r34
                let b39 := bSum hsum 5 34 39 r5 r34
                let b29 := bDiff hsum 5 29 34 r5 r34
                let b12 := bSum hsum 19 34 12 r19 r34
                let b8 := bDiff hsum 34 8 1 r34 r1
                let b26 := bDiff hsum 34 26 19 r34 r19
                let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 hr b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8)
                let b9 := bSum hsum 25 25 9 r25 r25
                let b32 := bDiff hsum 34 32 25 r34 r25
                False.elim (cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
        | false =>
          let b5 : S 5 = false := h
          match h : S 7 with
          | true =>
            let r7 : S 7 = true := h
            let b8 := bSum hsum 1 7 8 r1 r7
            let b6 := bDiff hsum 1 6 7 r1 r7
            let b14 := bSum hsum 7 7 14 r7 r7
            let b24 := bHalf hsum 24 7 r7
            let b35 := bDiff hsum 7 35 1 r7 r1
            let b26 := bSum hsum 7 19 26 r7 r19
            let b12 := bDiff hsum 7 12 19 r7 r19
            let b29 := bDiff hsum 19 29 7 r19 r7
            match h : S 3 with
            | true =>
              let r3 : S 3 = true := h
              let b4 := bSum hsum 1 3 4 r1 r3
              let b22 := bHalf hsum 22 3 r3
              let b39 := bDiff hsum 3 39 1 r3 r1
              let b10 := bSum hsum 3 7 10 r3 r7
              let b16 := bDiff hsum 3 16 19 r3 r19
              let b37 := bDiff hsum 7 37 3 r7 r3
              let b25 := bDiff hsum 19 25 3 r19 r3
              let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26 hr)
              let b27 := bDiff hsum 1 27 28 r1 r28
              let b31 := bSum hsum 3 28 31 r3 r28
              let b9 := bDiff hsum 19 9 28 r19 r28
              let b32 := bDiff hsum 28 32 19 r28 r19
              let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6 b8)
              let b34 := bSum hsum 1 33 34 r1 r33
              let b36 := bSum hsum 3 33 36 r3 r33
              let b40 := bSum hsum 7 33 40 r7 r33
              let b11 := bSum hsum 19 33 11 r19 r33
              False.elim (cAP hap 35 2 hd2 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
            | false =>
              let b3 : S 3 = false := h
              match h : S 11 with
              | true =>
                let r11 : S 11 = true := h
                let b10 := bDiff hsum 1 10 11 r1 r11
                let b4 := bDiff hsum 7 4 11 r7 r11
                let b22 := bSum hsum 11 11 22 r11 r11
                let b31 := bDiff hsum 11 31 1 r11 r1
                let b37 := bDiff hsum 11 37 7 r11 r7
                let b33 := bDiff hsum 19 33 11 r19 r11
                match h : S 16 with
                | true =>
                  let r16 : S 16 = true := h
                  let b9 := bDiff hsum 7 9 16 r7 r16
                  let b27 := bSum hsum 11 16 27 r11 r16
                  let b32 := bSum hsum 16 16 32 r16 r16
                  let b36 := bDiff hsum 16 36 11 r16 r11
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 hr b0 b2 b4 b6 b8 b10 b12 b14)
                  let b40 := bSum hsum 1 39 40 r1 r39
                  let b28 := bDiff hsum 11 28 39 r11 r39
                  let b13 := bDiff hsum 39 13 11 r39 r11
                  False.elim (cAP hap 14 3 hd3 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15)
                | false =>
                  let b16 : S 16 = false := h
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26 hr)
                  let b27 := bDiff hsum 1 27 28 r1 r28
                  let b39 := bSum hsum 11 28 39 r11 r28
                  let b9 := bDiff hsum 19 9 28 r19 r28
                  let b32 := bDiff hsum 28 32 19 r28 r19
                  let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 2 hd2 b21 b23 hr b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8)
                  let b36 := bSum hsum 11 25 36 r11 r25
                  False.elim (cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
              | false =>
                let b11 : S 11 = false := h
                let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 hr b35 b38 b0 b3)
                let b33 := bSum hsum 1 32 33 r1 r32
                let b31 := bDiff hsum 1 31 32 r1 r32
                let b39 := bSum hsum 7 32 39 r7 r32
                let b25 := bDiff hsum 7 25 32 r7 r32
                let b10 := bSum hsum 19 32 10 r19 r32
                let b13 := bDiff hsum 19 13 32 r19 r32
                let b16 := bHalf hsum 16 32 r32
                let b28 := bDiff hsum 32 28 19 r32 r19
                let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 hr b0 b5 b10 b15 b20 b25 b30 b35)
                let b37 := bSum hsum 1 36 37 r1 r36
                let b27 := bSum hsum 32 36 27 r32 r36
                let b4 := bDiff hsum 32 4 36 r32 r36
                let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 hr b24 b26 b28)
                False.elim (cAP hap 21 2 hd2 b21 b23 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8)
          | false =>
            let b7 : S 7 = false := h
            match h : S 10 with
            | true =>
              let r10 : S 10 = true := h
              let b11 := bSum hsum 1 10 11 r1 r10
              let b9 := bDiff hsum 1 9 10 r1 r10
              let b32 := bDiff hsum 10 32 1 r10 r1
              let b29 := bSum hsum 10 19 29 r10 r19
              match h : S 3 with
              | true =>
                let r3 : S 3 = true := h
                let b4 := bSum hsum 1 3 4 r1 r3
                let b6 := bSum hsum 3 3 6 r3 r3
                let b22 := bHalf hsum 22 3 r3
                let b39 := bDiff hsum 3 39 1 r3 r1
                let b13 := bSum hsum 3 10 13 r3 r10
                let b16 := bDiff hsum 3 16 19 r3 r19
                let b34 := bDiff hsum 10 34 3 r10 r3
                let b25 := bDiff hsum 19 25 3 r19 r3
                let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 9 hd9 hr b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15)
                let b24 := bSum hsum 12 12 24 r12 r12
                let b31 := bSum hsum 12 19 31 r12 r19
                False.elim (cAP hap 21 9 hd9 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15 b24)
              | false =>
                let b3 : S 3 = false := h
                match h : S 8 with
                | true =>
                  let r8 : S 8 = true := h
                  let b16 := bSum hsum 8 8 16 r8 r8
                  let b4 := bHalf hsum 4 8 r8
                  let b34 := bDiff hsum 8 34 1 r8 r1
                  let b27 := bSum hsum 8 19 27 r8 r19
                  let b39 := bDiff hsum 10 39 8 r10 r8
                  match h : S 14 with
                  | true =>
                    let r14 : S 14 = true := h
                    let b13 := bDiff hsum 1 13 14 r1 r14
                    let b22 := bSum hsum 8 14 22 r8 r14
                    let b6 := bDiff hsum 8 6 14 r8 r14
                    let b24 := bSum hsum 10 14 24 r10 r14
                    let b28 := bSum hsum 14 14 28 r14 r14
                    let b35 := bDiff hsum 14 35 8 r14 r8
                    let b37 := bDiff hsum 14 37 10 r14 r10
                    let b33 := bSum hsum 14 19 33 r14 r19
                    let b36 := bDiff hsum 19 36 14 r19 r14
                    let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 3 hd3 b29 b32 b35 b38 b0 b3 b6 b9 hr b15 b18 b21 b24 b27 b30)
                    let b26 := bSum hsum 12 14 26 r12 r14
                    let b31 := bSum hsum 12 19 31 r12 r19
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 1 hd1 b20 b21 b22 b23 b24 hr b26 b27 b28 b29 b30 b31 b32 b33 b34)
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 1 hd1 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 hr)
                    False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                  | false =>
                    let b14 : S 14 = false := h
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 hr b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                    let b26 := bSum hsum 1 25 26 r1 r25
                    let b24 := bDiff hsum 1 24 25 r1 r25
                    let b33 := bSum hsum 8 25 33 r8 r25
                    let b35 := bSum hsum 10 25 35 r10 r25
                    let b6 := bDiff hsum 19 6 25 r19 r25
                    let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 3 hd3 b11 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 hr)
                    let b13 := bSum hsum 1 12 13 r1 r12
                    let b22 := bSum hsum 10 12 22 r10 r12
                    let b37 := bDiff hsum 12 37 8 r12 r8
                    let b31 := bSum hsum 12 19 31 r12 r19
                    let b28 := bDiff hsum 25 28 12 r25 r12
                    False.elim (cAP hap 7 8 hd8 b7 b15 b23 b31 b39 b6 b14 b22 b30 b38 b5 b13 b21 b29 b37)
                | false =>
                  let b8 : S 8 = false := h
                  match h : S 14 with
                  | true =>
                    let r14 : S 14 = true := h
                    let b13 := bDiff hsum 1 13 14 r1 r14
                    let b24 := bSum hsum 10 14 24 r10 r14
                    let b4 := bDiff hsum 10 4 14 r10 r14
                    let b28 := bSum hsum 14 14 28 r14 r14
                    let b37 := bDiff hsum 14 37 10 r14 r10
                    let b33 := bSum hsum 14 19 33 r14 r19
                    let b36 := bDiff hsum 19 36 14 r19 r14
                    match h : S 12 with
                    | true =>
                      let r12 : S 12 = true := h
                      let b22 := bSum hsum 10 12 22 r10 r12
                      let b6 := bHalf hsum 6 12 r12
                      let b39 := bDiff hsum 12 39 10 r12 r10
                      let b26 := bSum hsum 12 14 26 r12 r14
                      let b31 := bSum hsum 12 19 31 r12 r19
                      let b34 := bDiff hsum 19 34 12 r19 r12
                      let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 hr b7 b20 b33 b5 b18)
                      let b25 := bDiff hsum 10 25 35 r10 r35
                      let b16 := bDiff hsum 19 16 35 r19 r35
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 1 hd1 b20 b21 b22 b23 b24 b25 b26 hr b28 b29 b30 b31 b32 b33 b34)
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 8 hd8 b9 b17 b25 b33 b0 b8 b16 b24 b32 hr b7 b15 b23 b31 b39)
                      False.elim (cAP hap 21 9 hd9 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15 b24)
                    | false =>
                      let b12 : S 12 = false := h
                      let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 8 hd8 hr b30 b38 b5 b13 b21 b29 b37 b4 b12 b20 b28 b36 b3 b11)
                      match h : S 16 with
                      | true =>
                        let r16 : S 16 = true := h
                        let b26 := bSum hsum 10 16 26 r10 r16
                        let b6 := bDiff hsum 10 6 16 r10 r16
                        let b35 := bDiff hsum 16 35 10 r16 r10
                        let b39 := bDiff hsum 16 39 14 r16 r14
                        False.elim (cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18)
                      | false =>
                        let b16 : S 16 = false := h
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7 b11 b15)
                        let b39 := bDiff hsum 1 39 40 r1 r40
                        let b26 := bDiff hsum 14 26 40 r14 r40
                        let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 hr b29 b33 b37 b0 b4 b8 b12 b16 b20)
                        let b35 := bSum hsum 10 25 35 r10 r25
                        let b6 := bDiff hsum 19 6 25 r19 r25
                        False.elim (cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18)
                  | false =>
                    let b14 : S 14 = false := h
                    match h : S 26 with
                    | true =>
                      let r26 : S 26 = true := h
                      let b27 := bSum hsum 1 26 27 r1 r26
                      let b25 := bDiff hsum 1 25 26 r1 r26
                      let b36 := bSum hsum 10 26 36 r10 r26
                      let b16 := bDiff hsum 10 16 26 r10 r26
                      let b4 := bSum hsum 19 26 4 r19 r26
                      let b13 := bHalf hsum 13 26 r26
                      let b34 := bDiff hsum 26 34 19 r26 r19
                      let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                      let b40 := bSum hsum 1 39 40 r1 r39
                      let b24 := bSum hsum 26 39 24 r26 r39
                      let b37 := bSum hsum 39 39 37 r39 r39
                      let b12 := bDiff hsum 39 12 10 r39 r10
                      let b28 := bDiff hsum 39 28 26 r39 r26
                      False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                    | false =>
                      let b26 : S 26 = false := h
                      let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32 hr b38 b0 b3)
                      let b36 := bSum hsum 1 35 36 r1 r35
                      let b34 := bDiff hsum 1 34 35 r1 r35
                      let b4 := bSum hsum 10 35 4 r10 r35
                      let b25 := bDiff hsum 10 25 35 r10 r35
                      let b13 := bSum hsum 19 35 13 r19 r35
                      let b16 := bDiff hsum 19 16 35 r19 r35
                      let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                      let b40 := bSum hsum 1 39 40 r1 r39
                      let b33 := bSum hsum 35 39 33 r35 r39
                      let b37 := bSum hsum 39 39 37 r39 r39
                      let b12 := bDiff hsum 39 12 10 r39 r10
                      let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 3 hd3 hr b34 b37 b40 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32)
                      False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
            | false =>
              let b10 : S 10 = false := h
              match h : S 12 with
              | true =>
                let r12 : S 12 = true := h
                let b13 := bSum hsum 1 12 13 r1 r12
                let b11 := bDiff hsum 1 11 12 r1 r12
                let b24 := bSum hsum 12 12 24 r12 r12
                let b6 := bHalf hsum 6 12 r12
                let b31 := bSum hsum 12 19 31 r12 r19
                let b34 := bDiff hsum 19 34 12 r19 r12
                match h : S 3 with
                | true =>
                  let r3 : S 3 = true := h
                  let b4 := bSum hsum 1 3 4 r1 r3
                  let b22 := bHalf hsum 22 3 r3
                  let b39 := bDiff hsum 3 39 1 r3 r1
                  let b9 := bDiff hsum 3 9 12 r3 r12
                  let b16 := bDiff hsum 3 16 19 r3 r19
                  let b32 := bDiff hsum 12 32 3 r12 r3
                  let b25 := bDiff hsum 19 25 3 r19 r3
                  let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 9 hd9 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 hr b38 b6 b15 b24)
                  let b28 := bDiff hsum 1 28 29 r1 r29
                  let b26 := bDiff hsum 3 26 29 r3 r29
                  let b35 := bHalf hsum 35 29 r29
                  let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 hr b0 b5 b10 b15 b20 b25 b30 b35)
                  let b37 := bSum hsum 1 36 37 r1 r36
                  let b33 := bDiff hsum 3 33 36 r3 r36
                  let b14 := bSum hsum 19 36 14 r19 r36
                  let b8 := bDiff hsum 36 8 3 r36 r3
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 3 hd3 b22 b25 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23)
                  let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 4 hd4 b23 hr b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30 b34 b38)
                  False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                | false =>
                  let b3 : S 3 = false := h
                  match h : S 27 with
                  | true =>
                    let r27 : S 27 = true := h
                    let b28 := bSum hsum 1 27 28 r1 r27
                    let b26 := bDiff hsum 1 26 27 r1 r27
                    let b39 := bSum hsum 12 27 39 r12 r27
                    let b8 := bDiff hsum 19 8 27 r19 r27
                    let b33 := bDiff hsum 27 33 19 r27 r19
                    let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 hr b13 b31 b8)
                    let b37 := bSum hsum 1 36 37 r1 r36
                    let b35 := bDiff hsum 1 35 36 r1 r36
                    let b14 := bSum hsum 19 36 14 r19 r36
                    let b22 := bSum hsum 27 36 22 r27 r36
                    let b9 := bDiff hsum 27 9 36 r27 r36
                    let b32 := bDiff hsum 36 32 27 r36 r27
                    let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 hr b32 b35 b38 b0 b3)
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 8 hd8 b24 b32 hr b7 b15 b23 b31 b39 b6 b14 b22 b30 b38 b5 b13)
                    let b4 := bDiff hsum 36 4 40 r36 r40
                    let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 hr b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 7 hd7 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18 hr b32 b39)
                    False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                  | false =>
                    let b27 : S 27 = false := h
                    let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 17 hd17 b31 b7 b24 b0 b17 b34 b10 b27 b3 b20 hr b13 b30 b6 b23)
                    let b36 := bDiff hsum 1 36 37 r1 r37
                    let b8 := bSum hsum 12 37 8 r12 r37
                    let b25 := bDiff hsum 12 25 37 r12 r37
                    let b33 := bSum hsum 37 37 33 r37 r37
                    let b39 := bHalf hsum 39 37 r37
                    let b16 := bDiff hsum 37 16 12 r37 r12
                    let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 9 hd9 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 hr b38 b6 b15 b24)
                    let b28 := bDiff hsum 1 28 29 r1 r29
                    let b35 := bHalf hsum 35 29 r29
                    let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 hr b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                    let b14 := bDiff hsum 12 14 26 r12 r26
                    let b4 := bSum hsum 19 26 4 r19 r26
                    let b22 := bSum hsum 26 37 22 r26 r37
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 6 hd6 b15 b21 b27 b33 b39 b4 b10 b16 b22 b28 b34 hr b5 b11 b17)
                    let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 11 hd11 b0 b11 b22 b33 b3 b14 b25 b36 b6 b17 b28 b39 hr b20 b31)
                    False.elim (cAP hap 11 17 hd17 b11 b28 b4 b21 b38 b14 b31 b7 b24 b0 b17 b34 b10 b27 b3)
              | false =>
                let b12 : S 12 = false := h
                match h : S 25 with
                | true =>
                  let r25 : S 25 = true := h
                  let b26 := bSum hsum 1 25 26 r1 r25
                  let b24 := bDiff hsum 1 24 25 r1 r25
                  let b3 := bSum hsum 19 25 3 r19 r25
                  let b6 := bDiff hsum 19 6 25 r19 r25
                  let b9 := bSum hsum 25 25 9 r25 r25
                  let b33 := bHalf hsum 33 25 r25
                  let b35 := bDiff hsum 25 35 19 r25 r19
                  match h : S 29 with
                  | true =>
                    let r29 : S 29 = true := h
                    let b28 := bDiff hsum 1 28 29 r1 r29
                    let b13 := bSum hsum 25 29 13 r25 r29
                    let b4 := bDiff hsum 25 4 29 r25 r29
                    let b31 := bDiff hsum 29 31 19 r29 r19
                    let b37 := bDiff hsum 29 37 25 r29 r25
                    match h : S 27 with
                    | true =>
                      let r27 : S 27 = true := h
                      let b8 := bDiff hsum 19 8 27 r19 r27
                      let b11 := bSum hsum 25 27 11 r25 r27
                      let b34 := bHalf hsum 34 27 r27
                      let b39 := bDiff hsum 27 39 25 r27 r25
                      let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 34 5 hd5 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 hr)
                      let b36 := bDiff hsum 27 36 22 r27 r22
                      let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 hr b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                      let b32 := bSum hsum 16 16 32 r16 r16
                      False.elim (cAP hap 32 13 hd13 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9)
                    | false =>
                      let b27 : S 27 = false := h
                      let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 32 3 hd3 hr b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30 b33)
                      let b16 := bSum hsum 25 32 16 r25 r32
                      let b34 := bDiff hsum 32 34 25 r32 r25
                      let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 3 hd3 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30 b33 hr)
                      let b14 := bSum hsum 19 36 14 r19 r36
                      let b11 := bDiff hsum 25 11 36 r25 r36
                      let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                      let b40 := bSum hsum 8 32 40 r8 r32
                      False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                  | false =>
                    let b29 : S 29 = false := h
                    let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 hr b35 b38 b0 b3 b6 b9 b12 b15 b18)
                    let b31 := bDiff hsum 1 31 32 r1 r32
                    let b13 := bDiff hsum 19 13 32 r19 r32
                    let b16 := bSum hsum 25 32 16 r25 r32
                    let b28 := bDiff hsum 32 28 19 r32 r19
                    let b34 := bDiff hsum 32 34 25 r32 r25
                    match h : S 27 with
                    | true =>
                      let r27 : S 27 = true := h
                      let b8 := bDiff hsum 19 8 27 r19 r27
                      let b11 := bSum hsum 25 27 11 r25 r27
                      let b39 := bDiff hsum 27 39 25 r27 r25
                      let b36 := bDiff hsum 32 36 27 r32 r27
                      False.elim (cAP hap 24 5 hd5 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12)
                    | false =>
                      let b27 : S 27 = false := h
                      let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 3 hd3 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30 b33 hr)
                      let b37 := bSum hsum 1 36 37 r1 r36
                      let b14 := bSum hsum 19 36 14 r19 r36
                      let b11 := bDiff hsum 25 11 36 r25 r36
                      let b4 := bDiff hsum 32 4 36 r32 r36
                      let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                      let b40 := bSum hsum 8 32 40 r8 r32
                      let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 6 hd6 b4 b10 b16 hr b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 b6)
                      False.elim (cAP hap 28 6 hd6 b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 b6 b12 b18 b24 b30)
                | false =>
                  let b25 : S 25 = false := h
                  match h : S 28 with
                  | true =>
                    let r28 : S 28 = true := h
                    let b29 := bSum hsum 1 28 29 r1 r28
                    let b27 := bDiff hsum 1 27 28 r1 r28
                    let b6 := bSum hsum 19 28 6 r19 r28
                    let b9 := bDiff hsum 19 9 28 r19 r28
                    let b14 := bHalf hsum 14 28 r28
                    let b32 := bDiff hsum 28 32 19 r28 r19
                    match h : S 3 with
                    | true =>
                      let r3 : S 3 = true := h
                      let b4 := bSum hsum 1 3 4 r1 r3
                      let b22 := bHalf hsum 22 3 r3
                      let b39 := bDiff hsum 3 39 1 r3 r1
                      let b16 := bDiff hsum 3 16 19 r3 r19
                      let b31 := bSum hsum 3 28 31 r3 r28
                      let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 hr b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                      let b35 := bSum hsum 1 34 35 r1 r34
                      let b33 := bDiff hsum 1 33 34 r1 r34
                      let b37 := bSum hsum 3 34 37 r3 r34
                      let b8 := bDiff hsum 34 8 1 r34 r1
                      let b26 := bDiff hsum 34 26 19 r34 r19
                      False.elim (cAP hap 21 2 hd2 b21 b23 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8)
                    | false =>
                      let b3 : S 3 = false := h
                      match h : S 26 with
                      | true =>
                        let r26 : S 26 = true := h
                        let b4 := bSum hsum 19 26 4 r19 r26
                        let b11 := bSum hsum 26 26 11 r26 r26
                        let b13 := bHalf hsum 13 26 r26
                        let b16 := bDiff hsum 26 16 1 r26 r1
                        let b34 := bDiff hsum 26 34 19 r26 r19
                        let b39 := bDiff hsum 28 39 26 r28 r26
                        let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                        let b36 := bSum hsum 8 28 36 r8 r28
                        False.elim (cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                      | false =>
                        let b26 : S 26 = false := h
                        let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 3 hd3 b14 b17 b20 b23 b26 b29 b32 hr b38 b0 b3 b6 b9 b12 b15)
                        let b36 := bSum hsum 1 35 36 r1 r35
                        let b34 := bDiff hsum 1 34 35 r1 r35
                        let b13 := bSum hsum 19 35 13 r19 r35
                        let b16 := bDiff hsum 19 16 35 r19 r35
                        let b22 := bSum hsum 28 35 22 r28 r35
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b11 := bDiff hsum 28 11 39 r28 r39
                        let b33 := bSum hsum 35 39 33 r35 r39
                        let b4 := bDiff hsum 35 4 39 r35 r39
                        let b37 := bSum hsum 39 39 37 r39 r39
                        let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                        let b31 := bDiff hsum 8 31 39 r8 r39
                        let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 hr b31 b38 b4 b11 b18)
                        False.elim (cAP hap 37 9 hd9 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13 b22 b31 b40)
                  | false =>
                    let b28 : S 28 = false := h
                    let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 18 hd18 b12 b30 b7 b25 b2 b20 b38 b15 hr b10 b28 b5 b23 b0 b18)
                    let b34 := bSum hsum 1 33 34 r1 r33
                    let b32 := bDiff hsum 1 32 33 r1 r33
                    let b11 := bSum hsum 19 33 11 r19 r33
                    let b14 := bDiff hsum 19 14 33 r19 r33
                    let b37 := bHalf hsum 37 33 r33
                    let b9 := bDiff hsum 33 9 1 r33 r1
                    let b27 := bDiff hsum 33 27 19 r33 r19
                    match h : S 16 with
                    | true =>
                      let r16 : S 16 = true := h
                      let b8 := bHalf hsum 8 16 r16
                      let b26 := bDiff hsum 16 26 1 r16 r1
                      let b35 := bSum hsum 16 19 35 r16 r19
                      let b3 := bDiff hsum 16 3 19 r16 r19
                      let b24 := bDiff hsum 33 24 16 r33 r16
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 hr b32 b35 b38 b0 b3)
                      let b4 := bSum hsum 16 29 4 r16 r29
                      let b13 := bDiff hsum 16 13 29 r16 r29
                      let b31 := bDiff hsum 29 31 19 r29 r19
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 3 hd3 b25 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23 b26)
                      let b39 := bDiff hsum 1 39 40 r1 r40
                      False.elim (cAP hap 25 6 hd6 b25 b31 b37 b2 b8 b14 b20 b26 b32 b38 b3 b9 b15 b21 b27)
                    | false =>
                      let b16 : S 16 = false := h
                      let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 hr b14 b30 b5 b21)
                      let b40 := bSum hsum 1 39 40 r1 r39
                      let b31 := bSum hsum 33 39 31 r33 r39
                      let b6 := bDiff hsum 33 6 39 r33 r39
                      let b3 := bDiff hsum 39 3 1 r39 r1
                      let b35 := bDiff hsum 39 35 33 r39 r33
                      let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 b12 b31 b9 b28 b6 b25 b3 hr)
                      let b24 := bDiff hsum 39 24 22 r39 r22
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 3 hd3 hr b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30)
                      let b13 := bDiff hsum 29 13 1 r29 r1
                      let b4 := bDiff hsum 29 4 33 r29 r33
                      let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16)
                      False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
      | false =>
        let b19 : S 19 = false := h
        match h : S 23 with
        | true =>
          let r23 : S 23 = true := h
          let b24 := bSum hsum 1 23 24 r1 r23
          let b22 := bDiff hsum 1 22 23 r1 r23
          let b5 := bSum hsum 23 23 5 r23 r23
          let b32 := bHalf hsum 32 23 r23
          match h : S 8 with
          | true =>
            let r8 : S 8 = true := h
            let b9 := bSum hsum 1 8 9 r1 r8
            let b7 := bDiff hsum 1 7 8 r1 r8
            let b16 := bSum hsum 8 8 16 r8 r8
            let b4 := bHalf hsum 4 8 r8
            let b34 := bDiff hsum 8 34 1 r8 r1
            let b31 := bSum hsum 8 23 31 r8 r23
            let b26 := bDiff hsum 23 26 8 r23 r8
            match h : S 12 with
            | true =>
              let r12 : S 12 = true := h
              let b13 := bSum hsum 1 12 13 r1 r12
              let b11 := bDiff hsum 1 11 12 r1 r12
              let b20 := bSum hsum 8 12 20 r8 r12
              let b6 := bHalf hsum 6 12 r12
              let b30 := bDiff hsum 12 30 1 r12 r1
              let b37 := bDiff hsum 12 37 8 r12 r8
              let b35 := bSum hsum 12 23 35 r12 r23
              match h : S 28 with
              | true =>
                let r28 : S 28 = true := h
                let b29 := bSum hsum 1 28 29 r1 r28
                let b27 := bDiff hsum 1 27 28 r1 r28
                let b36 := bSum hsum 8 28 36 r8 r28
                let b40 := bSum hsum 12 28 40 r12 r28
                let b10 := bSum hsum 23 28 10 r23 r28
                let b14 := bHalf hsum 14 28 r28
                let b25 := bDiff hsum 28 25 12 r28 r12
                False.elim (cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 b40 b4 b9 b14 b19 b24 b29)
              | false =>
                let b28 : S 28 = false := h
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 hr b11 b24 b37 b9 b22 b35 b7 b20)
                let b40 := bSum hsum 1 39 40 r1 r39
                let b38 := bDiff hsum 1 38 39 r1 r39
                let b10 := bSum hsum 12 39 10 r12 r39
                let b27 := bDiff hsum 12 27 39 r12 r39
                let b3 := bDiff hsum 39 3 1 r39 r1
                let b14 := bDiff hsum 39 14 12 r39 r12
                let b25 := bDiff hsum 39 25 23 r39 r23
                False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
            | false =>
              let b12 : S 12 = false := h
              match h : S 14 with
              | true =>
                let r14 : S 14 = true := h
                let b13 := bDiff hsum 1 13 14 r1 r14
                let b6 := bDiff hsum 8 6 14 r8 r14
                let b28 := bSum hsum 14 14 28 r14 r14
                let b35 := bDiff hsum 14 35 8 r14 r8
                let b37 := bSum hsum 14 23 37 r14 r23
                match h : S 30 with
                | true =>
                  let r30 : S 30 = true := h
                  let b29 := bDiff hsum 1 29 30 r1 r30
                  let b38 := bSum hsum 8 30 38 r8 r30
                  let b3 := bSum hsum 14 30 3 r14 r30
                  let b25 := bDiff hsum 30 25 14 r30 r14
                  let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 19 hd19 b6 b25 b3 b22 b0 b19 b38 b16 b35 b13 b32 hr b29 b7 b26)
                  let b11 := bSum hsum 1 10 11 r1 r10
                  let b18 := bSum hsum 8 10 18 r8 r10
                  let b20 := bSum hsum 10 10 20 r10 r10
                  let b39 := bDiff hsum 10 39 8 r10 r8
                  let b33 := bSum hsum 10 23 33 r10 r23
                  let b40 := bSum hsum 10 30 40 r10 r30
                  let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 3 hd3 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 hr)
                  False.elim (cAP hap 4 7 hd7 b4 b11 b18 b25 b32 b39 b5 b12 b19 b26 b33 b40 b6 b13 b20)
                | false =>
                  let b30 : S 30 = false := h
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 13 hd13 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr)
                  let b40 := bSum hsum 1 39 40 r1 r39
                  let b38 := bDiff hsum 1 38 39 r1 r39
                  let b25 := bDiff hsum 14 25 39 r14 r39
                  let b3 := bDiff hsum 39 3 1 r39 r1
                  let b10 := bDiff hsum 39 10 8 r39 r8
                  False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
              | false =>
                let b14 : S 14 = false := h
                match h : S 29 with
                | true =>
                  let r29 : S 29 = true := h
                  let b30 := bSum hsum 1 29 30 r1 r29
                  let b28 := bDiff hsum 1 28 29 r1 r29
                  let b37 := bSum hsum 8 29 37 r8 r29
                  let b11 := bSum hsum 23 29 11 r23 r29
                  let b6 := bDiff hsum 23 6 29 r23 r29
                  let b35 := bHalf hsum 35 29 r29
                  let b13 := bDiff hsum 29 13 1 r29 r1
                  let b20 := bDiff hsum 29 20 8 r29 r8
                  let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 hr b11 b24 b37 b9 b22 b35 b7 b20)
                  let b40 := bSum hsum 1 39 40 r1 r39
                  let b38 := bDiff hsum 1 38 39 r1 r39
                  let b27 := bSum hsum 29 39 27 r29 r39
                  let b10 := bDiff hsum 29 10 39 r29 r39
                  let b3 := bDiff hsum 39 3 1 r39 r1
                  let b25 := bDiff hsum 39 25 23 r39 r23
                  False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                | false =>
                  let b29 : S 29 = false := h
                  let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 12 hd12 b22 b34 b5 b17 b29 b0 b12 b24 hr b7 b19 b31 b2 b14 b26)
                  let b37 := bSum hsum 1 36 37 r1 r36
                  let b35 := bDiff hsum 1 35 36 r1 r36
                  let b3 := bSum hsum 8 36 3 r8 r36
                  let b28 := bDiff hsum 8 28 36 r8 r36
                  let b18 := bSum hsum 23 36 18 r23 r36
                  let b13 := bDiff hsum 23 13 36 r23 r36
                  let b6 := bDiff hsum 36 6 1 r36 r1
                  match h : S 27 with
                  | true =>
                    let r27 : S 27 = true := h
                    match h : S 10 with
                    | true =>
                      let r10 : S 10 = true := h
                      let b11 := bSum hsum 1 10 11 r1 r10
                      let b20 := bSum hsum 10 10 20 r10 r10
                      let b39 := bDiff hsum 10 39 8 r10 r8
                      let b33 := bSum hsum 10 23 33 r10 r23
                      False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                    | false =>
                      let b10 : S 10 = false := h
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 11 hd11 b4 b15 b26 b37 b7 b18 b29 hr b10 b21 b32 b2 b13 b24 b35)
                      let b39 := bDiff hsum 1 39 40 r1 r40
                      let b20 := bHalf hsum 20 40 r40
                      let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 b39 hr b24 b37 b9 b22 b35 b7 b20)
                      let b38 := bDiff hsum 11 38 8 r11 r8
                      let b25 := bDiff hsum 11 25 36 r11 r36
                      let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 8 hd8 b31 b39 b6 b14 b22 hr b38 b5 b13 b21 b29 b37 b4 b12 b20)
                      let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 14 hd14 b3 b17 b31 b4 b18 b32 b5 b19 hr b6 b20 b34 b7 b21 b35)
                      False.elim (cAP hap 16 15 hd15 b16 b31 b5 b20 b35 b9 b24 b39 b13 b28 b2 b17 b32 b6 b21)
                  | false =>
                    let b27 : S 27 = false := h
                    let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 3 hd3 b26 b29 b32 b35 hr b0 b3 b6 b9 b12 b15 b18 b21 b24 b27)
                    let b39 := bSum hsum 1 38 39 r1 r38
                    let b30 := bDiff hsum 8 30 38 r8 r38
                    let b20 := bSum hsum 23 38 20 r23 r38
                    let b33 := bSum hsum 36 38 33 r36 r38
                    let b11 := bDiff hsum 38 11 8 r38 r8
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 7 hd7 b5 b12 b19 b26 b33 hr b6 b13 b20 b27 b34 b0 b7 b14 b21)
                    let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 9 hd9 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 hr b34 b2 b11 b20)
                    let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 12 hd12 b20 b32 b3 b15 b27 b39 hr b22 b34 b5 b17 b29 b0 b12 b24)
                    False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
          | false =>
            let b8 : S 8 = false := h
            match h : S 10 with
            | true =>
              let r10 : S 10 = true := h
              let b11 := bSum hsum 1 10 11 r1 r10
              let b9 := bDiff hsum 1 9 10 r1 r10
              let b20 := bSum hsum 10 10 20 r10 r10
              let b33 := bSum hsum 10 23 33 r10 r23
              let b13 := bDiff hsum 10 13 23 r10 r23
              let b28 := bDiff hsum 23 28 10 r23 r10
              match h : S 16 with
              | true =>
                let r16 : S 16 = true := h
                let b26 := bSum hsum 10 16 26 r10 r16
                let b6 := bDiff hsum 10 6 16 r10 r16
                let b35 := bDiff hsum 16 35 10 r16 r10
                let b39 := bSum hsum 16 23 39 r16 r23
                let b7 := bDiff hsum 16 7 23 r16 r23
                let b34 := bDiff hsum 23 34 16 r23 r16
                let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 b39 b11 b24 hr b9 b22 b35 b7 b20)
                let b38 := bSum hsum 1 37 38 r1 r37
                let b36 := bDiff hsum 1 36 37 r1 r37
                let b27 := bDiff hsum 10 27 37 r10 r37
                let b12 := bSum hsum 16 37 12 r16 r37
                let b14 := bDiff hsum 23 14 37 r23 r37
                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 7 hd7 b5 b12 b19 b26 b33 hr b6 b13 b20 b27 b34 b0 b7 b14 b21)
                let b30 := bDiff hsum 10 30 40 r10 r40
                let b3 := bDiff hsum 37 3 40 r37 r40
                let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 32 3 hd3 b32 b35 b38 b0 b3 b6 b9 b12 b15 hr b21 b24 b27 b30 b33)
                let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 6 hd6 b2 b8 b14 b20 b26 b32 b38 b3 b9 b15 b21 b27 b33 b39 hr)
                let b29 := bDiff hsum 16 29 4 r16 r4
                let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 11 hd11 b8 b19 b30 b0 b11 b22 b33 b3 b14 hr b36 b6 b17 b28 b39)
                let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 b24 b36 b7 b19 hr b2 b14 b26 b38 b9)
                eq_of_all b0 r1 b2 b3 r4 b5 b6 b7 b8 b9 r10 b11 b12 b13 b14 b15 r16 b17 r18 b19 b20 b21 b22 r23 b24 r25 b26 b27 b28 b29 b30 r31 b32 b33 b34 b35 b36 r37 b38 b39 r40
              | false =>
                let b16 : S 16 = false := h
                match h : S 27 with
                | true =>
                  let r27 : S 27 = true := h
                  let b26 := bDiff hsum 1 26 27 r1 r27
                  let b37 := bSum hsum 10 27 37 r10 r27
                  let b4 := bDiff hsum 23 4 27 r23 r27
                  let b34 := bHalf hsum 34 27 r27
                  match h : S 30 with
                  | true =>
                    let r30 : S 30 = true := h
                    let b31 := bSum hsum 1 30 31 r1 r30
                    let b29 := bDiff hsum 1 29 30 r1 r30
                    let b40 := bSum hsum 10 30 40 r10 r30
                    let b12 := bSum hsum 23 30 12 r23 r30
                    let b7 := bDiff hsum 23 7 30 r23 r30
                    let b3 := bDiff hsum 27 3 30 r27 r30
                    let b38 := bDiff hsum 30 38 27 r30 r27
                    let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 hr b40 b3 b7 b11 b15)
                    let b35 := bDiff hsum 1 35 36 r1 r36
                    let b18 := bSum hsum 23 36 18 r23 r36
                    let b25 := bSum hsum 30 36 25 r30 r36
                    let b6 := bDiff hsum 30 6 36 r30 r36
                    let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 3 hd3 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11 hr)
                    False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                  | false =>
                    let b30 : S 30 = false := h
                    let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 13 hd13 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr b11 b24 b37 b9 b22)
                    let b40 := bSum hsum 1 39 40 r1 r39
                    let b38 := bDiff hsum 1 38 39 r1 r39
                    let b29 := bDiff hsum 10 29 39 r10 r39
                    let b25 := bSum hsum 27 39 25 r27 r39
                    let b12 := bDiff hsum 27 12 39 r27 r39
                    let b3 := bDiff hsum 39 3 1 r39 r1
                    False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                | false =>
                  let b27 : S 27 = false := h
                  match h : S 30 with
                  | true =>
                    let r30 : S 30 = true := h
                    let b31 := bSum hsum 1 30 31 r1 r30
                    let b29 := bDiff hsum 1 29 30 r1 r30
                    let b40 := bSum hsum 10 30 40 r10 r30
                    let b12 := bSum hsum 23 30 12 r23 r30
                    let b7 := bDiff hsum 23 7 30 r23 r30
                    let b34 := bDiff hsum 30 34 23 r30 r23
                    match h : S 18 with
                    | true =>
                      let r18 : S 18 = true := h
                      let b36 := bSum hsum 18 18 36 r18 r18
                      match h : S 3 with
                      | true =>
                        let r3 : S 3 = true := h
                        let b4 := bSum hsum 1 3 4 r1 r3
                        let b6 := bSum hsum 3 3 6 r3 r3
                        let b39 := bDiff hsum 3 39 1 r3 r1
                        let b26 := bSum hsum 3 23 26 r3 r23
                        let b14 := bDiff hsum 30 14 3 r30 r3
                        False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
                      | false =>
                        let b3 : S 3 = false := h
                        let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 hr b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                        let b38 := bDiff hsum 4 38 1 r4 r1
                        let b14 := bSum hsum 4 10 14 r4 r10
                        let b6 := bDiff hsum 4 6 10 r4 r10
                        let b26 := bDiff hsum 4 26 30 r4 r30
                        let b35 := bDiff hsum 10 35 4 r10 r4
                        let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 6 hd6 b31 hr b2 b8 b14 b20 b26 b32 b38 b3 b9 b15 b21 b27 b33)
                        let b39 := bHalf hsum 39 37 r37
                        False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
                    | false =>
                      let b18 : S 18 = false := h
                      let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 19 hd19 b8 b27 b5 b24 b2 b21 b40 b18 hr b15 b34 b12 b31 b9 b28)
                      let b38 := bSum hsum 1 37 38 r1 r37
                      let b36 := bDiff hsum 1 36 37 r1 r37
                      let b6 := bSum hsum 10 37 6 r10 r37
                      let b14 := bDiff hsum 23 14 37 r23 r37
                      let b26 := bSum hsum 30 37 26 r30 r37
                      let b39 := bHalf hsum 39 37 r37
                      False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
                  | false =>
                    let b30 : S 30 = false := h
                    match h : S 35 with
                    | true =>
                      let r35 : S 35 = true := h
                      let b36 := bSum hsum 1 35 36 r1 r35
                      let b34 := bDiff hsum 1 34 35 r1 r35
                      let b4 := bSum hsum 10 35 4 r10 r35
                      let b25 := bDiff hsum 10 25 35 r10 r35
                      let b12 := bDiff hsum 23 12 35 r23 r35
                      let b29 := bSum hsum 35 35 29 r35 r35
                      let b38 := bHalf hsum 38 35 r35
                      let b7 := bDiff hsum 35 7 1 r35 r1
                      let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 hr b0 b4 b8 b12 b16 b20)
                      let b6 := bSum hsum 10 37 6 r10 r37
                      let b14 := bDiff hsum 23 14 37 r23 r37
                      let b31 := bSum hsum 35 37 31 r35 r37
                      let b39 := bHalf hsum 39 37 r37
                      let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 9 hd9 hr b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                      let b26 := bSum hsum 3 23 26 r3 r23
                      let b40 := bSum hsum 3 37 40 r3 r37
                      let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 2 hd2 b12 b14 b16 hr b20 b22 b24 b26 b28 b30 b32 b34 b36 b38 b40)
                      False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
                    | false =>
                      let b35 : S 35 = false := h
                      let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 b24 b35 b5 b16 b27 hr b8 b19 b30 b0 b11 b22 b33)
                      let b39 := bSum hsum 1 38 39 r1 r38
                      let b37 := bDiff hsum 1 37 38 r1 r38
                      let b7 := bSum hsum 10 38 7 r10 r38
                      let b4 := bDiff hsum 38 4 1 r38 r1
                      let b26 := bDiff hsum 38 26 23 r38 r23
                      let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 hr)
                      let b36 := bSum hsum 18 18 36 r18 r18
                      False.elim (cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20)
            | false =>
              let b10 : S 10 = false := h
              match h : S 13 with
              | true =>
                let r13 : S 13 = true := h
                let b14 := bSum hsum 1 13 14 r1 r13
                let b12 := bDiff hsum 1 12 13 r1 r13
                let b26 := bSum hsum 13 13 26 r13 r13
                let b27 := bHalf hsum 27 13 r13
                let b29 := bDiff hsum 13 29 1 r13 r1
                let b36 := bSum hsum 13 23 36 r13 r23
                let b31 := bDiff hsum 23 31 13 r23 r13
                match h : S 7 with
                | true =>
                  let r7 : S 7 = true := h
                  let b6 := bDiff hsum 1 6 7 r1 r7
                  let b35 := bDiff hsum 7 35 1 r7 r1
                  let b20 := bSum hsum 7 13 20 r7 r13
                  let b30 := bSum hsum 7 23 30 r7 r23
                  let b16 := bDiff hsum 7 16 23 r7 r23
                  let b25 := bDiff hsum 23 25 7 r23 r7
                  let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 hr b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                  let b18 := bSum hsum 7 11 18 r7 r11
                  let b4 := bDiff hsum 7 4 11 r7 r11
                  let b37 := bDiff hsum 11 37 7 r11 r7
                  let b34 := bSum hsum 11 23 34 r11 r23
                  let b39 := bDiff hsum 13 39 11 r13 r11
                  let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26 hr)
                  let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 2 hd2 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6 b8 b10 b12)
                  let b40 := bSum hsum 7 33 40 r7 r33
                  let b3 := bSum hsum 11 33 3 r11 r33
                  let b9 := bDiff hsum 33 9 1 r33 r1
                  False.elim (cAP hap 35 2 hd2 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22)
                | false =>
                  let b7 : S 7 = false := h
                  let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 12 hd12 b10 b22 hr b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2 b14)
                  let b35 := bSum hsum 1 34 35 r1 r34
                  let b33 := bDiff hsum 1 33 34 r1 r34
                  let b6 := bSum hsum 13 34 6 r13 r34
                  let b16 := bSum hsum 23 34 16 r23 r34
                  let b11 := bDiff hsum 23 11 34 r23 r34
                  let b20 := bDiff hsum 34 20 13 r34 r13
                  let b30 := bDiff hsum 34 30 23 r34 r23
                  let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 hr b30 b35)
                  let b38 := bSum hsum 13 25 38 r13 r25
                  let b9 := bSum hsum 25 25 9 r25 r25
                  let b39 := bDiff hsum 25 39 23 r25 r23
                  let b18 := bSum hsum 25 34 18 r25 r34
                  let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 39 2 hd2 b39 b0 b2 hr b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26)
                  let b3 := bDiff hsum 1 3 4 r1 r4
                  False.elim (cAP hap 26 3 hd3 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27)
              | false =>
                let b13 : S 13 = false := h
                match h : S 16 with
                | true =>
                  let r16 : S 16 = true := h
                  let b26 := bDiff hsum 16 26 1 r16 r1
                  let b39 := bSum hsum 16 23 39 r16 r23
                  let b7 := bDiff hsum 16 7 23 r16 r23
                  let b34 := bDiff hsum 23 34 16 r23 r16
                  match h : S 12 with
                  | true =>
                    let r12 : S 12 = true := h
                    let b11 := bDiff hsum 1 11 12 r1 r12
                    let b6 := bHalf hsum 6 12 r12
                    let b30 := bDiff hsum 12 30 1 r12 r1
                    let b28 := bSum hsum 12 16 28 r12 r16
                    let b4 := bDiff hsum 12 4 16 r12 r16
                    let b35 := bSum hsum 12 23 35 r12 r23
                    let b37 := bDiff hsum 16 37 12 r16 r12
                    let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 13 hd13 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 hr b22)
                    let b18 := bSum hsum 9 9 18 r9 r9
                    let b25 := bHalf hsum 25 9 r9
                    let b33 := bDiff hsum 9 33 1 r9 r1
                    let b3 := bDiff hsum 9 3 12 r9 r12
                    let b14 := bDiff hsum 9 14 23 r9 r23
                    let b38 := bDiff hsum 12 38 9 r12 r9
                    let b27 := bDiff hsum 23 27 9 r23 r9
                    let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 30 7 hd7 b30 b37 b3 b10 b17 b24 hr b38 b4 b11 b18 b25 b32 b39 b5)
                    let b40 := bSum hsum 9 31 40 r9 r31
                    let b36 := bHalf hsum 36 31 r31
                    let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 7 hd7 b19 b26 b33 b40 b6 b13 hr b27 b34 b0 b7 b14 b21 b28 b35)
                    let b29 := bSum hsum 9 20 29 r9 r20
                    False.elim (cAP hap 4 11 hd11 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2 b13 b24 b35)
                  | false =>
                    let b12 : S 12 = false := h
                    match h : S 27 with
                    | true =>
                      let r27 : S 27 = true := h
                      let b28 := bSum hsum 1 27 28 r1 r27
                      let b11 := bDiff hsum 16 11 27 r16 r27
                      let b9 := bSum hsum 23 27 9 r23 r27
                      let b4 := bDiff hsum 23 4 27 r23 r27
                      let b30 := bDiff hsum 27 30 16 r27 r16
                      let b37 := bDiff hsum 27 37 23 r27 r23
                      False.elim (cAP hap 4 13 hd13 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9 b22)
                    | false =>
                      let b27 : S 27 = false := h
                      match h : S 29 with
                      | true =>
                        let r29 : S 29 = true := h
                        let b30 := bSum hsum 1 29 30 r1 r29
                        let b28 := bDiff hsum 1 28 29 r1 r29
                        let b4 := bSum hsum 16 29 4 r16 r29
                        let b11 := bSum hsum 23 29 11 r23 r29
                        let b6 := bDiff hsum 23 6 29 r23 r29
                        let b35 := bHalf hsum 35 29 r29
                        False.elim (cAP hap 6 13 hd13 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24)
                      | false =>
                        let b29 : S 29 = false := h
                        let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 12 hd12 b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 hr b7 b19)
                        let b37 := bSum hsum 1 36 37 r1 r36
                        let b35 := bDiff hsum 1 35 36 r1 r36
                        let b11 := bSum hsum 16 36 11 r16 r36
                        let b20 := bDiff hsum 16 20 36 r16 r36
                        let b18 := bSum hsum 23 36 18 r23 r36
                        let b31 := bSum hsum 36 36 31 r36 r36
                        let b6 := bDiff hsum 36 6 1 r36 r1
                        let b28 := bDiff hsum 36 28 23 r36 r23
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 11 hd11 b15 b26 b37 b7 b18 b29 hr b10 b21 b32 b2 b13 b24 b35 b5)
                        let b4 := bDiff hsum 36 4 40 r36 r40
                        let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 12 hd12 b8 b20 b32 hr b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12)
                        let b33 := bDiff hsum 3 33 36 r3 r36
                        let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 2 hd2 hr b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12)
                        let b9 := bDiff hsum 16 9 25 r16 r25
                        let b30 := bDiff hsum 36 30 25 r36 r25
                        let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 hr)
                        False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                | false =>
                  let b16 : S 16 = false := h
                  match h : S 27 with
                  | true =>
                    let r27 : S 27 = true := h
                    let b28 := bSum hsum 1 27 28 r1 r27
                    let b26 := bDiff hsum 1 26 27 r1 r27
                    let b9 := bSum hsum 23 27 9 r23 r27
                    let b4 := bDiff hsum 23 4 27 r23 r27
                    let b34 := bHalf hsum 34 27 r27
                    let b37 := bDiff hsum 27 37 23 r27 r23
                    match h : S 6 with
                    | true =>
                      let r6 : S 6 = true := h
                      let b7 := bSum hsum 1 6 7 r1 r6
                      let b12 := bSum hsum 6 6 12 r6 r6
                      let b3 := bHalf hsum 3 6 r6
                      let b36 := bDiff hsum 6 36 1 r6 r1
                      let b29 := bSum hsum 6 23 29 r6 r23
                      let b33 := bSum hsum 6 27 33 r6 r27
                      let b20 := bDiff hsum 27 20 6 r27 r6
                      let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 hr b29 b33 b37 b0 b4 b8 b12 b16 b20)
                      let b31 := bSum hsum 6 25 31 r6 r25
                      let b39 := bDiff hsum 25 39 23 r25 r23
                      let b11 := bSum hsum 25 27 11 r25 r27
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7 b11 b15)
                      let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 12 hd12 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2 hr)
                      let b30 := bDiff hsum 25 30 14 r25 r14
                      let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 8 hd8 b22 b30 hr b5 b13 b21 b29 b37 b4 b12 b20 b28 b36 b3 b11)
                      let b35 := bSum hsum 38 38 35 r38 r38
                      False.elim (cAP hap 39 12 hd12 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2)
                    | false =>
                      let b6 : S 6 = false := h
                      let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 13 hd13 b8 b21 b34 b6 b19 b32 b4 b17 hr b2 b15 b28 b0 b13 b26)
                      let b31 := bSum hsum 1 30 31 r1 r30
                      let b29 := bDiff hsum 1 29 30 r1 r30
                      let b12 := bSum hsum 23 30 12 r23 r30
                      let b7 := bDiff hsum 23 7 30 r23 r30
                      let b3 := bDiff hsum 27 3 30 r27 r30
                      let b38 := bDiff hsum 30 38 27 r30 r27
                      let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 37 19 hd19 b37 b15 b34 b12 b31 b9 b28 b6 hr b3 b22 b0 b19 b38 b16)
                      let b33 := bHalf hsum 33 25 r25
                      let b39 := bDiff hsum 25 39 23 r25 r23
                      let b11 := bSum hsum 25 27 11 r25 r27
                      let b14 := bSum hsum 25 30 14 r25 r30
                      let b36 := bDiff hsum 30 36 25 r30 r25
                      False.elim (cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16)
                  | false =>
                    let b27 : S 27 = false := h
                    match h : S 30 with
                    | true =>
                      let r30 : S 30 = true := h
                      let b31 := bSum hsum 1 30 31 r1 r30
                      let b29 := bDiff hsum 1 29 30 r1 r30
                      let b12 := bSum hsum 23 30 12 r23 r30
                      let b7 := bDiff hsum 23 7 30 r23 r30
                      let b34 := bDiff hsum 30 34 23 r30 r23
                      match h : S 14 with
                      | true =>
                        let r14 : S 14 = true := h
                        let b28 := bSum hsum 14 14 28 r14 r14
                        let b37 := bSum hsum 14 23 37 r14 r23
                        let b9 := bDiff hsum 14 9 23 r14 r23
                        let b3 := bSum hsum 14 30 3 r14 r30
                        let b25 := bDiff hsum 30 25 14 r30 r14
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 hr b2 b5 b8)
                        let b39 := bDiff hsum 1 39 40 r1 r40
                        let b26 := bDiff hsum 14 26 40 r14 r40
                        let b20 := bHalf hsum 20 40 r40
                        let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 hr b7)
                        let b35 := bDiff hsum 1 35 36 r1 r36
                        let b18 := bSum hsum 23 36 18 r23 r36
                        let b6 := bDiff hsum 30 6 36 r30 r36
                        let b4 := bDiff hsum 36 4 40 r36 r40
                        let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 2 hd2 b25 b27 b29 b31 hr b35 b37 b39 b0 b2 b4 b6 b8 b10 b12)
                        let b38 := bDiff hsum 33 38 30 r33 r30
                        False.elim (cAP hap 26 3 hd3 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27)
                      | false =>
                        let b14 : S 14 = false := h
                        let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 12 hd12 b10 b22 b34 b5 b17 b29 b0 b12 b24 hr b7 b19 b31 b2 b14)
                        let b37 := bSum hsum 1 36 37 r1 r36
                        let b35 := bDiff hsum 1 35 36 r1 r36
                        let b18 := bSum hsum 23 36 18 r23 r36
                        let b25 := bSum hsum 30 36 25 r30 r36
                        let b6 := bDiff hsum 30 6 36 r30 r36
                        let b28 := bDiff hsum 36 28 23 r36 r23
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 hr b2 b5 b8)
                        let b39 := bDiff hsum 1 39 40 r1 r40
                        let b4 := bDiff hsum 36 4 40 r36 r40
                        let b20 := bHalf hsum 20 40 r40
                        let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 hr b28)
                        let b3 := bDiff hsum 23 3 26 r23 r26
                        let b11 := bSum hsum 26 26 11 r26 r26
                        let b38 := bDiff hsum 26 38 23 r26 r23
                        let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 hr b10 b11 b12 b13 b14 b15 b16)
                        let b33 := bDiff hsum 9 33 1 r9 r1
                        False.elim (cAP hap 25 2 hd2 b25 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12)
                    | false =>
                      let b30 : S 30 = false := h
                      match h : S 35 with
                      | true =>
                        let r35 : S 35 = true := h
                        let b36 := bSum hsum 1 35 36 r1 r35
                        let b34 := bDiff hsum 1 34 35 r1 r35
                        let b12 := bDiff hsum 23 12 35 r23 r35
                        let b29 := bSum hsum 35 35 29 r35 r35
                        let b38 := bHalf hsum 38 35 r35
                        let b7 := bDiff hsum 35 7 1 r35 r1
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 12 hd12 b15 b27 hr b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b33 := bSum hsum 35 39 33 r35 r39
                        let b4 := bDiff hsum 35 4 39 r35 r39
                        let b37 := bSum hsum 39 39 37 r39 r39
                        let b3 := bDiff hsum 39 3 1 r39 r1
                        let b25 := bDiff hsum 39 25 23 r39 r23
                        match h : S 28 with
                        | true =>
                          let r28 : S 28 = true := h
                          let b14 := bHalf hsum 14 28 r28
                          let b26 := bSum hsum 28 39 26 r28 r39
                          let b11 := bDiff hsum 28 11 39 r28 r39
                          False.elim (cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                        | false =>
                          let b28 : S 28 = false := h
                          let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 hr b34 b37 b40 b2 b5)
                          let b11 := bDiff hsum 31 11 1 r31 r1
                          let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 hr b24 b28 b32 b36 b40 b3 b7 b11 b15)
                          let b14 := bSum hsum 20 35 14 r20 r35
                          let b18 := bSum hsum 20 39 18 r20 r39
                          let b26 := bDiff hsum 35 26 20 r35 r20
                          let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 10 hd10 b8 b18 b28 b38 b7 b17 b27 b37 hr b16 b26 b36 b5 b15 b25)
                          False.elim (cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                      | false =>
                        let b35 : S 35 = false := h
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 11 hd11 b10 b21 b32 b2 b13 b24 b35 b5 b16 b27 hr b8 b19 b30 b0)
                        let b39 := bSum hsum 1 38 39 r1 r38
                        let b37 := bDiff hsum 1 37 38 r1 r38
                        let b20 := bSum hsum 23 38 20 r23 r38
                        let b4 := bDiff hsum 38 4 1 r38 r1
                        let b26 := bDiff hsum 38 26 23 r38 r23
                        match h : S 11 with
                        | true =>
                          let r11 : S 11 = true := h
                          let b12 := bSum hsum 1 11 12 r1 r11
                          let b31 := bDiff hsum 11 31 1 r11 r1
                          let b34 := bSum hsum 11 23 34 r11 r23
                          let b29 := bDiff hsum 23 29 11 r23 r11
                          let b14 := bDiff hsum 38 14 11 r38 r11
                          let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 12 hd12 b8 b20 b32 hr b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12)
                          let b6 := bSum hsum 3 3 6 r3 r3
                          let b33 := bDiff hsum 11 33 3 r11 r3
                          let r25 : S 25 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 2 hd2 hr b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12)
                          let b28 := bSum hsum 3 25 28 r3 r25
                          let b36 := bSum hsum 11 25 36 r11 r25
                          let b7 := bSum hsum 23 25 7 r23 r25
                          let b9 := bSum hsum 25 25 9 r25 r25
                          let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 hr b20 b22 b24 b26 b28)
                          False.elim (cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                        | false =>
                          let b11 : S 11 = false := h
                          let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 13 hd13 b19 b32 b4 b17 b30 b2 b15 hr b0 b13 b26 b39 b11 b24 b37)
                          let b29 := bSum hsum 1 28 29 r1 r28
                          let b14 := bHalf hsum 14 28 r28
                          let b36 := bDiff hsum 28 36 23 r28 r23
                          let b25 := bSum hsum 28 38 25 r28 r38
                          let b31 := bDiff hsum 38 31 28 r38 r28
                          let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 hr b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                          let b7 := bSum hsum 1 6 7 r1 r6
                          let b12 := bSum hsum 6 6 12 r6 r6
                          let b3 := bHalf hsum 3 6 r6
                          let b34 := bSum hsum 6 28 34 r6 r28
                          let b9 := bDiff hsum 38 9 6 r38 r6
                          let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 1 hd1 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 hr b19 b20 b21)
                          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 hr b37 b0 b4 b8 b12 b16 b20)
                          let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 hr b4 b9 b14 b19 b24 b29)
                          False.elim (cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11)
        | false =>
          let b23 : S 23 = false := h
          match h : S 25 with
          | true =>
            let r25 : S 25 = true := h
            let b26 := bSum hsum 1 25 26 r1 r25
            let b24 := bDiff hsum 1 24 25 r1 r25
            let b9 := bSum hsum 25 25 9 r25 r25
            let b33 := bHalf hsum 33 25 r25
            match h : S 4 with
            | true =>
              let r4 : S 4 = true := h
              let b5 := bSum hsum 1 4 5 r1 r4
              let b3 := bDiff hsum 1 3 4 r1 r4
              let b8 := bSum hsum 4 4 8 r4 r4
              let b38 := bDiff hsum 4 38 1 r4 r1
              let b29 := bSum hsum 4 25 29 r4 r25
              let b20 := bDiff hsum 25 20 4 r25 r4
              match h : S 11 with
              | true =>
                let r11 : S 11 = true := h
                let b12 := bSum hsum 1 11 12 r1 r11
                let b10 := bDiff hsum 1 10 11 r1 r11
                let b7 := bDiff hsum 4 7 11 r4 r11
                let b22 := bSum hsum 11 11 22 r11 r11
                let b31 := bDiff hsum 11 31 1 r11 r1
                let b34 := bDiff hsum 11 34 4 r11 r4
                let b36 := bSum hsum 11 25 36 r11 r25
                let b14 := bDiff hsum 11 14 25 r11 r25
                let b27 := bDiff hsum 25 27 11 r25 r11
                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 b27 hr b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7)
                let b40 := bSum hsum 1 39 40 r1 r39
                let b35 := bDiff hsum 4 35 39 r4 r39
                let b28 := bDiff hsum 11 28 39 r11 r39
                let b37 := bSum hsum 39 39 37 r39 r39
                let b6 := bDiff hsum 39 6 4 r39 r4
                let b13 := bDiff hsum 39 13 11 r39 r11
                let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 3 hd3 b14 b17 b20 b23 b26 b29 hr b35 b38 b0 b3 b6 b9 b12 b15)
                let b16 := bSum hsum 25 32 16 r25 r32
                let b30 := bSum hsum 32 39 30 r32 r39
                let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 3 hd3 b35 b38 b0 b3 b6 b9 b12 b15 hr b21 b24 b27 b30 b33 b36)
                False.elim (cAP hap 5 7 hd7 b5 b12 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 b14 b21)
              | false =>
                let b11 : S 11 = false := h
                match h : S 14 with
                | true =>
                  let r14 : S 14 = true := h
                  let b13 := bDiff hsum 1 13 14 r1 r14
                  let b18 := bSum hsum 4 14 18 r4 r14
                  let b10 := bDiff hsum 4 10 14 r4 r14
                  let b28 := bSum hsum 14 14 28 r14 r14
                  let b7 := bHalf hsum 7 14 r14
                  let b31 := bDiff hsum 14 31 4 r14 r4
                  let b39 := bSum hsum 14 25 39 r14 r25
                  let b30 := bDiff hsum 25 30 14 r25 r14
                  let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 5 hd5 b19 b24 b29 hr b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                  let b35 := bSum hsum 1 34 35 r1 r34
                  let b27 := bSum hsum 34 34 27 r34 r34
                  let b32 := bDiff hsum 34 32 25 r34 r25
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 10 hd10 b0 b10 b20 b30 hr b9 b19 b29 b39 b8 b18 b28 b38 b7 b17)
                  let b36 := bDiff hsum 4 36 40 r4 r40
                  let b6 := bDiff hsum 34 6 40 r34 r40
                  let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 hr b15 b18)
                  let b16 := bSum hsum 4 12 16 r4 r12
                  let b37 := bSum hsum 12 25 37 r12 r25
                  let b22 := bDiff hsum 12 22 34 r12 r34
                  False.elim (cAP hap 8 7 hd7 b8 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24)
                | false =>
                  let b14 : S 14 = false := h
                  match h : S 32 with
                  | true =>
                    let r32 : S 32 = true := h
                    let b31 := bDiff hsum 1 31 32 r1 r32
                    let b36 := bSum hsum 4 32 36 r4 r32
                    let b28 := bDiff hsum 4 28 32 r4 r32
                    let b16 := bSum hsum 25 32 16 r25 r32
                    let b7 := bDiff hsum 25 7 32 r25 r32
                    let b10 := bDiff hsum 32 10 1 r32 r1
                    let b13 := bDiff hsum 32 13 4 r32 r4
                    let b34 := bDiff hsum 32 34 25 r32 r25
                    let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 hr b24 b36 b7 b19 b31 b2 b14 b26 b38 b9)
                    let b6 := bHalf hsum 6 12 r12
                    let b30 := bDiff hsum 12 30 1 r12 r1
                    let b37 := bSum hsum 12 25 37 r12 r25
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 3 hd3 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b29)
                    let b39 := bDiff hsum 1 39 40 r1 r40
                    let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 5 hd5 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 hr b23 b28 b33 b38)
                    let b22 := bSum hsum 4 18 22 r4 r18
                    let b27 := bDiff hsum 18 27 4 r18 r4
                    let b35 := bDiff hsum 18 35 12 r18 r12
                    False.elim (cAP hap 8 7 hd7 b8 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24)
                  | false =>
                    let b32 : S 32 = false := h
                    let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32 hr b38 b0 b3)
                    let b36 := bSum hsum 1 35 36 r1 r35
                    let b34 := bDiff hsum 1 34 35 r1 r35
                    let b39 := bSum hsum 4 35 39 r4 r35
                    let b31 := bDiff hsum 4 31 35 r4 r35
                    let b10 := bDiff hsum 25 10 35 r25 r35
                    let b7 := bDiff hsum 35 7 1 r35 r1
                    let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 hr b24 b36 b7 b19 b31 b2 b14 b26 b38 b9)
                    let b13 := bSum hsum 1 12 13 r1 r12
                    let b16 := bSum hsum 4 12 16 r4 r12
                    let b6 := bHalf hsum 6 12 r12
                    let b30 := bDiff hsum 12 30 1 r12 r1
                    let b37 := bSum hsum 12 25 37 r12 r25
                    let b28 := bDiff hsum 25 28 12 r25 r12
                    let b18 := bDiff hsum 35 18 12 r35 r12
                    let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 28 3 hd3 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b29)
                    False.elim (cAP hap 9 5 hd5 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38)
            | false =>
              let b4 : S 4 = false := h
              match h : S 7 with
              | true =>
                let r7 : S 7 = true := h
                let b8 := bSum hsum 1 7 8 r1 r7
                let b6 := bDiff hsum 1 6 7 r1 r7
                let b14 := bSum hsum 7 7 14 r7 r7
                let b35 := bDiff hsum 7 35 1 r7 r1
                let b32 := bSum hsum 7 25 32 r7 r25
                let b18 := bDiff hsum 7 18 25 r7 r25
                match h : S 3 with
                | true =>
                  let r3 : S 3 = true := h
                  let b22 := bHalf hsum 22 3 r3
                  let b39 := bDiff hsum 3 39 1 r3 r1
                  let b10 := bSum hsum 3 7 10 r3 r7
                  let b28 := bSum hsum 3 25 28 r3 r25
                  let b37 := bDiff hsum 7 37 3 r7 r3
                  match h : S 12 with
                  | true =>
                    let r12 : S 12 = true := h
                    let b13 := bSum hsum 1 12 13 r1 r12
                    let b11 := bDiff hsum 1 11 12 r1 r12
                    let b5 := bDiff hsum 7 5 12 r7 r12
                    let b30 := bDiff hsum 12 30 1 r12 r1
                    let b36 := bDiff hsum 12 36 7 r12 r7
                    let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 hr b36 b4 b13)
                    let b34 := bSum hsum 7 27 34 r7 r27
                    let b20 := bDiff hsum 7 20 27 r7 r27
                    False.elim (cAP hap 4 13 hd13 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9 b22)
                  | false =>
                    let b12 : S 12 = false := h
                    match h : S 16 with
                    | true =>
                      let r16 : S 16 = true := h
                      let b13 := bDiff hsum 3 13 16 r3 r16
                      match h : S 11 with
                      | true =>
                        let r11 : S 11 = true := h
                        let b31 := bDiff hsum 11 31 1 r11 r1
                        let b27 := bSum hsum 11 16 27 r11 r16
                        let b5 := bDiff hsum 11 5 16 r11 r16
                        let b36 := bSum hsum 11 25 36 r11 r25
                        let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 hr b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                        let b30 := bSum hsum 1 29 30 r1 r29
                        let b40 := bSum hsum 11 29 40 r11 r29
                        False.elim (cAP hap 15 4 hd4 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30)
                      | false =>
                        let b11 : S 11 = false := h
                        let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 13 hd13 b4 b17 hr b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9 b22)
                        let b31 := bSum hsum 1 30 31 r1 r30
                        let b29 := bDiff hsum 1 29 30 r1 r30
                        let b27 := bDiff hsum 3 27 30 r3 r30
                        let b5 := bSum hsum 16 30 5 r16 r30
                        let b36 := bDiff hsum 30 36 25 r30 r25
                        False.elim (cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                    | false =>
                      let b16 : S 16 = false := h
                      let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 hr b22 b24 b26 b28)
                      let b27 := bSum hsum 7 20 27 r7 r20
                      let b13 := bDiff hsum 7 13 20 r7 r20
                      let b40 := bSum hsum 20 20 40 r20 r20
                      let b5 := bDiff hsum 20 5 25 r20 r25
                      let b36 := bDiff hsum 25 36 20 r25 r20
                      let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 2 hd2 hr b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18)
                      let b30 := bDiff hsum 1 30 31 r1 r31
                      let b34 := bSum hsum 3 31 34 r3 r31
                      let b38 := bSum hsum 7 31 38 r7 r31
                      let b11 := bDiff hsum 20 11 31 r20 r31
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b34 b40 b5 b11 b17 b23 hr b35 b0 b6)
                      False.elim (cAP hap 9 6 hd6 b9 b15 b21 b27 b33 b39 b4 b10 b16 b22 b28 b34 b40 b5 b11)
                | false =>
                  let b3 : S 3 = false := h
                  match h : S 12 with
                  | true =>
                    let r12 : S 12 = true := h
                    let b13 := bSum hsum 1 12 13 r1 r12
                    let b11 := bDiff hsum 1 11 12 r1 r12
                    let b5 := bDiff hsum 7 5 12 r7 r12
                    let b30 := bDiff hsum 12 30 1 r12 r1
                    let b36 := bDiff hsum 12 36 7 r12 r7
                    let b37 := bSum hsum 12 25 37 r12 r25
                    let b28 := bDiff hsum 25 28 12 r25 r12
                    let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 13 hd13 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr b11 b24)
                    let b40 := bSum hsum 1 39 40 r1 r39
                    let b38 := bDiff hsum 1 38 39 r1 r39
                    let b10 := bSum hsum 12 39 10 r12 r39
                    let b27 := bDiff hsum 12 27 39 r12 r39
                    False.elim (cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                  | false =>
                    let b12 : S 12 = false := h
                    match h : S 29 with
                    | true =>
                      let r29 : S 29 = true := h
                      let b30 := bSum hsum 1 29 30 r1 r29
                      let b28 := bDiff hsum 1 28 29 r1 r29
                      let b36 := bSum hsum 7 29 36 r7 r29
                      let b22 := bDiff hsum 7 22 29 r7 r29
                      let b13 := bSum hsum 25 29 13 r25 r29
                      let b37 := bDiff hsum 29 37 25 r29 r25
                      let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 13 hd13 b8 b21 hr b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26)
                      let b27 := bDiff hsum 7 27 34 r7 r34
                      let b5 := bDiff hsum 29 5 34 r29 r34
                      let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 32 3 hd3 b32 b35 hr b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30 b33)
                      let b39 := bSum hsum 1 38 39 r1 r38
                      let b31 := bDiff hsum 7 31 38 r7 r38
                      let b10 := bDiff hsum 38 10 7 r38 r7
                      let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 hr b18)
                      let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 4 hd4 hr b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26)
                      let b40 := bSum hsum 11 29 40 r11 r29
                      False.elim (cAP hap 15 4 hd4 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30)
                    | false =>
                      let b29 : S 29 = false := h
                      let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 3 hd3 b23 b26 b29 b32 b35 hr b0 b3 b6 b9 b12 b15 b18 b21 b24)
                      let b39 := bSum hsum 1 38 39 r1 r38
                      let b37 := bDiff hsum 1 37 38 r1 r38
                      let b31 := bDiff hsum 7 31 38 r7 r38
                      let b22 := bSum hsum 25 38 22 r25 r38
                      let b13 := bDiff hsum 25 13 38 r25 r38
                      let b10 := bDiff hsum 38 10 7 r38 r7
                      let b28 := bDiff hsum 38 28 25 r38 r25
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 hr b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                      let b34 := bSum hsum 7 27 34 r7 r27
                      let b20 := bDiff hsum 7 20 27 r7 r27
                      let b11 := bSum hsum 25 27 11 r25 r27
                      let b30 := bDiff hsum 38 30 27 r38 r27
                      let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 1 hd1 b8 b9 b10 b11 b12 b13 b14 b15 hr b17 b18 b19 b20 b21 b22)
                      False.elim (cAP hap 4 5 hd5 b4 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33)
              | false =>
                let b7 : S 7 = false := h
                match h : S 12 with
                | true =>
                  let r12 : S 12 = true := h
                  let b13 := bSum hsum 1 12 13 r1 r12
                  let b11 := bDiff hsum 1 11 12 r1 r12
                  let b6 := bHalf hsum 6 12 r12
                  let b30 := bDiff hsum 12 30 1 r12 r1
                  let b37 := bSum hsum 12 25 37 r12 r25
                  let b28 := bDiff hsum 25 28 12 r25 r12
                  match h : S 22 with
                  | true =>
                    let r22 : S 22 = true := h
                    let b34 := bSum hsum 12 22 34 r12 r22
                    let b10 := bDiff hsum 12 10 22 r12 r22
                    let b3 := bSum hsum 22 22 3 r22 r22
                    let b20 := bDiff hsum 22 20 1 r22 r1
                    let b31 := bDiff hsum 22 31 12 r22 r12
                    let b38 := bDiff hsum 25 38 22 r25 r22
                    let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 17 hd17 b31 b7 b24 b0 b17 b34 b10 hr b3 b20 b37 b13 b30 b6 b23)
                    let b39 := bSum hsum 12 27 39 r12 r27
                    let b8 := bSum hsum 22 27 8 r22 r27
                    let b5 := bDiff hsum 22 5 27 r22 r27
                    let b36 := bDiff hsum 27 36 22 r27 r22
                    let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 36 7 hd7 b36 b2 b9 hr b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11)
                    let b32 := bSum hsum 16 16 32 r16 r16
                    let b35 := bDiff hsum 22 35 16 r22 r16
                    False.elim (cAP hap 6 13 hd13 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24)
                  | false =>
                    let b22 : S 22 = false := h
                    let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 13 hd13 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr b11 b24 b37 b9 b22)
                    let b40 := bSum hsum 1 39 40 r1 r39
                    let b38 := bDiff hsum 1 38 39 r1 r39
                    let b10 := bSum hsum 12 39 10 r12 r39
                    let b27 := bDiff hsum 12 27 39 r12 r39
                    let b14 := bDiff hsum 25 14 39 r25 r39
                    let b3 := bDiff hsum 39 3 1 r39 r1
                    match h : S 16 with
                    | true =>
                      let r16 : S 16 = true := h
                      let b32 := bSum hsum 16 16 32 r16 r16
                      let b8 := bHalf hsum 8 16 r16
                      let b18 := bDiff hsum 39 18 16 r39 r16
                      let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 13 hd13 b8 b21 hr b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26)
                      let b35 := bSum hsum 1 34 35 r1 r34
                      let b5 := bSum hsum 12 34 5 r12 r34
                      let b36 := bDiff hsum 39 36 34 r39 r34
                      let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 9 hd9 b0 b9 b18 b27 b36 b4 b13 b22 hr b40 b8 b17 b26 b35 b3)
                      let b29 := bSum hsum 31 39 29 r31 r39
                      let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3)
                      False.elim (cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                    | false =>
                      let b16 : S 16 = false := h
                      let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 12 hd12 b2 b14 b26 b38 b9 b21 b33 b4 b16 b28 b40 b11 b23 hr b6)
                      let b36 := bSum hsum 1 35 36 r1 r35
                      let b34 := bDiff hsum 1 34 35 r1 r35
                      let b29 := bSum hsum 35 35 29 r35 r35
                      let b18 := bDiff hsum 35 18 12 r35 r12
                      let b31 := bDiff hsum 35 31 25 r35 r25
                      False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                | false =>
                  let b12 : S 12 = false := h
                  match h : S 14 with
                  | true =>
                    let r14 : S 14 = true := h
                    let b13 := bDiff hsum 1 13 14 r1 r14
                    let b28 := bSum hsum 14 14 28 r14 r14
                    let b39 := bSum hsum 14 25 39 r14 r25
                    let b11 := bDiff hsum 14 11 25 r14 r25
                    let b30 := bDiff hsum 25 30 14 r25 r14
                    match h : S 22 with
                    | true =>
                      let r22 : S 22 = true := h
                      let b36 := bSum hsum 14 22 36 r14 r22
                      let b8 := bDiff hsum 14 8 22 r14 r22
                      let b3 := bSum hsum 22 22 3 r22 r22
                      let b20 := bDiff hsum 22 20 1 r22 r1
                      let b6 := bSum hsum 22 25 6 r22 r25
                      let b38 := bDiff hsum 25 38 22 r25 r22
                      let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 13 hd13 b6 b19 hr b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24)
                      let b31 := bDiff hsum 1 31 32 r1 r32
                      let b5 := bSum hsum 14 32 5 r14 r32
                      let b18 := bDiff hsum 14 18 32 r14 r32
                      let b10 := bDiff hsum 22 10 32 r22 r32
                      let b16 := bSum hsum 25 32 16 r25 r32
                      let b34 := bDiff hsum 32 34 25 r32 r25
                      let r27 : S 27 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 38 3 hd3 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 hr b30 b33 b36 b39)
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 5 hd5 b19 b24 hr b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                      let b35 := bHalf hsum 35 29 r29
                      let b37 := bDiff hsum 29 37 25 r29 r25
                      False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                    | false =>
                      let b22 : S 22 = false := h
                      let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 13 hd13 b4 b17 b30 b2 b15 b28 b0 b13 b26 b39 b11 b24 hr b9 b22)
                      let b38 := bSum hsum 1 37 38 r1 r37
                      let b36 := bDiff hsum 1 36 37 r1 r37
                      let b10 := bSum hsum 14 37 10 r14 r37
                      let b5 := bDiff hsum 37 5 1 r37 r1
                      let b18 := bDiff hsum 37 18 14 r37 r14
                      let b29 := bDiff hsum 37 29 25 r37 r25
                      match h : S 27 with
                      | true =>
                        let r27 : S 27 = true := h
                        let b34 := bHalf hsum 34 27 r27
                        let b31 := bDiff hsum 37 31 27 r37 r27
                        False.elim (cAP hap 39 12 hd12 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2)
                      | false =>
                        let b27 : S 27 = false := h
                        let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 12 hd12 b15 b27 b39 b10 b22 hr b5 b17 b29 b0 b12 b24 b36 b7 b19)
                        let b35 := bSum hsum 1 34 35 r1 r34
                        let b20 := bDiff hsum 14 20 34 r14 r34
                        let b8 := bDiff hsum 34 8 1 r34 r1
                        let b32 := bDiff hsum 34 32 25 r34 r25
                        let b3 := bDiff hsum 34 3 37 r34 r37
                        let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 hr b9 b12 b15 b18)
                        let b31 := bSum hsum 6 25 31 r6 r25
                        let b40 := bSum hsum 6 34 40 r6 r34
                        let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 hr b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                        False.elim (cAP hap 20 4 hd4 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27 b31 b35)
                  | false =>
                    let b14 : S 14 = false := h
                    match h : S 31 with
                    | true =>
                      let r31 : S 31 = true := h
                      let b32 := bSum hsum 1 31 32 r1 r31
                      let b30 := bDiff hsum 1 30 31 r1 r31
                      let b6 := bDiff hsum 25 6 31 r25 r31
                      let b36 := bHalf hsum 36 31 r31
                      let b11 := bDiff hsum 31 11 1 r31 r1
                      let b35 := bDiff hsum 31 35 25 r31 r25
                      match h : S 13 with
                      | true =>
                        let r13 : S 13 = true := h
                        let b27 := bHalf hsum 27 13 r13
                        let b29 := bDiff hsum 13 29 1 r13 r1
                        let b38 := bSum hsum 13 25 38 r13 r25
                        let b3 := bSum hsum 13 31 3 r13 r31
                        let b18 := bDiff hsum 13 18 31 r13 r31
                        let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 3 hd3 b11 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12)
                        let b40 := bSum hsum 20 20 40 r20 r20
                        let b10 := bHalf hsum 10 20 r20
                        let b22 := bDiff hsum 20 22 1 r20 r1
                        let b34 := bDiff hsum 20 34 13 r20 r13
                        let b5 := bDiff hsum 20 5 25 r20 r25
                        False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                      | false =>
                        let b13 : S 13 = false := h
                        match h : S 28 with
                        | true =>
                          let r28 : S 28 = true := h
                          let b29 := bSum hsum 1 28 29 r1 r28
                          let b27 := bDiff hsum 1 27 28 r1 r28
                          let b3 := bDiff hsum 25 3 28 r25 r28
                          let b38 := bDiff hsum 28 38 25 r28 r25
                          let b18 := bSum hsum 28 31 18 r28 r31
                          let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 3 hd3 b11 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12)
                          let b40 := bSum hsum 20 20 40 r20 r20
                          let b10 := bHalf hsum 10 20 r20
                          let b22 := bDiff hsum 20 22 1 r20 r1
                          let b5 := bDiff hsum 20 5 25 r20 r25
                          let b8 := bDiff hsum 20 8 28 r20 r28
                          let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 hr)
                          let b37 := bDiff hsum 20 37 16 r20 r16
                          False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                        | false =>
                          let b28 : S 28 = false := h
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 13 hd13 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr b11 b24)
                          let b40 := bSum hsum 1 39 40 r1 r39
                          let b38 := bDiff hsum 1 38 39 r1 r39
                          let b29 := bSum hsum 31 39 29 r31 r39
                          let b8 := bDiff hsum 31 8 39 r31 r39
                          let b37 := bSum hsum 39 39 37 r39 r39
                          let b3 := bDiff hsum 39 3 1 r39 r1
                          let b27 := bDiff hsum 39 27 25 r39 r25
                          let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 3 hd3 b8 b11 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3 b6 b9)
                          let b10 := bHalf hsum 10 20 r20
                          let b22 := bDiff hsum 20 22 1 r20 r1
                          let b5 := bDiff hsum 20 5 25 r20 r25
                          let b18 := bSum hsum 20 39 18 r20 r39
                          let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 hr)
                          False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                    | false =>
                      let b31 : S 31 = false := h
                      match h : S 36 with
                      | true =>
                        let r36 : S 36 = true := h
                        let b37 := bSum hsum 1 36 37 r1 r36
                        let b35 := bDiff hsum 1 35 36 r1 r36
                        let b20 := bSum hsum 25 36 20 r25 r36
                        let b11 := bDiff hsum 25 11 36 r25 r36
                        let b18 := bHalf hsum 18 36 r36
                        let b6 := bDiff hsum 36 6 1 r36 r1
                        let b30 := bDiff hsum 36 30 25 r36 r25
                        match h : S 3 with
                        | true =>
                          let r3 : S 3 = true := h
                          let b22 := bHalf hsum 22 3 r3
                          let b39 := bDiff hsum 3 39 1 r3 r1
                          let b28 := bSum hsum 3 25 28 r3 r25
                          let b8 := bDiff hsum 36 8 3 r36 r3
                          let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 hr b26 b39 b11 b24 b37 b9 b22 b35 b7 b20)
                          let b16 := bSum hsum 3 13 16 r3 r13
                          let b10 := bDiff hsum 3 10 13 r3 r13
                          let b27 := bHalf hsum 27 13 r13
                          let b29 := bDiff hsum 13 29 1 r13 r1
                          let b38 := bSum hsum 13 25 38 r13 r25
                          False.elim (cAP hap 0 2 hd2 b0 b2 b4 b6 b8 b10 b12 b14 b16 b18 b20 b22 b24 b26 b28)
                        | false =>
                          let b3 : S 3 = false := h
                          match h : S 22 with
                          | true =>
                            let r22 : S 22 = true := h
                            let b38 := bDiff hsum 25 38 22 r25 r22
                            let b27 := bDiff hsum 36 27 22 r36 r22
                            let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 32 3 hd3 hr b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30 b33)
                            let b13 := bSum hsum 22 32 13 r22 r32
                            let b10 := bDiff hsum 22 10 32 r22 r32
                            let b16 := bSum hsum 25 32 16 r25 r32
                            let b34 := bDiff hsum 32 34 25 r32 r25
                            let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 1 hd1 b6 b7 hr b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
                            let b40 := bSum hsum 8 32 40 r8 r32
                            let b28 := bDiff hsum 8 28 36 r8 r36
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                            False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                          | false =>
                            let b22 : S 22 = false := h
                            let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 15 hd15 b14 hr b3 b18 b33 b7 b22 b37 b11 b26 b0 b15 b30 b4 b19)
                            let b28 := bDiff hsum 1 28 29 r1 r29
                            let b13 := bSum hsum 25 29 13 r25 r29
                            let b34 := bDiff hsum 36 34 29 r36 r29
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 hr b11 b24 b37 b9 b22 b35 b7 b20)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            let b38 := bDiff hsum 1 38 39 r1 r39
                            let b27 := bSum hsum 29 39 27 r29 r39
                            let b10 := bDiff hsum 29 10 39 r29 r39
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 1 hd1 b9 b10 b11 b12 b13 b14 b15 hr b17 b18 b19 b20 b21 b22 b23)
                            let b32 := bSum hsum 16 16 32 r16 r16
                            let b8 := bHalf hsum 8 16 r16
                            False.elim (cAP hap 32 3 hd3 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24 b27 b30 b33)
                      | false =>
                        let b36 : S 36 = false := h
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 12 hd12 b0 b12 b24 b36 b7 b19 b31 b2 b14 b26 hr b9 b21 b33 b4)
                        let b39 := bSum hsum 1 38 39 r1 r38
                        let b37 := bDiff hsum 1 37 38 r1 r38
                        let b22 := bSum hsum 25 38 22 r25 r38
                        let b13 := bDiff hsum 25 13 38 r25 r38
                        let b35 := bSum hsum 38 38 35 r38 r38
                        let b28 := bDiff hsum 38 28 25 r38 r25
                        match h : S 11 with
                        | true =>
                          let r11 : S 11 = true := h
                          let b10 := bDiff hsum 1 10 11 r1 r11
                          let b8 := bSum hsum 11 38 8 r11 r38
                          let b27 := bDiff hsum 11 27 38 r11 r38
                          match h : S 6 with
                          | true =>
                            let r6 : S 6 = true := h
                            let b5 := bDiff hsum 1 5 6 r1 r6
                            let b3 := bHalf hsum 3 6 r6
                            let b32 := bDiff hsum 6 32 38 r6 r38
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 b37 b5 b14 b23 b32 b0 b9 hr b27 b36 b4 b13)
                            let b29 := bSum hsum 11 18 29 r11 r18
                            let b34 := bDiff hsum 18 34 11 r18 r11
                            let b20 := bDiff hsum 18 20 38 r18 r38
                            False.elim (cAP hap 3 12 hd12 b3 b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7)
                          | false =>
                            let b6 : S 6 = false := h
                            let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 hr b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14)
                            let b30 := bSum hsum 1 29 30 r1 r29
                            let b40 := bSum hsum 11 29 40 r11 r29
                            let b18 := bDiff hsum 11 18 29 r11 r29
                            let b32 := bDiff hsum 38 32 29 r38 r29
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 hr b18)
                            let b5 := bDiff hsum 11 5 16 r11 r16
                            False.elim (cAP hap 15 4 hd4 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30)
                        | false =>
                          let b11 : S 11 = false := h
                          let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 13 hd13 b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 hr)
                          let b40 := bSum hsum 20 20 40 r20 r20
                          let b10 := bHalf hsum 10 20 r20
                          let b5 := bDiff hsum 20 5 25 r20 r25
                          let b18 := bDiff hsum 20 18 38 r20 r38
                          let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 13 hd13 b4 b17 hr b2 b15 b28 b0 b13 b26 b39 b11 b24 b37 b9 b22)
                          let b29 := bDiff hsum 1 29 30 r1 r30
                          let b27 := bSum hsum 30 38 27 r30 r38
                          let b8 := bDiff hsum 30 8 38 r30 r38
                          let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 2 hd2 b27 b29 b31 b33 b35 b37 b39 b0 b2 b4 hr b8 b10 b12 b14)
                          let b3 := bHalf hsum 3 6 r6
                          let b32 := bDiff hsum 6 32 38 r6 r38
                          False.elim (cAP hap 24 4 hd4 b24 b28 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27 b31 b35 b39)
          | false =>
            let b25 : S 25 = false := h
            match h : S 27 with
            | true =>
              let r27 : S 27 = true := h
              let b28 := bSum hsum 1 27 28 r1 r27
              let b26 := bDiff hsum 1 26 27 r1 r27
              let b13 := bSum hsum 27 27 13 r27 r27
              let b34 := bHalf hsum 34 27 r27
              match h : S 4 with
              | true =>
                let r4 : S 4 = true := h
                let b5 := bSum hsum 1 4 5 r1 r4
                let b3 := bDiff hsum 1 3 4 r1 r4
                let b8 := bSum hsum 4 4 8 r4 r4
                let b38 := bDiff hsum 4 38 1 r4 r1
                let b31 := bSum hsum 4 27 31 r4 r27
                let b18 := bDiff hsum 27 18 4 r27 r4
                match h : S 10 with
                | true =>
                  let r10 : S 10 = true := h
                  let b11 := bSum hsum 1 10 11 r1 r10
                  let b9 := bDiff hsum 1 9 10 r1 r10
                  let b14 := bSum hsum 4 10 14 r4 r10
                  let b6 := bDiff hsum 4 6 10 r4 r10
                  let b20 := bSum hsum 10 10 20 r10 r10
                  let b32 := bDiff hsum 10 32 1 r10 r1
                  let b35 := bDiff hsum 10 35 4 r10 r4
                  let b37 := bSum hsum 10 27 37 r10 r27
                  let b24 := bDiff hsum 27 24 10 r27 r10
                  let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 hr b32 b35 b38 b0 b3)
                  let b30 := bSum hsum 1 29 30 r1 r29
                  let b33 := bSum hsum 4 29 33 r4 r29
                  let b39 := bSum hsum 10 29 39 r10 r29
                  let b16 := bDiff hsum 29 16 4 r29 r4
                  let b22 := bDiff hsum 29 22 10 r29 r10
                  let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 1 hd1 b11 hr b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25)
                  let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 3 hd3 b13 b16 b19 b22 b25 b28 b31 b34 b37 hr b2 b5 b8 b11 b14)
                  let b36 := bDiff hsum 4 36 40 r4 r40
                  let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 6 hd6 hr b13 b19 b25 b31 b37 b2 b8 b14 b20 b26 b32 b38 b3 b9)
                  False.elim (cAP hap 13 6 hd6 b13 b19 b25 b31 b37 b2 b8 b14 b20 b26 b32 b38 b3 b9 b15)
                | false =>
                  let b10 : S 10 = false := h
                  match h : S 33 with
                  | true =>
                    let r33 : S 33 = true := h
                    let b32 := bDiff hsum 1 32 33 r1 r33
                    let b37 := bSum hsum 4 33 37 r4 r33
                    let b29 := bDiff hsum 4 29 33 r4 r33
                    let b6 := bDiff hsum 27 6 33 r27 r33
                    let b9 := bDiff hsum 33 9 1 r33 r1
                    let b12 := bDiff hsum 33 12 4 r33 r4
                    let b35 := bDiff hsum 33 35 27 r33 r27
                    let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 hr b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18)
                    let b24 := bSum hsum 4 20 24 r4 r20
                    let b16 := bDiff hsum 4 16 20 r4 r20
                    let b40 := bSum hsum 20 20 40 r20 r20
                    let b22 := bDiff hsum 20 22 1 r20 r1
                    let b7 := bDiff hsum 20 7 27 r20 r27
                    False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
                  | false =>
                    let b33 : S 33 = false := h
                    let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 18 hd18 b15 b33 b10 b28 b5 b23 b0 b18 hr b13 b31 b8 b26 b3 b21)
                    let b37 := bSum hsum 1 36 37 r1 r36
                    let b35 := bDiff hsum 1 35 36 r1 r36
                    let b40 := bSum hsum 4 36 40 r4 r36
                    let b32 := bDiff hsum 4 32 36 r4 r36
                    let b22 := bSum hsum 27 36 22 r27 r36
                    let b9 := bDiff hsum 27 9 36 r27 r36
                    let b6 := bDiff hsum 36 6 1 r36 r1
                    let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 b40 b18 b37 b15 b34 hr b31 b9 b28 b6 b25 b3 b22)
                    let b11 := bDiff hsum 1 11 12 r1 r12
                    let b16 := bSum hsum 4 12 16 r4 r12
                    let b24 := bSum hsum 12 12 24 r12 r12
                    let b30 := bDiff hsum 12 30 1 r12 r1
                    let b39 := bSum hsum 12 27 39 r12 r27
                    let b7 := bSum hsum 12 36 7 r12 r36
                    False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
              | false =>
                let b4 : S 4 = false := h
                match h : S 6 with
                | true =>
                  let r6 : S 6 = true := h
                  let b7 := bSum hsum 1 6 7 r1 r6
                  let b5 := bDiff hsum 1 5 6 r1 r6
                  let b12 := bSum hsum 6 6 12 r6 r6
                  let b3 := bHalf hsum 3 6 r6
                  let b36 := bDiff hsum 6 36 1 r6 r1
                  let b33 := bSum hsum 6 27 33 r6 r27
                  let b20 := bDiff hsum 27 20 6 r27 r6
                  match h : S 14 with
                  | true =>
                    let r14 : S 14 = true := h
                    let b8 := bDiff hsum 6 8 14 r6 r14
                    match h : S 10 with
                    | true =>
                      let r10 : S 10 = true := h
                      let b11 := bSum hsum 1 10 11 r1 r10
                      let b9 := bDiff hsum 1 9 10 r1 r10
                      let b16 := bSum hsum 6 10 16 r6 r10
                      let b32 := bDiff hsum 10 32 1 r10 r1
                      let b37 := bDiff hsum 10 37 6 r10 r6
                      let b24 := bSum hsum 10 14 24 r10 r14
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7 b11 b15)
                      let b39 := bDiff hsum 1 39 40 r1 r40
                      let b30 := bDiff hsum 10 30 40 r10 r40
                      let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 hr b33 b37 b0 b4 b8 b12 b16 b20)
                      let b35 := bSum hsum 6 29 35 r6 r29
                      let b18 := bDiff hsum 29 18 6 r29 r6
                      let b22 := bDiff hsum 29 22 10 r29 r10
                      let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 34 5 hd5 b34 b39 b3 b8 b13 b18 b23 b28 b33 hr b2 b7 b12 b17 b22)
                      False.elim (cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11)
                    | false =>
                      let b10 : S 10 = false := h
                      match h : S 18 with
                      | true =>
                        let r18 : S 18 = true := h
                        let b24 := bSum hsum 6 18 24 r6 r18
                        let b32 := bSum hsum 14 18 32 r14 r18
                        let b9 := bHalf hsum 9 18 r18
                        let b29 := bDiff hsum 18 29 6 r18 r6
                        let b37 := bDiff hsum 18 37 14 r18 r14
                        let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 hr b20)
                        let b22 := bSum hsum 6 16 22 r6 r16
                        let b30 := bSum hsum 14 16 30 r14 r16
                        let b31 := bDiff hsum 16 31 6 r16 r6
                        let b39 := bDiff hsum 16 39 14 r16 r14
                        let b11 := bDiff hsum 16 11 27 r16 r27
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 8 hd8 b22 b30 hr b5 b13 b21 b29 b37 b4 b12 b20 b28 b36 b3 b11)
                        let b35 := bSum hsum 38 38 35 r38 r38
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 5 hd5 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35 hr b4 b9)
                        False.elim (cAP hap 39 12 hd12 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2)
                      | false =>
                        let b18 : S 18 = false := h
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 18 hd18 b7 b25 b2 b20 hr b15 b33 b10 b28 b5 b23 b0 b18 b36 b13)
                        let b39 := bSum hsum 1 38 39 r1 r38
                        let b37 := bDiff hsum 1 37 38 r1 r38
                        let b32 := bDiff hsum 6 32 38 r6 r38
                        let b11 := bSum hsum 14 38 11 r14 r38
                        let b24 := bDiff hsum 14 24 38 r14 r38
                        let b35 := bSum hsum 38 38 35 r38 r38
                        let b9 := bDiff hsum 38 9 6 r38 r6
                        let b30 := bDiff hsum 38 30 27 r38 r27
                        let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 hr b25 b34 b2 b11)
                        let b22 := bSum hsum 6 16 22 r6 r16
                        let b31 := bDiff hsum 16 31 6 r16 r6
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 5 hd5 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35 hr b4 b9)
                        let r29 : S 29 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 39 12 hd12 b39 b10 b22 b34 b5 b17 hr b0 b12 b24 b36 b7 b19 b31 b2)
                        False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                  | false =>
                    let b14 : S 14 = false := h
                    match h : S 24 with
                    | true =>
                      let r24 : S 24 = true := h
                      let b30 := bSum hsum 6 24 30 r6 r24
                      let b18 := bDiff hsum 6 18 24 r6 r24
                      let b10 := bSum hsum 24 27 10 r24 r27
                      let b38 := bDiff hsum 27 38 24 r27 r24
                      False.elim (cAP hap 7 18 hd18 b7 b25 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13)
                    | false =>
                      let b24 : S 24 = false := h
                      let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 10 hd10 b26 b36 b5 b15 b25 hr b4 b14 b24 b34 b3 b13 b23 b33 b2)
                      let b29 := bDiff hsum 6 29 35 r6 r35
                      let b8 := bDiff hsum 27 8 35 r27 r35
                      let b38 := bHalf hsum 38 35 r35
                      let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 34 12 hd12 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19 hr b2 b14 b26 b38)
                      let b32 := bSum hsum 1 31 32 r1 r31
                      let b30 := bDiff hsum 1 30 31 r1 r31
                      let b37 := bSum hsum 6 31 37 r6 r31
                      let b11 := bDiff hsum 31 11 1 r31 r1
                      let b16 := bDiff hsum 31 16 6 r31 r6
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7 b11 b15)
                      let b39 := bDiff hsum 1 39 40 r1 r40
                      let b9 := bDiff hsum 31 9 40 r31 r40
                      False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                | false =>
                  let b6 : S 6 = false := h
                  match h : S 8 with
                  | true =>
                    let r8 : S 8 = true := h
                    let b9 := bSum hsum 1 8 9 r1 r8
                    let b7 := bDiff hsum 1 7 8 r1 r8
                    let b16 := bSum hsum 8 8 16 r8 r8
                    let b35 := bSum hsum 8 27 35 r8 r27
                    let b22 := bDiff hsum 27 22 8 r27 r8
                    match h : S 30 with
                    | true =>
                      let r30 : S 30 = true := h
                      let b31 := bSum hsum 1 30 31 r1 r30
                      let b29 := bDiff hsum 1 29 30 r1 r30
                      let b38 := bSum hsum 8 30 38 r8 r30
                      let b3 := bDiff hsum 27 3 30 r27 r30
                      let b12 := bDiff hsum 30 12 1 r30 r1
                      let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 19 hd19 b12 b31 b9 b28 b6 b25 b3 b22 b0 b19 b38 b16 b35 b13 hr)
                      let b33 := bSum hsum 1 32 33 r1 r32
                      let b40 := bSum hsum 8 32 40 r8 r32
                      let b24 := bDiff hsum 8 24 32 r8 r32
                      let b18 := bSum hsum 27 32 18 r27 r32
                      let b5 := bDiff hsum 27 5 32 r27 r32
                      let b10 := bDiff hsum 32 10 1 r32 r1
                      let b36 := bDiff hsum 32 36 27 r32 r27
                      let b39 := bDiff hsum 32 39 30 r32 r30
                      let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 hr b40 b2 b5)
                      let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b34 b40 b5 hr b17 b23 b29 b35 b0 b6)
                      let b20 := bDiff hsum 32 20 11 r32 r11
                      let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 1 hd1 b12 b13 hr b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26)
                      False.elim (cAP hap 39 12 hd12 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2)
                    | false =>
                      let b30 : S 30 = false := h
                      match h : S 32 with
                      | true =>
                        let r32 : S 32 = true := h
                        let b33 := bSum hsum 1 32 33 r1 r32
                        let b31 := bDiff hsum 1 31 32 r1 r32
                        let b40 := bSum hsum 8 32 40 r8 r32
                        let b24 := bDiff hsum 8 24 32 r8 r32
                        let b18 := bSum hsum 27 32 18 r27 r32
                        let b5 := bDiff hsum 27 5 32 r27 r32
                        let b10 := bDiff hsum 32 10 1 r32 r1
                        let b36 := bDiff hsum 32 36 27 r32 r27
                        let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 hr b40 b2 b5)
                        let b38 := bSum hsum 1 37 38 r1 r37
                        let b29 := bDiff hsum 8 29 37 r8 r37
                        let b39 := bHalf hsum 39 37 r37
                        let b12 := bDiff hsum 37 12 8 r37 r8
                        let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 5 hd5 b16 b21 b26 b31 b36 b0 b5 b10 b15 hr b25 b30 b35 b40 b4)
                        let b11 := bSum hsum 20 32 11 r20 r32
                        False.elim (cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 b6)
                      | false =>
                        let b32 : S 32 = false := h
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 13 hd13 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b38 := bDiff hsum 1 38 39 r1 r39
                        let b31 := bDiff hsum 8 31 39 r8 r39
                        let b12 := bDiff hsum 27 12 39 r27 r39
                        let b37 := bSum hsum 39 39 37 r39 r39
                        let b3 := bDiff hsum 39 3 1 r39 r1
                        let b10 := bDiff hsum 39 10 8 r39 r8
                        let b29 := bDiff hsum 39 29 27 r39 r27
                        let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                        let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 hr b29 b40 b10 b21 b32 b2)
                        let b36 := bSum hsum 18 18 36 r18 r18
                        let b24 := bDiff hsum 18 24 1 r18 r1
                        let b20 := bDiff hsum 39 20 18 r39 r18
                        let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 3 hd3 hr b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15)
                        False.elim (cAP hap 15 7 hd7 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31)
                  | false =>
                    let b8 : S 8 = false := h
                    match h : S 30 with
                    | true =>
                      let r30 : S 30 = true := h
                      let b31 := bSum hsum 1 30 31 r1 r30
                      let b29 := bDiff hsum 1 29 30 r1 r30
                      let b16 := bSum hsum 27 30 16 r27 r30
                      let b3 := bDiff hsum 27 3 30 r27 r30
                      let b12 := bDiff hsum 30 12 1 r30 r1
                      let b38 := bDiff hsum 30 38 27 r30 r27
                      match h : S 9 with
                      | true =>
                        let r9 : S 9 = true := h
                        let b10 := bSum hsum 1 9 10 r1 r9
                        let b18 := bSum hsum 9 9 18 r9 r9
                        let b33 := bDiff hsum 9 33 1 r9 r1
                        let b36 := bSum hsum 9 27 36 r9 r27
                        let b39 := bSum hsum 9 30 39 r9 r30
                        let b20 := bDiff hsum 30 20 9 r30 r9
                        let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 5 hd5 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 hr b12 b17)
                        let b14 := bSum hsum 7 7 14 r7 r7
                        let b24 := bHalf hsum 24 7 r7
                        let b35 := bDiff hsum 7 35 1 r7 r1
                        let b37 := bSum hsum 7 30 37 r7 r30
                        let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 1 hd1 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 hr b23 b24 b25 b26)
                        let b11 := bHalf hsum 11 22 r22
                        let b5 := bDiff hsum 22 5 27 r22 r27
                        False.elim (cAP hap 29 2 hd2 b29 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16)
                      | false =>
                        let b9 : S 9 = false := h
                        match h : S 22 with
                        | true =>
                          let r22 : S 22 = true := h
                          let b11 := bHalf hsum 11 22 r22
                          let b20 := bDiff hsum 22 20 1 r22 r1
                          let b5 := bDiff hsum 22 5 27 r22 r27
                          let b36 := bDiff hsum 27 36 22 r27 r22
                          let b33 := bDiff hsum 30 33 22 r30 r22
                          let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 hr b0 b4 b8 b12 b16 b20)
                          let b18 := bSum hsum 22 37 18 r22 r37
                          let b10 := bDiff hsum 27 10 37 r27 r37
                          let b7 := bDiff hsum 30 7 37 r30 r37
                          let b39 := bHalf hsum 39 37 r37
                          let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hr b15 b16)
                          let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 5 hd5 b19 hr b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                          let b35 := bDiff hsum 30 35 24 r30 r24
                          let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 hr b35 b38 b0 b3 b6 b9 b12 b15 b18)
                          False.elim (cAP hap 29 5 hd5 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17)
                        | false =>
                          let b22 : S 22 = false := h
                          let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 19 hd19 b15 b34 b12 b31 b9 b28 b6 b25 b3 b22 b0 b19 b38 b16 hr)
                          let b36 := bSum hsum 1 35 36 r1 r35
                          let b24 := bSum hsum 30 35 24 r30 r35
                          let b5 := bDiff hsum 30 5 35 r30 r35
                          let b7 := bDiff hsum 35 7 1 r35 r1
                          let b33 := bDiff hsum 35 33 27 r35 r27
                          let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 12 hd12 b0 b12 b24 b36 b7 b19 b31 b2 hr b26 b38 b9 b21 b33 b4)
                          let b20 := bDiff hsum 35 20 14 r35 r14
                          let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 hr b0 b4 b8 b12 b16 b20)
                          let b10 := bSum hsum 14 37 10 r14 r37
                          let b39 := bHalf hsum 39 37 r37
                          let b18 := bDiff hsum 37 18 14 r37 r14
                          False.elim (cAP hap 19 5 hd5 b19 b24 b29 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7)
                    | false =>
                      let b30 : S 30 = false := h
                      let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 13 hd13 b8 b21 b34 b6 b19 hr b4 b17 b30 b2 b15 b28 b0 b13 b26)
                      let b33 := bSum hsum 1 32 33 r1 r32
                      let b31 := bDiff hsum 1 31 32 r1 r32
                      let b18 := bSum hsum 27 32 18 r27 r32
                      let b5 := bDiff hsum 27 5 32 r27 r32
                      let b16 := bHalf hsum 16 32 r32
                      let b10 := bDiff hsum 32 10 1 r32 r1
                      let b36 := bDiff hsum 32 36 27 r32 r27
                      let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 18 hd18 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8 b26 hr b21)
                      let b22 := bHalf hsum 22 3 r3
                      let b39 := bDiff hsum 3 39 1 r3 r1
                      let b24 := bDiff hsum 3 24 27 r3 r27
                      let b35 := bSum hsum 3 32 35 r3 r32
                      let b29 := bDiff hsum 3 29 32 r3 r32
                      let b12 := bDiff hsum 32 12 3 r32 r3
                      let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 39 12 hd12 b39 b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 hr b19 b31 b2)
                      let b14 := bSum hsum 7 7 14 r7 r7
                      let b37 := bDiff hsum 7 37 3 r7 r3
                      let b20 := bDiff hsum 7 20 27 r7 r27
                      let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 1 hd1 b10 hr b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24)
                      let b38 := bSum hsum 11 27 38 r11 r27
                      False.elim (cAP hap 12 1 hd1 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26)
            | false =>
              let b27 : S 27 = false := h
              match h : S 29 with
              | true =>
                let r29 : S 29 = true := h
                let b30 := bSum hsum 1 29 30 r1 r29
                let b28 := bDiff hsum 1 28 29 r1 r29
                let b35 := bHalf hsum 35 29 r29
                let b13 := bDiff hsum 29 13 1 r29 r1
                match h : S 4 with
                | true =>
                  let r4 : S 4 = true := h
                  let b5 := bSum hsum 1 4 5 r1 r4
                  let b3 := bDiff hsum 1 3 4 r1 r4
                  let b8 := bSum hsum 4 4 8 r4 r4
                  let b38 := bDiff hsum 4 38 1 r4 r1
                  let b33 := bSum hsum 4 29 33 r4 r29
                  let b16 := bDiff hsum 29 16 4 r29 r4
                  match h : S 11 with
                  | true =>
                    let r11 : S 11 = true := h
                    let b12 := bSum hsum 1 11 12 r1 r11
                    let b10 := bDiff hsum 1 10 11 r1 r11
                    let b7 := bDiff hsum 4 7 11 r4 r11
                    let b22 := bSum hsum 11 11 22 r11 r11
                    let b26 := bHalf hsum 26 11 r11
                    let b31 := bDiff hsum 11 31 1 r11 r1
                    let b34 := bDiff hsum 11 34 4 r11 r4
                    let b40 := bSum hsum 11 29 40 r11 r29
                    let b18 := bDiff hsum 11 18 29 r11 r29
                    let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 hr b40 b2 b5 b8)
                    let b36 := bDiff hsum 1 36 37 r1 r37
                    let b39 := bHalf hsum 39 37 r37
                    let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 hr)
                    let b20 := bSum hsum 29 32 20 r29 r32
                    False.elim (cAP hap 34 5 hd5 b34 b39 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22)
                  | false =>
                    let b11 : S 11 = false := h
                    match h : S 22 with
                    | true =>
                      let r22 : S 22 = true := h
                      let b26 := bSum hsum 4 22 26 r4 r22
                      let b18 := bDiff hsum 4 18 22 r4 r22
                      let b20 := bDiff hsum 22 20 1 r22 r1
                      let b10 := bSum hsum 22 29 10 r22 r29
                      let b7 := bDiff hsum 22 7 29 r22 r29
                      let b34 := bDiff hsum 29 34 22 r29 r22
                      let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 18 hd18 b7 b25 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 hr b13)
                      let b37 := bSum hsum 1 36 37 r1 r36
                      let b40 := bSum hsum 4 36 40 r4 r36
                      let b32 := bDiff hsum 4 32 36 r4 r36
                      let b14 := bDiff hsum 22 14 36 r22 r36
                      let b24 := bSum hsum 29 36 24 r29 r36
                      let b31 := bSum hsum 36 36 31 r36 r36
                      let b6 := bDiff hsum 36 6 1 r36 r1
                      let b9 := bDiff hsum 36 9 4 r36 r4
                      let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 1 hd1 b5 b6 b7 b8 b9 b10 b11 hr b13 b14 b15 b16 b17 b18 b19)
                      False.elim (cAP hap 25 3 hd3 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11 b14 b17 b20 b23 b26)
                    | false =>
                      let b22 : S 22 = false := h
                      let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 hr b35 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33)
                      let b20 := bDiff hsum 4 20 24 r4 r24
                      let b7 := bSum hsum 24 24 7 r24 r24
                      let b12 := bHalf hsum 12 24 r24
                      let b18 := bDiff hsum 24 18 1 r24 r1
                      let b36 := bDiff hsum 29 36 24 r29 r24
                      let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 hr)
                      let b31 := bDiff hsum 1 31 32 r1 r32
                      let b10 := bDiff hsum 32 10 1 r32 r1
                      let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 39 5 hd5 hr b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27)
                      let b40 := bSum hsum 1 39 40 r1 r39
                      let b37 := bSum hsum 39 39 37 r39 r39
                      let b6 := bDiff hsum 39 6 4 r39 r4
                      let b26 := bDiff hsum 39 26 24 r39 r24
                      let b34 := bDiff hsum 39 34 32 r39 r32
                      False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
                | false =>
                  let b4 : S 4 = false := h
                  match h : S 6 with
                  | true =>
                    let r6 : S 6 = true := h
                    let b7 := bSum hsum 1 6 7 r1 r6
                    let b5 := bDiff hsum 1 5 6 r1 r6
                    let b12 := bSum hsum 6 6 12 r6 r6
                    let b3 := bHalf hsum 3 6 r6
                    let b36 := bDiff hsum 6 36 1 r6 r1
                    let b18 := bDiff hsum 29 18 6 r29 r6
                    match h : S 14 with
                    | true =>
                      let r14 : S 14 = true := h
                      let b20 := bSum hsum 6 14 20 r6 r14
                      let b8 := bDiff hsum 6 8 14 r6 r14
                      let b33 := bDiff hsum 14 33 6 r14 r6
                      let b26 := bDiff hsum 29 26 14 r29 r14
                      match h : S 10 with
                      | true =>
                        let r10 : S 10 = true := h
                        let b11 := bSum hsum 1 10 11 r1 r10
                        let b9 := bDiff hsum 1 9 10 r1 r10
                        let b16 := bSum hsum 6 10 16 r6 r10
                        let b32 := bDiff hsum 10 32 1 r10 r1
                        let b37 := bDiff hsum 10 37 6 r10 r6
                        let b24 := bSum hsum 10 14 24 r10 r14
                        let b39 := bSum hsum 10 29 39 r10 r29
                        let b22 := bDiff hsum 29 22 10 r29 r10
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7 b11 b15)
                        let b34 := bDiff hsum 6 34 40 r6 r40
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 hr b2 b7 b12 b17 b22 b27 b32)
                        False.elim (cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11)
                      | false =>
                        let b10 : S 10 = false := h
                        let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 18 hd18 b7 b25 b2 b20 hr b15 b33 b10 b28 b5 b23 b0 b18 b36 b13)
                        let b39 := bSum hsum 1 38 39 r1 r38
                        let b37 := bDiff hsum 1 37 38 r1 r38
                        let b32 := bDiff hsum 6 32 38 r6 r38
                        let b11 := bSum hsum 14 38 11 r14 r38
                        let b24 := bDiff hsum 14 24 38 r14 r38
                        let b9 := bDiff hsum 29 9 38 r29 r38
                        let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 8 hd8 b4 b12 b20 b28 b36 b3 b11 b19 b27 b35 b2 b10 b18 b26 hr)
                        let b40 := bSum hsum 6 34 40 r6 r34
                        let b22 := bSum hsum 29 34 22 r29 r34
                        let b31 := bSum hsum 34 38 31 r34 r38
                        let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 hr b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                        False.elim (cAP hap 20 4 hd4 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27 b31 b35)
                    | false =>
                      let b14 : S 14 = false := h
                      match h : S 24 with
                      | true =>
                        let r24 : S 24 = true := h
                        match h : S 9 with
                        | true =>
                          let r9 : S 9 = true := h
                          let b10 := bSum hsum 1 9 10 r1 r9
                          let b8 := bDiff hsum 1 8 9 r1 r9
                          let b33 := bDiff hsum 9 33 1 r9 r1
                          let b38 := bDiff hsum 9 38 6 r9 r6
                          let b20 := bDiff hsum 9 20 29 r9 r29
                          let b26 := bDiff hsum 24 26 9 r24 r9
                          let r31 : S 31 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 hr b8)
                          let b32 := bSum hsum 1 31 32 r1 r31
                          let b37 := bSum hsum 6 31 37 r6 r31
                          let b40 := bSum hsum 9 31 40 r9 r31
                          let b22 := bDiff hsum 9 22 31 r9 r31
                          let b11 := bDiff hsum 31 11 1 r31 r1
                          let b16 := bDiff hsum 31 16 6 r31 r6
                          let b34 := bDiff hsum 31 34 24 r31 r24
                          let b39 := bDiff hsum 31 39 29 r31 r29
                          False.elim (cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 b32)
                        | false =>
                          let b9 : S 9 = false := h
                          match h : S 10 with
                          | true =>
                            let r10 : S 10 = true := h
                            let b11 := bSum hsum 1 10 11 r1 r10
                            let b16 := bSum hsum 6 10 16 r6 r10
                            let b20 := bSum hsum 10 10 20 r10 r10
                            let b32 := bDiff hsum 10 32 1 r10 r1
                            let b37 := bDiff hsum 10 37 6 r10 r6
                            let b34 := bSum hsum 10 24 34 r10 r24
                            let b39 := bSum hsum 10 29 39 r10 r29
                            let b22 := bDiff hsum 29 22 10 r29 r10
                            let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 9 hd9 b17 hr b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20)
                            let b38 := bDiff hsum 29 38 26 r29 r26
                            False.elim (cAP hap 19 9 hd9 b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13 b22)
                          | false =>
                            let b10 : S 10 = false := h
                            match h : S 32 with
                            | true =>
                              let r32 : S 32 = true := h
                              let b33 := bSum hsum 1 32 33 r1 r32
                              let b31 := bDiff hsum 1 31 32 r1 r32
                              let b38 := bSum hsum 6 32 38 r6 r32
                              let b26 := bDiff hsum 6 26 32 r6 r32
                              let b8 := bDiff hsum 24 8 32 r24 r32
                              let b20 := bSum hsum 29 32 20 r29 r32
                              let b16 := bHalf hsum 16 32 r32
                              let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 1 hd1 b7 b8 b9 b10 hr b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
                              let b22 := bSum hsum 11 11 22 r11 r11
                              let b40 := bSum hsum 11 29 40 r11 r29
                              False.elim (cAP hap 16 5 hd5 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35 b40 b4)
                            | false =>
                              let b32 : S 32 = false := h
                              let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 b10 b19 b28 hr b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                              let b38 := bSum hsum 1 37 38 r1 r37
                              let b31 := bDiff hsum 6 31 37 r6 r37
                              let b20 := bSum hsum 24 37 20 r24 r37
                              let b8 := bDiff hsum 29 8 37 r29 r37
                              let b33 := bSum hsum 37 37 33 r37 r37
                              let b39 := bHalf hsum 39 37 r37
                              let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 hr b27 b32)
                              let b16 := bDiff hsum 6 16 22 r6 r22
                              let b11 := bHalf hsum 11 22 r22
                              let b34 := bDiff hsum 29 34 22 r29 r22
                              let b26 := bDiff hsum 37 26 22 r37 r22
                              False.elim (cAP hap 7 1 hd1 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
                      | false =>
                        let b24 : S 24 = false := h
                        match h : S 33 with
                        | true =>
                          let r33 : S 33 = true := h
                          let b34 := bSum hsum 1 33 34 r1 r33
                          let b32 := bDiff hsum 1 32 33 r1 r33
                          let b39 := bSum hsum 6 33 39 r6 r33
                          let b37 := bHalf hsum 37 33 r33
                          let b9 := bDiff hsum 33 9 1 r33 r1
                          let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 9 hd9 hr b19 b28 b37 b5 b14 b23 b32 b0 b9 b18 b27 b36 b4 b13)
                          let b11 := bSum hsum 1 10 11 r1 r10
                          let b16 := bSum hsum 6 10 16 r6 r10
                          let b20 := bSum hsum 10 10 20 r10 r10
                          let b22 := bDiff hsum 29 22 10 r29 r10
                          False.elim (cAP hap 11 1 hd1 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25)
                        | false =>
                          let b33 : S 33 = false := h
                          let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 36 10 hd10 b36 b5 b15 b25 b35 b4 b14 b24 hr b3 b13 b23 b33 b2 b12)
                          let b40 := bSum hsum 6 34 40 r6 r34
                          let b22 := bSum hsum 29 34 22 r29 r34
                          let b8 := bDiff hsum 34 8 1 r34 r1
                          match h : S 32 with
                          | true =>
                            let r32 : S 32 = true := h
                            let b31 := bDiff hsum 1 31 32 r1 r32
                            let b38 := bSum hsum 6 32 38 r6 r32
                            let b26 := bDiff hsum 6 26 32 r6 r32
                            let b20 := bSum hsum 29 32 20 r29 r32
                            let b16 := bHalf hsum 16 32 r32
                            let b10 := bDiff hsum 32 10 1 r32 r1
                            let b39 := bDiff hsum 34 39 32 r34 r32
                            let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 1 hd1 b10 hr b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24)
                            False.elim (cAP hap 12 1 hd1 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26)
                          | false =>
                            let b32 : S 32 = false := h
                            let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 hr b2 b7 b12 b17 b22 b27 b32)
                            let b39 := bSum hsum 1 38 39 r1 r38
                            let b37 := bDiff hsum 1 37 38 r1 r38
                            let b26 := bSum hsum 29 38 26 r29 r38
                            let b9 := bDiff hsum 29 9 38 r29 r38
                            let b31 := bSum hsum 34 38 31 r34 r38
                            let r11 : S 11 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 4 hd4 b24 b28 b32 b36 b40 b3 b7 hr b15 b19 b23 b27 b31 b35 b39)
                            let b10 := bDiff hsum 1 10 11 r1 r11
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 5 hd5 b21 b26 b31 b36 b0 b5 b10 b15 hr b25 b30 b35 b40 b4 b9)
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 8 hd8 b9 b17 b25 b33 b0 b8 hr b24 b32 b40 b7 b15 b23 b31 b39)
                            False.elim (cAP hap 0 9 hd9 b0 b9 b18 b27 b36 b4 b13 b22 b31 b40 b8 b17 b26 b35 b3)
                  | false =>
                    let b6 : S 6 = false := h
                    match h : S 8 with
                    | true =>
                      let r8 : S 8 = true := h
                      let b9 := bSum hsum 1 8 9 r1 r8
                      let b7 := bDiff hsum 1 7 8 r1 r8
                      let b16 := bSum hsum 8 8 16 r8 r8
                      let b34 := bDiff hsum 8 34 1 r8 r1
                      let b37 := bSum hsum 8 29 37 r8 r29
                      let b20 := bDiff hsum 29 20 8 r29 r8
                      match h : S 26 with
                      | true =>
                        let r26 : S 26 = true := h
                        let b18 := bDiff hsum 8 18 26 r8 r26
                        let b11 := bSum hsum 26 26 11 r26 r26
                        let b14 := bSum hsum 26 29 14 r26 r29
                        let b3 := bDiff hsum 26 3 29 r26 r29
                        let b38 := bDiff hsum 29 38 26 r29 r26
                        match h : S 32 with
                        | true =>
                          let r32 : S 32 = true := h
                          let b33 := bSum hsum 1 32 33 r1 r32
                          let b31 := bDiff hsum 1 31 32 r1 r32
                          let b40 := bSum hsum 8 32 40 r8 r32
                          let b24 := bDiff hsum 8 24 32 r8 r32
                          let b10 := bDiff hsum 32 10 1 r32 r1
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                          False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                        | false =>
                          let b32 : S 32 = false := h
                          let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 16 hd16 b4 b20 hr b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23)
                          let b10 := bDiff hsum 26 10 36 r26 r36
                          let b24 := bSum hsum 29 36 24 r29 r36
                          let b31 := bSum hsum 36 36 31 r36 r36
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                          let b40 := bSum hsum 1 39 40 r1 r39
                          False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                      | false =>
                        let b26 : S 26 = false := h
                        match h : S 32 with
                        | true =>
                          let r32 : S 32 = true := h
                          let b33 := bSum hsum 1 32 33 r1 r32
                          let b31 := bDiff hsum 1 31 32 r1 r32
                          let b40 := bSum hsum 8 32 40 r8 r32
                          let b24 := bDiff hsum 8 24 32 r8 r32
                          let b3 := bDiff hsum 29 3 32 r29 r32
                          let b10 := bDiff hsum 32 10 1 r32 r1
                          let b38 := bDiff hsum 32 38 29 r32 r29
                          let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 7 hd7 b19 b26 b33 b40 b6 b13 b20 b27 b34 b0 b7 hr b21 b28 b35)
                          let b22 := bSum hsum 8 14 22 r8 r14
                          let b5 := bSum hsum 14 32 5 r14 r32
                          let b18 := bDiff hsum 14 18 32 r14 r32
                          False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                        | false =>
                          let b32 : S 32 = false := h
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 13 hd13 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr)
                          let b40 := bSum hsum 1 39 40 r1 r39
                          let b38 := bDiff hsum 1 38 39 r1 r39
                          let b31 := bDiff hsum 8 31 39 r8 r39
                          let b10 := bDiff hsum 29 10 39 r29 r39
                          let b3 := bDiff hsum 39 3 1 r39 r1
                          let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40 b16 hr)
                          let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 17 hd17 b7 hr b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40)
                          let b12 := bHalf hsum 12 24 r24
                          let b18 := bDiff hsum 24 18 1 r24 r1
                          let b5 := bDiff hsum 24 5 29 r24 r29
                          let b22 := bSum hsum 24 39 22 r24 r39
                          let b36 := bDiff hsum 29 36 24 r29 r24
                          False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                    | false =>
                      let b8 : S 8 = false := h
                      match h : S 26 with
                      | true =>
                        let r26 : S 26 = true := h
                        let b11 := bSum hsum 26 26 11 r26 r26
                        let b16 := bDiff hsum 26 16 1 r26 r1
                        let b14 := bSum hsum 26 29 14 r26 r29
                        let b3 := bDiff hsum 26 3 29 r26 r29
                        let b38 := bDiff hsum 29 38 26 r29 r26
                        match h : S 22 with
                        | true =>
                          let r22 : S 22 = true := h
                          let b20 := bDiff hsum 22 20 1 r22 r1
                          let b7 := bSum hsum 22 26 7 r22 r26
                          let b10 := bSum hsum 22 29 10 r22 r29
                          let b37 := bDiff hsum 26 37 22 r26 r22
                          let b34 := bDiff hsum 29 34 22 r29 r22
                          match h : S 32 with
                          | true =>
                            let r32 : S 32 = true := h
                            let b33 := bSum hsum 1 32 33 r1 r32
                            let b31 := bDiff hsum 1 31 32 r1 r32
                            let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 hr b16 b33)
                            let b39 := bDiff hsum 1 39 40 r1 r40
                            let b18 := bDiff hsum 22 18 40 r22 r40
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 hr b14 b16 b18)
                            let b24 := bSum hsum 12 12 24 r12 r12
                            False.elim (cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18)
                          | false =>
                            let b32 : S 32 = false := h
                            let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 13 hd13 b10 b23 hr b8 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 b28)
                            let b24 := bSum hsum 29 36 24 r29 r36
                            let b31 := bSum hsum 36 36 31 r36 r36
                            let b18 := bHalf hsum 18 36 r36
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 hr b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                            let b33 := bDiff hsum 9 33 1 r9 r1
                            False.elim (cAP hap 16 7 hd7 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18 b25 b32)
                        | false =>
                          let b22 : S 22 = false := h
                          match h : S 33 with
                          | true =>
                            let r33 : S 33 = true := h
                            let b34 := bSum hsum 1 33 34 r1 r33
                            let b32 := bDiff hsum 1 32 33 r1 r33
                            let b18 := bSum hsum 26 33 18 r26 r33
                            let b7 := bDiff hsum 26 7 33 r26 r33
                            let b37 := bHalf hsum 37 33 r33
                            let b9 := bDiff hsum 33 9 1 r33 r1
                            let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 13 hd13 b23 hr b8 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0)
                            let b10 := bDiff hsum 26 10 36 r26 r36
                            let b24 := bSum hsum 29 36 24 r29 r36
                            let b31 := bSum hsum 36 36 31 r36 r36
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                            let b20 := bDiff hsum 26 20 5 r26 r5
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 1 hd1 b6 b7 b8 b9 b10 b11 hr b13 b14 b15 b16 b17 b18 b19 b20)
                            False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                          | false =>
                            let b33 : S 33 = false := h
                            let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 11 hd11 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 hr b6)
                            let b37 := bSum hsum 1 36 37 r1 r36
                            let b10 := bDiff hsum 26 10 36 r26 r36
                            let b24 := bSum hsum 29 36 24 r29 r36
                            let b7 := bDiff hsum 29 7 36 r29 r36
                            let b31 := bSum hsum 36 36 31 r36 r36
                            let b18 := bHalf hsum 18 36 r36
                            let b34 := bDiff hsum 36 34 29 r36 r29
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                            let b20 := bDiff hsum 26 20 5 r26 r5
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 1 hd1 b10 b11 hr b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24)
                            let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 hr b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                            let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 7 hd7 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18 b25 hr)
                            False.elim (cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40 b16 b33)
                      | false =>
                        let b26 : S 26 = false := h
                        match h : S 32 with
                        | true =>
                          let r32 : S 32 = true := h
                          let b33 := bSum hsum 1 32 33 r1 r32
                          let b31 := bDiff hsum 1 31 32 r1 r32
                          let b20 := bSum hsum 29 32 20 r29 r32
                          let b3 := bDiff hsum 29 3 32 r29 r32
                          let b16 := bHalf hsum 16 32 r32
                          let b10 := bDiff hsum 32 10 1 r32 r1
                          let b38 := bDiff hsum 32 38 29 r32 r29
                          match h : S 5 with
                          | true =>
                            let r5 : S 5 = true := h
                            let b37 := bDiff hsum 5 37 1 r5 r1
                            let b34 := bSum hsum 5 29 34 r5 r29
                            let b24 := bDiff hsum 5 24 29 r5 r29
                            let b14 := bDiff hsum 32 14 5 r32 r5
                            let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 hr b16 b33)
                            let b39 := bDiff hsum 1 39 40 r1 r40
                            let b11 := bDiff hsum 29 11 40 r29 r40
                            let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 17 hd17 b4 b21 b38 b14 b31 hr b24 b0 b17 b34 b10 b27 b3 b20 b37)
                            let b12 := bSum hsum 5 7 12 r5 r7
                            let b36 := bSum hsum 7 29 36 r7 r29
                            let b22 := bDiff hsum 7 22 29 r7 r29
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 1 hd1 b10 b11 b12 b13 b14 b15 b16 b17 hr b19 b20 b21 b22 b23 b24)
                            let b9 := bHalf hsum 9 18 r18
                            False.elim (cAP hap 36 7 hd7 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11)
                          | false =>
                            let b5 : S 5 = false := h
                            match h : S 11 with
                            | true =>
                              let r11 : S 11 = true := h
                              let b12 := bSum hsum 1 11 12 r1 r11
                              let b22 := bSum hsum 11 11 22 r11 r11
                              let b40 := bSum hsum 11 29 40 r11 r29
                              let b18 := bDiff hsum 11 18 29 r11 r29
                              let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 5 hd5 b16 b21 b26 b31 hr b0 b5 b10 b15 b20 b25 b30 b35 b40 b4)
                              let b37 := bSum hsum 1 36 37 r1 r36
                              let b24 := bSum hsum 29 36 24 r29 r36
                              let b7 := bDiff hsum 29 7 36 r29 r36
                              let b34 := bDiff hsum 36 34 29 r36 r29
                              let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 1 hd1 b12 b13 hr b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26)
                              let b9 := bSum hsum 14 36 9 r14 r36
                              False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                            | false =>
                              let b11 : S 11 = false := h
                              let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 hr b0 b5 b10 b15 b20 b25 b30 b35)
                              let b37 := bSum hsum 1 36 37 r1 r36
                              let b24 := bSum hsum 29 36 24 r29 r36
                              let b7 := bDiff hsum 29 7 36 r29 r36
                              let b18 := bHalf hsum 18 36 r36
                              let b34 := bDiff hsum 36 34 29 r36 r29
                              let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 hr b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                              let b14 := bDiff hsum 36 14 9 r36 r9
                              let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 1 hd1 b13 b14 b15 b16 b17 b18 b19 b20 b21 hr b23 b24 b25 b26 b27)
                              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 3 hd3 b25 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23 b26)
                              let b39 := bDiff hsum 1 39 40 r1 r40
                              let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 hr b14 b16 b18)
                              False.elim (cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18)
                        | false =>
                          let b32 : S 32 = false := h
                          let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 13 hd13 b8 b21 hr b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26)
                          let b33 := bDiff hsum 1 33 34 r1 r34
                          let b22 := bSum hsum 29 34 22 r29 r34
                          let b5 := bDiff hsum 29 5 34 r29 r34
                          let b36 := bDiff hsum 34 36 29 r34 r29
                          match h : S 11 with
                          | true =>
                            let r11 : S 11 = true := h
                            let b12 := bSum hsum 1 11 12 r1 r11
                            let b10 := bDiff hsum 1 10 11 r1 r11
                            let b31 := bDiff hsum 11 31 1 r11 r1
                            let b40 := bSum hsum 11 29 40 r11 r29
                            let b18 := bDiff hsum 11 18 29 r11 r29
                            let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 18 9 hd9 b18 b27 b36 b4 b13 b22 b31 b40 b8 b17 b26 b35 hr b12 b21)
                            let b39 := bDiff hsum 3 39 1 r3 r1
                            let b14 := bSum hsum 3 11 14 r3 r11
                            let b37 := bSum hsum 3 34 37 r3 r34
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 2 hd2 b31 b33 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 hr b18)
                            let b9 := bSum hsum 16 34 9 r16 r34
                            False.elim (cAP hap 15 4 hd4 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30)
                          | false =>
                            let b11 : S 11 = false := h
                            match h : S 24 with
                            | true =>
                              let r24 : S 24 = true := h
                              let b7 := bSum hsum 24 24 7 r24 r24
                              let b12 := bHalf hsum 12 24 r24
                              let b18 := bDiff hsum 24 18 1 r24 r1
                              let b10 := bDiff hsum 24 10 34 r24 r34
                              let b31 := bDiff hsum 34 31 24 r34 r24
                              let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 18 hd18 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8 b26 hr b21)
                              let b39 := bDiff hsum 3 39 1 r3 r1
                              let b37 := bSum hsum 3 34 37 r3 r34
                              let b20 := bDiff hsum 24 20 3 r24 r3
                              let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 4 hd4 b7 b11 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 hr b18 b22)
                              let b38 := bSum hsum 14 24 38 r14 r24
                              let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 b6 b11 hr b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                              let b40 := bSum hsum 16 24 40 r16 r24
                              let b9 := bSum hsum 16 34 9 r16 r34
                              False.elim (cAP hap 8 5 hd5 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 b32 b37)
                            | false =>
                              let b24 : S 24 = false := h
                              let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 13 hd13 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 b26 hr b11 b24)
                              let b40 := bSum hsum 1 39 40 r1 r39
                              let b38 := bDiff hsum 1 38 39 r1 r39
                              let b10 := bDiff hsum 29 10 39 r29 r39
                              let b37 := bSum hsum 39 39 37 r39 r39
                              let b3 := bDiff hsum 39 3 1 r39 r1
                              let b31 := bDiff hsum 39 31 29 r39 r29
                              let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 9 hd9 b27 b36 b4 b13 b22 b31 b40 b8 b17 b26 b35 b3 hr b21 b30)
                              let b14 := bDiff hsum 39 14 12 r39 r12
                              let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 b24 b35 b5 hr b27 b38 b8 b19 b30 b0 b11 b22 b33)
                              let b9 := bSum hsum 16 34 9 r16 r34
                              let b18 := bDiff hsum 16 18 34 r16 r34
                              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 5 hd5 b21 b26 b31 b36 b0 b5 b10 b15 hr b25 b30 b35 b40 b4 b9)
                              False.elim (cAP hap 0 9 hd9 b0 b9 b18 b27 b36 b4 b13 b22 b31 b40 b8 b17 b26 b35 b3)
              | false =>
                let b29 : S 29 = false := h
                match h : S 31 with
                | true =>
                  let r31 : S 31 = true := h
                  let b32 := bSum hsum 1 31 32 r1 r31
                  let b30 := bDiff hsum 1 30 31 r1 r31
                  let b36 := bHalf hsum 36 31 r31
                  let b11 := bDiff hsum 31 11 1 r31 r1
                  match h : S 4 with
                  | true =>
                    let r4 : S 4 = true := h
                    let b5 := bSum hsum 1 4 5 r1 r4
                    let b3 := bDiff hsum 1 3 4 r1 r4
                    let b8 := bSum hsum 4 4 8 r4 r4
                    let b38 := bDiff hsum 4 38 1 r4 r1
                    let b35 := bSum hsum 4 31 35 r4 r31
                    let b14 := bDiff hsum 31 14 4 r31 r4
                    match h : S 20 with
                    | true =>
                      let r20 : S 20 = true := h
                      let b24 := bSum hsum 4 20 24 r4 r20
                      let b16 := bDiff hsum 4 16 20 r4 r20
                      let b40 := bSum hsum 20 20 40 r20 r20
                      let b10 := bHalf hsum 10 20 r20
                      let b22 := bDiff hsum 20 22 1 r20 r1
                      let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
                      let b34 := bSum hsum 1 33 34 r1 r33
                      let b37 := bSum hsum 4 33 37 r4 r33
                      let b12 := bSum hsum 20 33 12 r20 r33
                      let b13 := bDiff hsum 20 13 33 r20 r33
                      let b9 := bDiff hsum 33 9 1 r33 r1
                      let b28 := bDiff hsum 33 28 20 r33 r20
                      let b39 := bDiff hsum 33 39 31 r33 r31
                      let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 6 hd6 b10 b16 b22 b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 hr b12)
                      let b7 := bSum hsum 1 6 7 r1 r6
                      let b26 := bSum hsum 6 20 26 r6 r20
                      False.elim (cAP hap 8 7 hd7 b8 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24)
                    | false =>
                      let b20 : S 20 = false := h
                      let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 hr b29 b32 b35 b38 b0 b3)
                      let b22 := bDiff hsum 4 22 26 r4 r26
                      let b13 := bHalf hsum 13 26 r26
                      let b16 := bDiff hsum 26 16 1 r26 r1
                      let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
                      let b34 := bSum hsum 1 33 34 r1 r33
                      let b37 := bSum hsum 4 33 37 r4 r33
                      let b18 := bSum hsum 26 33 18 r26 r33
                      let b7 := bDiff hsum 26 7 33 r26 r33
                      let b9 := bDiff hsum 33 9 1 r33 r1
                      let b12 := bDiff hsum 33 12 4 r33 r4
                      let b39 := bDiff hsum 33 39 31 r33 r31
                      let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 1 hd1 b7 b8 b9 hr b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
                      let b6 := bDiff hsum 4 6 10 r4 r10
                      let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 1 hd1 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hr b25)
                      let b28 := bSum hsum 4 24 28 r4 r24
                      let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 6 hd6 b16 b22 b28 b34 hr b5 b11 b17 b23 b29 b35 b0 b6 b12 b18)
                      False.elim (cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                  | false =>
                    let b4 : S 4 = false := h
                    match h : S 6 with
                    | true =>
                      let r6 : S 6 = true := h
                      let b7 := bSum hsum 1 6 7 r1 r6
                      let b5 := bDiff hsum 1 5 6 r1 r6
                      let b12 := bSum hsum 6 6 12 r6 r6
                      let b3 := bHalf hsum 3 6 r6
                      let b37 := bSum hsum 6 31 37 r6 r31
                      let b16 := bDiff hsum 31 16 6 r31 r6
                      match h : S 14 with
                      | true =>
                        let r14 : S 14 = true := h
                        let b13 := bDiff hsum 1 13 14 r1 r14
                        let b20 := bSum hsum 6 14 20 r6 r14
                        let b8 := bDiff hsum 6 8 14 r6 r14
                        let b28 := bSum hsum 14 14 28 r14 r14
                        let b33 := bDiff hsum 14 33 6 r14 r6
                        let b24 := bDiff hsum 31 24 14 r31 r14
                        let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 hr b3 b7 b11 b15)
                        let b39 := bDiff hsum 1 39 40 r1 r40
                        let b34 := bDiff hsum 6 34 40 r6 r40
                        let b26 := bDiff hsum 14 26 40 r14 r40
                        let b9 := bDiff hsum 31 9 40 r31 r40
                        False.elim (cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 b16 b20)
                      | false =>
                        let b14 : S 14 = false := h
                        match h : S 28 with
                        | true =>
                          let r28 : S 28 = true := h
                          let b34 := bSum hsum 6 28 34 r6 r28
                          let b22 := bDiff hsum 6 22 28 r6 r28
                          let b18 := bSum hsum 28 31 18 r28 r31
                          let b38 := bDiff hsum 31 38 28 r31 r28
                          match h : S 8 with
                          | true =>
                            let r8 : S 8 = true := h
                            let b9 := bSum hsum 1 8 9 r1 r8
                            let b39 := bDiff hsum 8 39 6 r8 r6
                            let b20 := bDiff hsum 8 20 28 r8 r28
                            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 9 hd9 hr b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38)
                            False.elim (cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                          | false =>
                            let b8 : S 8 = false := h
                            let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36)
                            let b39 := bSum hsum 6 33 39 r6 r33
                            let b20 := bSum hsum 28 33 20 r28 r33
                            let b9 := bDiff hsum 33 9 1 r33 r1
                            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 9 hd9 hr b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38)
                            let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 12 hd12 b8 b20 b32 b3 b15 b27 b39 hr b22 b34 b5 b17 b29 b0 b12)
                            let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 15 hd15 b7 b22 b37 b11 hr b0 b15 b30 b4 b19 b34 b8 b23 b38 b12)
                            let b13 := bHalf hsum 13 26 r26
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 1 hd1 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 hr b25)
                            False.elim (cAP hap 2 16 hd16 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                        | false =>
                          let b28 : S 28 = false := h
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 16 hd16 b0 b16 b32 b7 b23 hr b14 b30 b5 b21 b37 b12 b28 b3 b19)
                          let b40 := bSum hsum 1 39 40 r1 r39
                          let b38 := bDiff hsum 1 38 39 r1 r39
                          let b33 := bDiff hsum 6 33 39 r6 r39
                          let b8 := bDiff hsum 31 8 39 r31 r39
                          let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 b16 b27 b38 b8 b19 b30 b0 b11 hr b33 b3 b14 b25 b36)
                          let b20 := bDiff hsum 22 20 1 r22 r1
                          let b9 := bDiff hsum 22 9 31 r22 r31
                          let b24 := bDiff hsum 39 24 22 r39 r22
                          False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                    | false =>
                      let b6 : S 6 = false := h
                      match h : S 8 with
                      | true =>
                        let r8 : S 8 = true := h
                        let b9 := bSum hsum 1 8 9 r1 r8
                        let b7 := bDiff hsum 1 7 8 r1 r8
                        let b16 := bSum hsum 8 8 16 r8 r8
                        let b34 := bDiff hsum 8 34 1 r8 r1
                        let b39 := bSum hsum 8 31 39 r8 r31
                        let b18 := bDiff hsum 31 18 8 r31 r8
                        let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 16 hd16 b4 hr b36 b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23)
                        let b28 := bSum hsum 8 20 28 r8 r20
                        let b12 := bDiff hsum 8 12 20 r8 r20
                        let b40 := bSum hsum 20 20 40 r20 r20
                        let b10 := bHalf hsum 10 20 r20
                        let b22 := bDiff hsum 20 22 1 r20 r1
                        let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 16 hd16 b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23 b39 hr b30)
                        let b13 := bDiff hsum 1 13 14 r1 r14
                        let b35 := bDiff hsum 14 35 8 r14 r8
                        let b24 := bDiff hsum 31 24 14 r31 r14
                        let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 6 hd6 b4 b10 b16 b22 b28 b34 b40 hr b11 b17 b23 b29 b35 b0 b6)
                        let b37 := bDiff hsum 5 37 1 r5 r1
                        let b3 := bDiff hsum 5 3 8 r5 r8
                        let b26 := bDiff hsum 5 26 31 r5 r31
                        let b38 := bDiff hsum 8 38 5 r8 r5
                        False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                      | false =>
                        let b8 : S 8 = false := h
                        match h : S 28 with
                        | true =>
                          let r28 : S 28 = true := h
                          let b14 := bHalf hsum 14 28 r28
                          let b18 := bSum hsum 28 31 18 r28 r31
                          let b3 := bDiff hsum 28 3 31 r28 r31
                          let b38 := bDiff hsum 31 38 28 r31 r28
                          match h : S 22 with
                          | true =>
                            let r22 : S 22 = true := h
                            let b20 := bDiff hsum 22 20 1 r22 r1
                            let b9 := bSum hsum 22 28 9 r22 r28
                            let b12 := bSum hsum 22 31 12 r22 r31
                            let b35 := bDiff hsum 28 35 22 r28 r22
                            let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 3 hd3 b8 b11 b14 b17 b20 b23 hr b29 b32 b35 b38 b0 b3 b6 b9)
                            let b7 := bSum hsum 22 26 7 r22 r26
                            let b13 := bHalf hsum 13 26 r26
                            let b16 := bDiff hsum 26 16 1 r26 r1
                            let b37 := bDiff hsum 26 37 22 r26 r22
                            let b5 := bDiff hsum 26 5 31 r26 r31
                            let b39 := bDiff hsum 28 39 26 r28 r26
                            let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 hr b11 b12 b13 b14 b15 b16)
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 3 hd3 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 hr b27 b30)
                            let b34 := bSum hsum 10 24 34 r10 r24
                            let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 hr b37 b0 b4 b8 b12 b16 b20)
                            False.elim (cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                          | false =>
                            let b22 : S 22 = false := h
                            let r33 : S 33 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 11 hd11 b27 b38 b8 b19 b30 b0 b11 b22 hr b3 b14 b25 b36 b6 b17)
                            let b34 := bSum hsum 1 33 34 r1 r33
                            let b20 := bSum hsum 28 33 20 r28 r33
                            let b5 := bDiff hsum 28 5 33 r28 r33
                            let b37 := bHalf hsum 37 33 r33
                            let b9 := bDiff hsum 33 9 1 r33 r1
                            let b39 := bDiff hsum 33 39 31 r33 r31
                            let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 12 hd12 b25 b37 b8 b20 b32 b3 b15 b27 b39 hr b22 b34 b5 b17 b29)
                            let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 16 hd16 b6 b22 b38 hr b29 b4 b20 b36 b11 b27 b2 b18 b34 b9 b25)
                            let b12 := bDiff hsum 1 12 13 r1 r13
                            let b26 := bSum hsum 13 13 26 r13 r13
                            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32 hr b38 b0 b3)
                            let b7 := bSum hsum 13 35 7 r13 r35
                            let b16 := bDiff hsum 35 16 10 r35 r10
                            False.elim (cAP hap 3 9 hd9 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6)
                        | false =>
                          let b28 : S 28 = false := h
                          let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 13 hd13 b23 b36 b8 b21 hr b6 b19 b32 b4 b17 b30 b2 b15 b28 b0)
                          let b35 := bSum hsum 1 34 35 r1 r34
                          let b33 := bDiff hsum 1 33 34 r1 r34
                          let b24 := bSum hsum 31 34 24 r31 r34
                          let b3 := bDiff hsum 31 3 34 r31 r34
                          let b38 := bDiff hsum 34 38 31 r34 r31
                          match h : S 14 with
                          | true =>
                            let r14 : S 14 = true := h
                            let b13 := bDiff hsum 1 13 14 r1 r14
                            let b7 := bHalf hsum 7 14 r14
                            let b20 := bDiff hsum 14 20 34 r14 r34
                            match h : S 12 with
                            | true =>
                              let r12 : S 12 = true := h
                              let b26 := bSum hsum 12 14 26 r12 r14
                              let b5 := bSum hsum 12 34 5 r12 r34
                              let b22 := bDiff hsum 12 22 34 r12 r34
                              let b39 := bDiff hsum 14 39 12 r14 r12
                              let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 b24 b35 b5 hr b27 b38 b8 b19 b30 b0 b11 b22 b33)
                              let b37 := bDiff hsum 16 37 12 r16 r12
                              let b9 := bSum hsum 16 34 9 r16 r34
                              let b18 := bDiff hsum 16 18 34 r16 r34
                              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 10 hd10 b20 b30 hr b9 b19 b29 b39 b8 b18 b28 b38 b7 b17 b27 b37)
                              False.elim (cAP hap 0 13 hd13 b0 b13 b26 b39 b11 b24 b37 b9 b22 b35 b7 b20 b33 b5 b18)
                            | false =>
                              let b12 : S 12 = false := h
                              let r37 : S 37 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 8 hd8 b13 b21 b29 hr b4 b12 b20 b28 b36 b3 b11 b19 b27 b35 b2)
                              let b10 := bSum hsum 14 37 10 r14 r37
                              let b39 := bHalf hsum 39 37 r37
                              let b5 := bDiff hsum 37 5 1 r37 r1
                              let b18 := bDiff hsum 37 18 14 r37 r14
                              let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 3 hd3 b29 b32 b35 b38 b0 b3 b6 hr b12 b15 b18 b21 b24 b27 b30)
                              let b40 := bSum hsum 9 31 40 r9 r31
                              let b22 := bDiff hsum 9 22 31 r9 r31
                              let b16 := bDiff hsum 34 16 9 r34 r9
                              let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 1 hd1 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 hr b27 b28 b29)
                              False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                          | false =>
                            let b14 : S 14 = false := h
                            let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 11 hd11 b27 b38 b8 b19 b30 b0 b11 hr b33 b3 b14 b25 b36 b6 b17)
                            let b20 := bDiff hsum 22 20 1 r22 r1
                            let b12 := bSum hsum 22 31 12 r22 r31
                            let b9 := bDiff hsum 22 9 31 r22 r31
                            let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 3 hd3 b8 b11 b14 b17 b20 b23 hr b29 b32 b35 b38 b0 b3 b6 b9)
                            let b7 := bSum hsum 22 26 7 r22 r26
                            let b13 := bHalf hsum 13 26 r26
                            let b16 := bDiff hsum 26 16 1 r26 r1
                            let b37 := bDiff hsum 26 37 22 r26 r22
                            let b5 := bDiff hsum 26 5 31 r26 r31
                            let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 1 hd1 b2 b3 b4 b5 b6 b7 b8 b9 hr b11 b12 b13 b14 b15 b16)
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 3 hd3 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 hr b21 b24 b27 b30)
                            let b40 := bSum hsum 18 22 40 r18 r22
                            False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                | false =>
                  let b31 : S 31 = false := h
                  match h : S 33 with
                  | true =>
                    let r33 : S 33 = true := h
                    let b34 := bSum hsum 1 33 34 r1 r33
                    let b32 := bDiff hsum 1 32 33 r1 r33
                    let b37 := bHalf hsum 37 33 r33
                    let b9 := bDiff hsum 33 9 1 r33 r1
                    match h : S 3 with
                    | true =>
                      let r3 : S 3 = true := h
                      let b4 := bSum hsum 1 3 4 r1 r3
                      let b6 := bSum hsum 3 3 6 r3 r3
                      let b22 := bHalf hsum 22 3 r3
                      let b39 := bDiff hsum 3 39 1 r3 r1
                      let b36 := bSum hsum 3 33 36 r3 r33
                      let b30 := bDiff hsum 3 30 33 r3 r33
                      let b11 := bDiff hsum 33 11 3 r33 r3
                      match h : S 8 with
                      | true =>
                        let r8 : S 8 = true := h
                        let b7 := bDiff hsum 1 7 8 r1 r8
                        let b5 := bDiff hsum 3 5 8 r3 r8
                        let b16 := bSum hsum 8 8 16 r8 r8
                        match h : S 14 with
                        | true =>
                          let r14 : S 14 = true := h
                          let b13 := bDiff hsum 1 13 14 r1 r14
                          let b28 := bSum hsum 14 14 28 r14 r14
                          let b35 := bDiff hsum 14 35 8 r14 r8
                          let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 13 hd13 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 b28 b0 b13 hr b39)
                          let b18 := bDiff hsum 8 18 26 r8 r26
                          let b40 := bSum hsum 14 26 40 r14 r26
                          let b12 := bDiff hsum 14 12 26 r14 r26
                          let r10 : S 10 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 hr b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                          let b20 := bSum hsum 10 10 20 r10 r10
                          let b24 := bSum hsum 10 14 24 r10 r14
                          False.elim (cAP hap 16 6 hd6 b16 b22 b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 b6 b12 b18)
                        | false =>
                          let b14 : S 14 = false := h
                          let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 16 hd16 b2 hr b34 b9 b25 b0 b16 b32 b7 b23 b39 b14 b30 b5 b21)
                          let b26 := bSum hsum 8 18 26 r8 r18
                          let b10 := bDiff hsum 8 10 18 r8 r18
                          let b24 := bDiff hsum 18 24 1 r18 r1
                          let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 10 hd10 b7 b17 b27 b37 b6 b16 b26 b36 b5 b15 b25 hr b4 b14 b24)
                          let b38 := bSum hsum 3 35 38 r3 r35
                          let b12 := bSum hsum 18 35 12 r18 r35
                          let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b31 b39 b6 b14 b22 b30 b38 b5 hr b21 b29 b37)
                          let b20 := bDiff hsum 13 20 33 r13 r33
                          let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 8 hd8 b16 b24 b32 hr b7 b15 b23 b31 b39 b6 b14 b22 b30 b38 b5)
                          False.elim (cAP hap 12 9 hd9 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15)
                      | false =>
                        let b8 : S 8 = false := h
                        let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 13 hd13 b23 b36 b8 b21 b34 b6 b19 b32 b4 b17 b30 b2 b15 hr b0)
                        let b14 := bHalf hsum 14 28 r28
                        let b16 := bDiff hsum 28 16 3 r28 r3
                        let b20 := bSum hsum 28 33 20 r28 r33
                        let b5 := bDiff hsum 28 5 33 r28 r33
                        match h : S 26 with
                        | true =>
                          let r26 : S 26 = true := h
                          let b13 := bHalf hsum 13 26 r26
                          let b18 := bDiff hsum 26 18 3 r26 r3
                          let b7 := bDiff hsum 26 7 33 r26 r33
                          let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 8 hd8 b7 b15 b23 b31 b39 b6 b14 b22 b30 hr b5 b13 b21 b29 b37)
                          let b35 := bDiff hsum 3 35 38 r3 r38
                          let b12 := bDiff hsum 26 12 38 r26 r38
                          let b10 := bDiff hsum 28 10 38 r28 r38
                          False.elim (cAP hap 4 1 hd1 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18)
                        | false =>
                          let b26 : S 26 = false := h
                          let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 3 hd3 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32)
                          let b12 := bDiff hsum 28 12 40 r28 r40
                          let b7 := bDiff hsum 33 7 40 r33 r40
                          let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 9 hd9 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 hr b6 b15)
                          let b35 := bDiff hsum 3 35 38 r3 r38
                          let b10 := bDiff hsum 28 10 38 r28 r38
                          let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 2 hd2 b35 b37 b39 b0 b2 b4 b6 b8 b10 b12 b14 b16 hr b20 b22)
                          let b24 := bDiff hsum 18 24 1 r18 r1
                          False.elim (cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                    | false =>
                      let b3 : S 3 = false := h
                      match h : S 5 with
                      | true =>
                        let r5 : S 5 = true := h
                        let b6 := bSum hsum 1 5 6 r1 r5
                        let b4 := bDiff hsum 1 4 5 r1 r5
                        let b10 := bSum hsum 5 5 10 r5 r5
                        let b38 := bSum hsum 5 33 38 r5 r33
                        let b28 := bDiff hsum 5 28 33 r5 r33
                        let b13 := bDiff hsum 33 13 5 r33 r5
                        match h : S 8 with
                        | true =>
                          let r8 : S 8 = true := h
                          let b7 := bDiff hsum 1 7 8 r1 r8
                          let b16 := bSum hsum 8 8 16 r8 r8
                          match h : S 22 with
                          | true =>
                            let r22 : S 22 = true := h
                            let b30 := bSum hsum 8 22 30 r8 r22
                            let b14 := bDiff hsum 8 14 22 r8 r22
                            let b11 := bHalf hsum 11 22 r22
                            let b20 := bDiff hsum 22 20 1 r22 r1
                            let b24 := bDiff hsum 22 24 5 r22 r5
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 hr)
                            let b26 := bSum hsum 8 18 26 r8 r18
                            let b36 := bSum hsum 18 18 36 r18 r18
                            let b40 := bSum hsum 18 22 40 r18 r22
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 4 hd4 hr b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27)
                            let b35 := bDiff hsum 18 35 12 r18 r12
                            False.elim (cAP hap 16 4 hd4 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27 b31)
                          | false =>
                            let b22 : S 22 = false := h
                            let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 19 hd19 b9 b28 b6 b25 b3 b22 b0 b19 b38 b16 hr b13 b32 b10 b29)
                            let b36 := bSum hsum 1 35 36 r1 r35
                            let b40 := bSum hsum 5 35 40 r5 r35
                            let b30 := bDiff hsum 5 30 35 r5 r35
                            let b11 := bDiff hsum 35 11 5 r35 r5
                            let b14 := bDiff hsum 35 14 8 r35 r8
                            let b39 := bDiff hsum 35 39 33 r35 r33
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 7 hd7 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 hr b31)
                            let b12 := bHalf hsum 12 24 r24
                            let b18 := bDiff hsum 24 18 1 r24 r1
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 1 hd1 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 hr b21 b22 b23)
                            let b26 := bDiff hsum 20 26 5 r20 r5
                            False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                        | false =>
                          let b8 : S 8 = false := h
                          match h : S 26 with
                          | true =>
                            let r26 : S 26 = true := h
                            let b11 := bSum hsum 26 26 11 r26 r26
                            let b16 := bDiff hsum 26 16 1 r26 r1
                            let b20 := bDiff hsum 26 20 5 r26 r5
                            let b18 := bSum hsum 26 33 18 r26 r33
                            let b7 := bDiff hsum 26 7 33 r26 r33
                            let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 16 hd16 b4 b20 hr b11 b27 b2 b18 b34 b9 b25 b0 b16 b32 b7 b23)
                            let b35 := bDiff hsum 1 35 36 r1 r36
                            let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 19 hd19 b9 b28 b6 b25 b3 hr b0 b19 b38 b16 b35 b13 b32 b10 b29)
                            let b24 := bDiff hsum 22 24 5 r22 r5
                            let b14 := bSum hsum 22 33 14 r22 r33
                            let b30 := bDiff hsum 33 30 22 r33 r22
                            let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 1 hd1 b6 b7 b8 b9 b10 b11 hr b13 b14 b15 b16 b17 b18 b19 b20)
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 4 hd4 b3 b7 b11 b15 b19 b23 b27 b31 b35 hr b2 b6 b10 b14 b18)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            False.elim (cAP hap 2 7 hd7 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                          | false =>
                            let b26 : S 26 = false := h
                            let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 13 hd13 b8 b21 b34 b6 b19 b32 b4 b17 hr b2 b15 b28 b0 b13 b26)
                            let b35 := bSum hsum 5 30 35 r5 r30
                            let b12 := bDiff hsum 30 12 1 r30 r1
                            let b16 := bDiff hsum 30 16 5 r30 r5
                            let b22 := bSum hsum 30 33 22 r30 r33
                            let r7 : S 7 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 19 hd19 b3 b22 b0 b19 b38 b16 b35 b13 b32 b10 b29 hr b26 b4 b23)
                            let b14 := bSum hsum 7 7 14 r7 r7
                            let b24 := bHalf hsum 24 7 r7
                            let b39 := bDiff hsum 7 39 5 r7 r5
                            let b40 := bSum hsum 7 33 40 r7 r33
                            let b18 := bDiff hsum 30 18 7 r30 r7
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 1 hd1 b12 b13 b14 b15 b16 b17 b18 b19 hr b21 b22 b23 b24 b25 b26)
                            False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                      | false =>
                        let b5 : S 5 = false := h
                        match h : S 7 with
                        | true =>
                          let r7 : S 7 = true := h
                          let b8 := bSum hsum 1 7 8 r1 r7
                          let b6 := bDiff hsum 1 6 7 r1 r7
                          let b14 := bSum hsum 7 7 14 r7 r7
                          let b24 := bHalf hsum 24 7 r7
                          let b35 := bDiff hsum 7 35 1 r7 r1
                          let b40 := bSum hsum 7 33 40 r7 r33
                          let b26 := bDiff hsum 7 26 33 r7 r33
                          match h : S 11 with
                          | true =>
                            let r11 : S 11 = true := h
                            let b12 := bSum hsum 1 11 12 r1 r11
                            let b10 := bDiff hsum 1 10 11 r1 r11
                            let b18 := bSum hsum 7 11 18 r7 r11
                            let b4 := bDiff hsum 7 4 11 r7 r11
                            let b22 := bSum hsum 11 11 22 r11 r11
                            let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 3 hd3 b23 b26 b29 b32 b35 hr b0 b3 b6 b9 b12 b15 b18 b21 b24)
                            let b39 := bSum hsum 1 38 39 r1 r38
                            let b30 := bSum hsum 33 38 30 r33 r38
                            let b36 := bDiff hsum 38 36 33 r38 r33
                            False.elim (cAP hap 15 4 hd4 b15 b19 b23 b27 b31 b35 b39 b2 b6 b10 b14 b18 b22 b26 b30)
                          | false =>
                            let b11 : S 11 = false := h
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 3 hd3 b31 b34 b37 b40 b2 b5 b8 b11 b14 b17 hr b23 b26 b29 b32)
                            let b13 := bDiff hsum 7 13 20 r7 r20
                            let b10 := bHalf hsum 10 20 r20
                            let b22 := bDiff hsum 20 22 1 r20 r1
                            let b28 := bDiff hsum 20 28 7 r20 r7
                            let b12 := bSum hsum 20 33 12 r20 r33
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 3 hd3 b10 b13 hr b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8 b11)
                            let b36 := bSum hsum 16 20 36 r16 r20
                            let b4 := bDiff hsum 16 4 20 r16 r20
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 6 hd6 b22 b28 b34 b40 b5 b11 b17 b23 b29 b35 b0 b6 b12 hr b24)
                            let b30 := bDiff hsum 18 30 7 r18 r7
                            let b39 := bDiff hsum 18 39 16 r18 r16
                            let b38 := bSum hsum 18 20 38 r18 r20
                            False.elim (cAP hap 25 5 hd5 b25 b30 b35 b40 b4 b9 b14 b19 b24 b29 b34 b39 b3 b8 b13)
                        | false =>
                          let b7 : S 7 = false := h
                          match h : S 11 with
                          | true =>
                            let r11 : S 11 = true := h
                            let b12 := bSum hsum 1 11 12 r1 r11
                            let b10 := bDiff hsum 1 10 11 r1 r11
                            let b22 := bSum hsum 11 11 22 r11 r11
                            let b26 := bHalf hsum 26 11 r11
                            match h : S 4 with
                            | true =>
                              let r4 : S 4 = true := h
                              let b8 := bSum hsum 4 4 8 r4 r4
                              let b38 := bDiff hsum 4 38 1 r4 r1
                              match h : S 14 with
                              | true =>
                                let r14 : S 14 = true := h
                                let b13 := bDiff hsum 1 13 14 r1 r14
                                let b18 := bSum hsum 4 14 18 r4 r14
                                let b28 := bSum hsum 14 14 28 r14 r14
                                let b6 := bSum hsum 14 33 6 r14 r33
                                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 19 hd19 b2 b21 hr b18 b37 b15 b34 b12 b31 b9 b28 b6 b25 b3 b22)
                                let b39 := bDiff hsum 1 39 40 r1 r40
                                let b36 := bDiff hsum 4 36 40 r4 r40
                                let b20 := bHalf hsum 20 40 r40
                                let r35 : S 35 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 hr b38 b0 b3 b6 b9 b12 b15 b18)
                                let b24 := bDiff hsum 11 24 35 r11 r35
                                let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 1 hd1 b15 hr b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29)
                                let b30 := bSum hsum 14 16 30 r14 r16
                                False.elim (cAP hap 17 1 hd1 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)
                              | false =>
                                let b14 : S 14 = false := h
                                let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 6 hd6 b19 b25 b31 b37 b2 b8 b14 hr b26 b32 b38 b3 b9 b15 b21)
                                let b24 := bSum hsum 4 20 24 r4 r20
                                let b16 := bDiff hsum 4 16 20 r4 r20
                                let b40 := bSum hsum 20 20 40 r20 r20
                                let b13 := bDiff hsum 20 13 33 r20 r33
                                let b28 := bDiff hsum 33 28 20 r33 r20
                                False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
                            | false =>
                              let b4 : S 4 = false := h
                              match h : S 18 with
                              | true =>
                                let r18 : S 18 = true := h
                                let b36 := bSum hsum 18 18 36 r18 r18
                                let b24 := bDiff hsum 18 24 1 r18 r1
                                let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 b27 hr b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7)
                                let b40 := bSum hsum 1 39 40 r1 r39
                                let b38 := bDiff hsum 1 38 39 r1 r39
                                let b28 := bDiff hsum 11 28 39 r11 r39
                                let b16 := bSum hsum 18 39 16 r18 r39
                                let b6 := bDiff hsum 33 6 39 r33 r39
                                let b13 := bDiff hsum 39 13 11 r39 r11
                                let b20 := bDiff hsum 39 20 18 r39 r18
                                let b35 := bDiff hsum 39 35 33 r39 r33
                                False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                              | false =>
                                let b18 : S 18 = false := h
                                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 hr b10 b21 b32 b2)
                                let b39 := bDiff hsum 1 39 40 r1 r40
                                let b20 := bHalf hsum 20 40 r40
                                let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 12 hd12 hr b20 b32 b3 b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12)
                                let b16 := bSum hsum 8 8 16 r8 r8
                                let b38 := bDiff hsum 11 38 8 r11 r8
                                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 20 12 hd12 b20 b32 b3 b15 b27 b39 b10 b22 b34 b5 b17 b29 b0 b12 hr)
                                let b35 := bSum hsum 11 24 35 r11 r24
                                let b13 := bDiff hsum 11 13 24 r11 r24
                                let b28 := bDiff hsum 24 28 11 r24 r11
                                let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 hr b9 b12 b15 b18)
                                let b36 := bDiff hsum 6 36 1 r6 r1
                                let b14 := bSum hsum 6 8 14 r6 r8
                                let b30 := bSum hsum 6 24 30 r6 r24
                                False.elim (cAP hap 14 8 hd8 b14 b22 b30 b38 b5 b13 b21 b29 b37 b4 b12 b20 b28 b36 b3)
                          | false =>
                            let b11 : S 11 = false := h
                            let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 2 hd2 b3 b5 b7 b9 b11 hr b15 b17 b19 b21 b23 b25 b27 b29 b31)
                            let b14 := bSum hsum 1 13 14 r1 r13
                            let b12 := bDiff hsum 1 12 13 r1 r13
                            let b26 := bSum hsum 13 13 26 r13 r13
                            let b20 := bDiff hsum 13 20 33 r13 r33
                            match h : S 8 with
                            | true =>
                              let r8 : S 8 = true := h
                              let b16 := bSum hsum 8 8 16 r8 r8
                              let b4 := bHalf hsum 4 8 r8
                              let b36 := bDiff hsum 13 36 8 r13 r8
                              let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 16 hd16 b4 b20 b36 b11 b27 b2 hr b34 b9 b25 b0 b16 b32 b7 b23)
                              let b10 := bDiff hsum 8 10 18 r8 r18
                              let b24 := bDiff hsum 18 24 1 r18 r1
                              let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2 b14 b26 hr b9)
                              let b39 := bSum hsum 1 38 39 r1 r38
                              let b30 := bDiff hsum 8 30 38 r8 r38
                              let b35 := bSum hsum 38 38 35 r38 r38
                              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 hr b4 b9 b14 b19 b24 b29)
                              let b22 := bDiff hsum 18 22 40 r18 r40
                              let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 hr b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                              False.elim (cAP hap 15 7 hd7 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 b24 b31)
                            | false =>
                              let b8 : S 8 = false := h
                              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 3 hd3 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 b32)
                              let b39 := bDiff hsum 1 39 40 r1 r40
                              let r38 : S 38 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 6 hd6 b19 b25 b31 b37 b2 b8 b14 b20 b26 b32 hr b3 b9 b15 b21)
                              let b10 := bSum hsum 13 38 10 r13 r38
                              let b30 := bSum hsum 33 38 30 r33 r38
                              let b35 := bSum hsum 38 38 35 r38 r38
                              let b4 := bDiff hsum 38 4 1 r38 r1
                              let b16 := bDiff hsum 38 16 13 r38 r13
                              let b36 := bDiff hsum 38 36 33 r38 r33
                              let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 5 hd5 hr b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                              let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 8 hd8 b21 b29 b37 b4 b12 b20 hr b36 b3 b11 b19 b27 b35 b2 b10)
                              let b22 := bDiff hsum 6 22 28 r6 r28
                              let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 8 7 hd7 b8 b15 b22 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 hr)
                              let b18 := bDiff hsum 6 18 24 r6 r24
                              False.elim (cAP hap 8 9 hd9 b8 b17 b26 b35 b3 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11)
                  | false =>
                    let b33 : S 33 = false := h
                    match h : S 35 with
                    | true =>
                      let r35 : S 35 = true := h
                      let b36 := bSum hsum 1 35 36 r1 r35
                      let b34 := bDiff hsum 1 34 35 r1 r35
                      let b38 := bHalf hsum 38 35 r35
                      let b7 := bDiff hsum 35 7 1 r35 r1
                      match h : S 5 with
                      | true =>
                        let r5 : S 5 = true := h
                        let b6 := bSum hsum 1 5 6 r1 r5
                        let b4 := bDiff hsum 1 4 5 r1 r5
                        let b10 := bSum hsum 5 5 10 r5 r5
                        let b37 := bDiff hsum 5 37 1 r5 r1
                        let b40 := bSum hsum 5 35 40 r5 r35
                        let b30 := bDiff hsum 5 30 35 r5 r35
                        let b11 := bDiff hsum 35 11 5 r35 r5
                        match h : S 8 with
                        | true =>
                          let r8 : S 8 = true := h
                          let b9 := bSum hsum 1 8 9 r1 r8
                          let b13 := bSum hsum 5 8 13 r5 r8
                          let b3 := bDiff hsum 5 3 8 r5 r8
                          let b16 := bSum hsum 8 8 16 r8 r8
                          let b14 := bDiff hsum 35 14 8 r35 r8
                          let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 29 7 hd7 b29 b36 b2 b9 b16 b23 b30 b37 b3 b10 b17 hr b31 b38 b4)
                          let b32 := bSum hsum 8 24 32 r8 r24
                          let b12 := bHalf hsum 12 24 r24
                          let b18 := bDiff hsum 24 18 1 r24 r1
                          let b22 := bDiff hsum 24 22 5 r24 r5
                          let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 1 hd1 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 hr b21 b22 b23)
                          let b28 := bSum hsum 8 20 28 r8 r20
                          let b26 := bDiff hsum 20 26 5 r20 r5
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 26 6 hd6 b26 b32 b38 b3 b9 b15 b21 b27 b33 hr b4 b10 b16 b22 b28)
                          False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                        | false =>
                          let b8 : S 8 = false := h
                          let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 25 13 hd13 b25 b38 b10 b23 b36 b8 b21 b34 b6 b19 hr b4 b17 b30 b2)
                          let b16 := bHalf hsum 16 32 r32
                          let b14 := bDiff hsum 32 14 5 r32 r5
                          let b26 := bSum hsum 32 35 26 r32 r35
                          let b3 := bDiff hsum 32 3 35 r32 r35
                          let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 11 hd11 b16 b27 b38 b8 b19 b30 b0 b11 hr b33 b3 b14 b25 b36 b6)
                          let b20 := bDiff hsum 22 20 1 r22 r1
                          let b24 := bDiff hsum 22 24 5 r22 r5
                          let b13 := bSum hsum 22 32 13 r22 r32
                          let b28 := bDiff hsum 35 28 22 r35 r22
                          let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 4 hd4 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 hr b16 b20 b24 b28)
                          let b18 := bDiff hsum 35 18 12 r35 r12
                          let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 5 hd5 b14 b19 b24 b29 b34 hr b3 b8 b13 b18 b23 b28 b33 b38 b2)
                          let r9 : S 9 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 7 hd7 b2 hr b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18)
                          False.elim (cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40 b16 b33)
                      | false =>
                        let b5 : S 5 = false := h
                        match h : S 9 with
                        | true =>
                          let r9 : S 9 = true := h
                          let b10 := bSum hsum 1 9 10 r1 r9
                          let b8 := bDiff hsum 1 8 9 r1 r9
                          let b18 := bSum hsum 9 9 18 r9 r9
                          let b3 := bSum hsum 9 35 3 r9 r35
                          let b26 := bDiff hsum 9 26 35 r9 r35
                          match h : S 13 with
                          | true =>
                            let r13 : S 13 = true := h
                            let b14 := bSum hsum 1 13 14 r1 r13
                            let b12 := bDiff hsum 1 12 13 r1 r13
                            let b22 := bSum hsum 9 13 22 r9 r13
                            let b4 := bDiff hsum 9 4 13 r9 r13
                            let b37 := bDiff hsum 13 37 9 r13 r9
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 12 hd12 b10 b22 b34 b5 b17 b29 b0 b12 hr b36 b7 b19 b31 b2 b14)
                            let b11 := bDiff hsum 13 11 24 r13 r24
                            let b30 := bDiff hsum 24 30 13 r24 r13
                            let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 hr b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                            let b32 := bSum hsum 16 16 32 r16 r16
                            let b40 := bSum hsum 16 24 40 r16 r24
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 3 hd3 b31 b34 b37 b40 b2 b5 b8 b11 b14 b17 hr b23 b26 b29 b32)
                            False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                          | false =>
                            let b13 : S 13 = false := h
                            let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 18 hd18 b15 b33 b10 hr b5 b23 b0 b18 b36 b13 b31 b8 b26 b3 b21)
                            let b37 := bSum hsum 9 28 37 r9 r28
                            let b14 := bHalf hsum 14 28 r28
                            let b22 := bDiff hsum 28 22 9 r28 r9
                            match h : S 12 with
                            | true =>
                              let r12 : S 12 = true := h
                              let b11 := bDiff hsum 1 11 12 r1 r12
                              let b24 := bSum hsum 12 12 24 r12 r12
                              let b6 := bHalf hsum 6 12 r12
                              let b30 := bDiff hsum 12 30 1 r12 r1
                              let b40 := bSum hsum 12 28 40 r12 r28
                              let b16 := bDiff hsum 12 16 28 r12 r28
                              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 13 1 hd1 b13 b14 b15 b16 b17 b18 b19 hr b21 b22 b23 b24 b25 b26 b27)
                              let b32 := bSum hsum 12 20 32 r12 r20
                              let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 7 hd7 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 hr b11 b18 b25 b32)
                              let b39 := bSum hsum 4 35 39 r4 r35
                              False.elim (cAP hap 0 8 hd8 b0 b8 b16 b24 b32 b40 b7 b15 b23 b31 b39 b6 b14 b22 b30)
                            | false =>
                              let b12 : S 12 = false := h
                              let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 12 hd12 b10 b22 b34 b5 b17 b29 b0 b12 hr b36 b7 b19 b31 b2 b14)
                              let b11 := bSum hsum 24 28 11 r24 r28
                              let b4 := bDiff hsum 24 4 28 r24 r28
                              let b30 := bDiff hsum 35 30 24 r35 r24
                              let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 hr b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                              let b32 := bSum hsum 16 16 32 r16 r16
                              let b40 := bSum hsum 16 24 40 r16 r24
                              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 3 hd3 b31 b34 b37 b40 b2 b5 b8 b11 b14 b17 hr b23 b26 b29 b32)
                              False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                        | false =>
                          let b9 : S 9 = false := h
                          match h : S 11 with
                          | true =>
                            let r11 : S 11 = true := h
                            let b12 := bSum hsum 1 11 12 r1 r11
                            let b10 := bDiff hsum 1 10 11 r1 r11
                            let b22 := bSum hsum 11 11 22 r11 r11
                            let b26 := bHalf hsum 26 11 r11
                            let b24 := bDiff hsum 11 24 35 r11 r35
                            let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 b24 b36 b7 b19 b31 b2 hr b26 b38 b9)
                            let b13 := bDiff hsum 1 13 14 r1 r14
                            let b3 := bDiff hsum 11 3 14 r11 r14
                            let b28 := bSum hsum 14 14 28 r14 r14
                            let b8 := bSum hsum 14 35 8 r14 r35
                            let b20 := bDiff hsum 35 20 14 r35 r14
                            let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 12 hd12 b3 b15 b27 hr b10 b22 b34 b5 b17 b29 b0 b12 b24 b36 b7)
                            let b40 := bSum hsum 1 39 40 r1 r39
                            let b4 := bDiff hsum 35 4 39 r35 r39
                            let b37 := bSum hsum 39 39 37 r39 r39
                            let b16 := bDiff hsum 39 16 14 r39 r14
                            let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 1 hd1 b15 b16 b17 hr b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29)
                            let b32 := bSum hsum 14 18 32 r14 r18
                            let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 1 hd1 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 hr b31 b32 b33)
                            False.elim (cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                          | false =>
                            let b11 : S 11 = false := h
                            let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 2 hd2 b5 b7 b9 b11 hr b15 b17 b19 b21 b23 b25 b27 b29 b31 b33)
                            let b14 := bSum hsum 1 13 14 r1 r13
                            let b12 := bDiff hsum 1 12 13 r1 r13
                            let b26 := bSum hsum 13 13 26 r13 r13
                            let b22 := bDiff hsum 13 22 35 r13 r35
                            let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 hr b36 b7 b19 b31 b2 b14 b26 b38 b9)
                            let b37 := bSum hsum 13 24 37 r13 r24
                            let b18 := bDiff hsum 24 18 1 r24 r1
                            let b30 := bDiff hsum 24 30 13 r24 r13
                            match h : S 4 with
                            | true =>
                              let r4 : S 4 = true := h
                              let b3 := bDiff hsum 1 3 4 r1 r4
                              let b8 := bSum hsum 4 4 8 r4 r4
                              let b28 := bSum hsum 4 24 28 r4 r24
                              let b20 := bDiff hsum 4 20 24 r4 r24
                              let b39 := bSum hsum 4 35 39 r4 r35
                              let b32 := bDiff hsum 13 32 4 r13 r4
                              let b10 := bDiff hsum 35 10 4 r35 r4
                              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 19 3 hd3 b19 b22 b25 b28 b31 b34 b37 hr b2 b5 b8 b11 b14 b17 b20)
                              let b16 := bDiff hsum 24 16 40 r24 r40
                              False.elim (cAP hap 19 6 hd6 b19 b25 b31 b37 b2 b8 b14 b20 b26 b32 b38 b3 b9 b15 b21)
                            | false =>
                              let b4 : S 4 = false := h
                              let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 15 hd15 b7 b22 b37 b11 b26 b0 b15 b30 b4 b19 b34 hr b23 b38 b12)
                              let b16 := bSum hsum 8 8 16 r8 r8
                              let b32 := bSum hsum 8 24 32 r8 r24
                              let r3 : S 3 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 15 hd15 b14 b29 hr b18 b33 b7 b22 b37 b11 b26 b0 b15 b30 b4 b19)
                              let b6 := bSum hsum 3 3 6 r3 r3
                              let b39 := bDiff hsum 3 39 1 r3 r1
                              let b10 := bDiff hsum 3 10 13 r3 r13
                              let b20 := bDiff hsum 24 20 3 r24 r3
                              let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 31 7 hd7 b31 b38 b4 b11 b18 b25 b32 b39 b5 b12 b19 b26 b33 hr b6)
                              False.elim (cAP hap 12 9 hd9 b12 b21 b30 b39 b7 b16 b25 b34 b2 b11 b20 b29 b38 b6 b15)
                    | false =>
                      let b35 : S 35 = false := h
                      match h : S 37 with
                      | true =>
                        let r37 : S 37 = true := h
                        let b38 := bSum hsum 1 37 38 r1 r37
                        let b36 := bDiff hsum 1 36 37 r1 r37
                        let b39 := bHalf hsum 39 37 r37
                        let b5 := bDiff hsum 37 5 1 r37 r1
                        match h : S 7 with
                        | true =>
                          let r7 : S 7 = true := h
                          let b8 := bSum hsum 1 7 8 r1 r7
                          let b6 := bDiff hsum 1 6 7 r1 r7
                          let b14 := bSum hsum 7 7 14 r7 r7
                          let b24 := bHalf hsum 24 7 r7
                          let b3 := bSum hsum 7 37 3 r7 r37
                          let b30 := bDiff hsum 7 30 37 r7 r37
                          let b11 := bDiff hsum 37 11 7 r37 r7
                          let r22 : S 22 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 27 11 hd11 b27 b38 b8 b19 b30 b0 b11 hr b33 b3 b14 b25 b36 b6 b17)
                          let b20 := bDiff hsum 22 20 1 r22 r1
                          let b26 := bDiff hsum 22 26 7 r22 r7
                          let b18 := bSum hsum 22 37 18 r22 r37
                          let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 b26 b29 hr b35 b38 b0 b3)
                          let b13 := bSum hsum 22 32 13 r22 r32
                          let b10 := bDiff hsum 22 10 32 r22 r32
                          let b16 := bHalf hsum 16 32 r32
                          let b28 := bSum hsum 32 37 28 r32 r37
                          False.elim (cAP hap 6 5 hd5 b6 b11 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35)
                        | false =>
                          let b7 : S 7 = false := h
                          match h : S 9 with
                          | true =>
                            let r9 : S 9 = true := h
                            let b10 := bSum hsum 1 9 10 r1 r9
                            let b8 := bDiff hsum 1 8 9 r1 r9
                            let b18 := bSum hsum 9 9 18 r9 r9
                            let b28 := bDiff hsum 9 28 37 r9 r37
                            let b13 := bDiff hsum 37 13 9 r37 r9
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 18 hd18 b2 hr b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8)
                            let b11 := bDiff hsum 9 11 20 r9 r20
                            let b40 := bSum hsum 20 20 40 r20 r20
                            let b22 := bDiff hsum 20 22 1 r20 r1
                            let b30 := bDiff hsum 20 30 9 r20 r9
                            let b16 := bSum hsum 20 37 16 r20 r37
                            let b24 := bDiff hsum 37 24 20 r37 r20
                            False.elim (cAP hap 2 11 hd11 b2 b13 b24 b35 b5 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33)
                          | false =>
                            let b9 : S 9 = false := h
                            match h : S 11 with
                            | true =>
                              let r11 : S 11 = true := h
                              let b12 := bSum hsum 1 11 12 r1 r11
                              let b10 := bDiff hsum 1 10 11 r1 r11
                              let b22 := bSum hsum 11 11 22 r11 r11
                              let b26 := bHalf hsum 26 11 r11
                              match h : S 14 with
                              | true =>
                                let r14 : S 14 = true := h
                                let b13 := bDiff hsum 1 13 14 r1 r14
                                let b3 := bDiff hsum 11 3 14 r11 r14
                                let b28 := bSum hsum 14 14 28 r14 r14
                                let b18 := bDiff hsum 37 18 14 r37 r14
                                let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 39 5 hd5 b39 b3 hr b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27)
                                let b16 := bSum hsum 8 8 16 r8 r8
                                let b4 := bHalf hsum 4 8 r8
                                let b34 := bDiff hsum 8 34 1 r8 r1
                                let b6 := bDiff hsum 8 6 14 r8 r14
                                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 6 hd6 b3 b9 b15 b21 b27 b33 b39 b4 b10 b16 b22 b28 b34 hr b5)
                                let b32 := bDiff hsum 8 32 40 r8 r40
                                let b20 := bHalf hsum 20 40 r40
                                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 1 hd1 b15 b16 b17 b18 b19 b20 b21 b22 b23 hr b25 b26 b27 b28 b29)
                                False.elim (cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18)
                              | false =>
                                let b14 : S 14 = false := h
                                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 12 hd12 b5 b17 b29 b0 b12 hr b36 b7 b19 b31 b2 b14 b26 b38 b9)
                                let b13 := bDiff hsum 11 13 24 r11 r24
                                let b18 := bDiff hsum 24 18 1 r24 r1
                                let b28 := bDiff hsum 24 28 11 r24 r11
                                let b20 := bSum hsum 24 37 20 r24 r37
                                let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 18 hd18 b2 b20 b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 hr)
                                let b16 := bSum hsum 8 8 16 r8 r8
                                let b4 := bHalf hsum 4 8 r8
                                let b34 := bDiff hsum 8 34 1 r8 r1
                                let b3 := bDiff hsum 8 3 11 r8 r11
                                let b32 := bSum hsum 8 24 32 r8 r24
                                let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 3 hd3 b14 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 hr b9 b12 b15)
                                let b30 := bSum hsum 6 24 30 r6 r24
                                let r40 : S 40 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 5 hd5 b16 b21 b26 b31 b36 b0 b5 b10 b15 b20 b25 b30 b35 hr b4)
                                False.elim (cAP hap 14 6 hd6 b14 b20 b26 b32 b38 b3 b9 b15 b21 b27 b33 b39 b4 b10 b16)
                            | false =>
                              let b11 : S 11 = false := h
                              let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 2 hd2 b5 b7 b9 b11 hr b15 b17 b19 b21 b23 b25 b27 b29 b31 b33)
                              let b14 := bSum hsum 1 13 14 r1 r13
                              let b12 := bDiff hsum 1 12 13 r1 r13
                              let b26 := bSum hsum 13 13 26 r13 r13
                              let b24 := bDiff hsum 13 24 37 r13 r37
                              let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 12 hd12 b0 b12 b24 b36 b7 b19 b31 b2 b14 b26 b38 b9 b21 b33 hr)
                              let b3 := bDiff hsum 1 3 4 r1 r4
                              let b8 := bSum hsum 4 4 8 r4 r4
                              let b32 := bDiff hsum 13 32 4 r13 r4
                              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3)
                              let b16 := bDiff hsum 4 16 20 r4 r20
                              let b40 := bSum hsum 20 20 40 r20 r20
                              let b10 := bHalf hsum 10 20 r20
                              let b22 := bDiff hsum 20 22 1 r20 r1
                              let b34 := bDiff hsum 20 34 13 r20 r13
                              let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 24 4 hd4 b24 hr b32 b36 b40 b3 b7 b11 b15 b19 b23 b27 b31 b35 b39)
                              let r6 : S 6 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 32 4 hd4 b32 b36 b40 b3 b7 b11 b15 b19 b23 b27 b31 b35 b39 b2 hr)
                              False.elim (cAP hap 9 8 hd8 b9 b17 b25 b33 b0 b8 b16 b24 b32 b40 b7 b15 b23 b31 b39)
                      | false =>
                        let b37 : S 37 = false := h
                        let r39 : S 39 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 15 2 hd2 b15 b17 b19 b21 b23 b25 b27 b29 b31 b33 b35 b37 hr b0 b2)
                        let b40 := bSum hsum 1 39 40 r1 r39
                        let b38 := bDiff hsum 1 38 39 r1 r39
                        let b3 := bDiff hsum 39 3 1 r39 r1
                        match h : S 9 with
                        | true =>
                          let r9 : S 9 = true := h
                          let b10 := bSum hsum 1 9 10 r1 r9
                          let b8 := bDiff hsum 1 8 9 r1 r9
                          let b18 := bSum hsum 9 9 18 r9 r9
                          let b7 := bSum hsum 9 39 7 r9 r39
                          let b30 := bDiff hsum 9 30 39 r9 r39
                          let b11 := bDiff hsum 39 11 9 r39 r9
                          match h : S 14 with
                          | true =>
                            let r14 : S 14 = true := h
                            let b13 := bDiff hsum 1 13 14 r1 r14
                            let b5 := bDiff hsum 9 5 14 r9 r14
                            let b28 := bSum hsum 14 14 28 r14 r14
                            let b36 := bDiff hsum 14 36 9 r14 r9
                            let b12 := bSum hsum 14 39 12 r14 r39
                            let b16 := bDiff hsum 39 16 14 r39 r14
                            let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 18 hd18 b2 hr b38 b15 b33 b10 b28 b5 b23 b0 b18 b36 b13 b31 b8)
                            let b34 := bSum hsum 14 20 34 r14 r20
                            let b6 := bDiff hsum 14 6 20 r14 r20
                            let b22 := bDiff hsum 20 22 1 r20 r1
                            let r4 : S 4 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 hr b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5)
                            let b24 := bSum hsum 4 20 24 r4 r20
                            False.elim (cAP hap 7 3 hd3 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 b5 b8)
                          | false =>
                            let b14 : S 14 = false := h
                            match h : S 22 with
                            | true =>
                              let r22 : S 22 = true := h
                              let b13 := bDiff hsum 9 13 22 r9 r22
                              let b20 := bDiff hsum 22 20 1 r22 r1
                              let b28 := bDiff hsum 22 28 9 r22 r9
                              let b24 := bDiff hsum 39 24 22 r39 r22
                              let r34 : S 34 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 21 17 hd17 b21 b38 b14 b31 b7 b24 b0 b17 hr b10 b27 b3 b20 b37 b13)
                              let b12 := bDiff hsum 22 12 34 r22 r34
                              let b16 := bDiff hsum 34 16 9 r34 r9
                              let b32 := bSum hsum 34 39 32 r34 r39
                              let b5 := bDiff hsum 34 5 39 r34 r39
                              let b36 := bDiff hsum 39 36 34 r39 r34
                              let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 b20 b23 hr b29 b32 b35 b38 b0 b3)
                              let b4 := bDiff hsum 22 4 26 r22 r26
                              False.elim (cAP hap 0 4 hd4 b0 b4 b8 b12 b16 b20 b24 b28 b32 b36 b40 b3 b7 b11 b15)
                            | false =>
                              let b22 : S 22 = false := h
                              let r26 : S 26 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 15 hd15 b10 b25 b40 b14 b29 b3 b18 b33 b7 b22 b37 b11 hr b0 b15)
                              let b13 := bHalf hsum 13 26 r26
                              let b16 := bDiff hsum 26 16 1 r26 r1
                              let b24 := bDiff hsum 26 24 9 r26 r9
                              let b28 := bDiff hsum 39 28 26 r39 r26
                              let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 11 hd11 b2 b13 b24 b35 hr b16 b27 b38 b8 b19 b30 b0 b11 b22 b33)
                              let b6 := bSum hsum 1 5 6 r1 r5
                              let b4 := bDiff hsum 1 4 5 r1 r5
                              let b34 := bDiff hsum 5 34 39 r5 r39
                              let b20 := bDiff hsum 26 20 5 r26 r5
                              let r12 : S 12 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 10 1 hd1 b10 b11 hr b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24)
                              let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 7 hd7 b16 b23 b30 b37 b3 b10 b17 b24 b31 b38 b4 b11 b18 b25 hr)
                              let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 16 11 hd11 b16 b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 hr b6)
                              False.elim (cAP hap 0 17 hd17 b0 b17 b34 b10 b27 b3 b20 b37 b13 b30 b6 b23 b40 b16 b33)
                        | false =>
                          let b9 : S 9 = false := h
                          match h : S 11 with
                          | true =>
                            let r11 : S 11 = true := h
                            let b12 := bSum hsum 1 11 12 r1 r11
                            let b10 := bDiff hsum 1 10 11 r1 r11
                            let b22 := bSum hsum 11 11 22 r11 r11
                            let b26 := bHalf hsum 26 11 r11
                            let b28 := bDiff hsum 11 28 39 r11 r39
                            let b13 := bDiff hsum 39 13 11 r39 r11
                            match h : S 7 with
                            | true =>
                              let r7 : S 7 = true := h
                              let b8 := bSum hsum 1 7 8 r1 r7
                              let b6 := bDiff hsum 1 6 7 r1 r7
                              let b14 := bSum hsum 7 7 14 r7 r7
                              let b24 := bHalf hsum 24 7 r7
                              let b18 := bSum hsum 7 11 18 r7 r11
                              let b4 := bDiff hsum 7 4 11 r7 r11
                              let b5 := bSum hsum 7 39 5 r7 r39
                              let b32 := bDiff hsum 7 32 39 r7 r39
                              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 3 hd3 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15)
                              False.elim (cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 b24)
                            | false =>
                              let b7 : S 7 = false := h
                              match h : S 20 with
                              | true =>
                                let r20 : S 20 = true := h
                                let b32 := bDiff hsum 20 32 11 r20 r11
                                let b18 := bSum hsum 20 39 18 r20 r39
                                let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 3 5 hd5 b3 hr b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 b32)
                                let b16 := bSum hsum 8 8 16 r8 r8
                                let b4 := bHalf hsum 4 8 r8
                                let b34 := bDiff hsum 8 34 1 r8 r1
                                let b6 := bSum hsum 8 39 6 r8 r39
                                let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                                let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 23 3 hd3 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 b18 b21 hr)
                                False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                              | false =>
                                let b20 : S 20 = false := h
                                let r30 : S 30 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 22 18 hd18 b22 b40 b17 b35 b12 hr b7 b25 b2 b20 b38 b15 b33 b10 b28)
                                let b32 := bDiff hsum 39 32 30 r39 r30
                                match h : S 6 with
                                | true =>
                                  let r6 : S 6 = true := h
                                  let b5 := bDiff hsum 1 5 6 r1 r6
                                  let b36 := bDiff hsum 6 36 1 r6 r1
                                  let b24 := bDiff hsum 6 24 30 r6 r30
                                  let b4 := bSum hsum 6 39 4 r6 r39
                                  let b8 := bDiff hsum 39 8 6 r39 r6
                                  let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 4 hd4 b5 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 b8 b12 hr b20)
                                  let b14 := bDiff hsum 16 14 30 r16 r30
                                  let b18 := bDiff hsum 39 18 16 r39 r16
                                  False.elim (cAP hap 3 5 hd5 b3 b8 b13 b18 b23 b28 b33 b38 b2 b7 b12 b17 b22 b27 b32)
                                | false =>
                                  let b6 : S 6 = false := h
                                  let r14 : S 14 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 14 3 hd3 hr b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15)
                                  let b16 := bDiff hsum 14 16 30 r14 r30
                                  let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 17 3 hd3 b17 b20 b23 b26 b29 b32 b35 b38 b0 b3 b6 b9 b12 b15 hr)
                                  let b4 := bDiff hsum 14 4 18 r14 r18
                                  let b36 := bSum hsum 18 18 36 r18 r18
                                  let b24 := bDiff hsum 18 24 1 r18 r1
                                  let b34 := bDiff hsum 18 34 11 r18 r11
                                  let r5 : S 5 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 4 3 hd3 b4 b7 b10 b13 b16 b19 b22 b25 b28 b31 b34 b37 b40 b2 hr)
                                  let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 4 hd4 b9 b13 b17 b21 b25 b29 b33 b37 b0 b4 hr b12 b16 b20 b24)
                                  False.elim (cAP hap 3 19 hd19 b3 b22 b0 b19 b38 b16 b35 b13 b32 b10 b29 b7 b26 b4 b23)
                          | false =>
                            let b11 : S 11 = false := h
                            let r13 : S 13 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 9 2 hd2 b9 b11 hr b15 b17 b19 b21 b23 b25 b27 b29 b31 b33 b35 b37)
                            let b14 := bSum hsum 1 13 14 r1 r13
                            let b12 := bDiff hsum 1 12 13 r1 r13
                            let b26 := bSum hsum 13 13 26 r13 r13
                            match h : S 6 with
                            | true =>
                              let r6 : S 6 = true := h
                              let b7 := bSum hsum 1 6 7 r1 r6
                              let b5 := bDiff hsum 1 5 6 r1 r6
                              let b36 := bDiff hsum 6 36 1 r6 r1
                              let b4 := bSum hsum 6 39 4 r6 r39
                              let b34 := bDiff hsum 13 34 6 r13 r6
                              let b8 := bDiff hsum 39 8 6 r39 r6
                              let r24 : S 24 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 0 12 hd12 b0 b12 hr b36 b7 b19 b31 b2 b14 b26 b38 b9 b21 b33 b4)
                              let b30 := bSum hsum 6 24 30 r6 r24
                              let b18 := bDiff hsum 6 18 24 r6 r24
                              let b22 := bSum hsum 24 39 22 r24 r39
                              let r16 : S 16 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 5 11 hd11 b5 hr b27 b38 b8 b19 b30 b0 b11 b22 b33 b3 b14 b25 b36)
                              let b10 := bDiff hsum 6 10 16 r6 r16
                              let b32 := bSum hsum 16 16 32 r16 r16
                              let r20 : S 20 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 3 hd3 b2 b5 b8 b11 b14 b17 hr b23 b26 b29 b32 b35 b38 b0 b3)
                              False.elim (cAP hap 12 11 hd11 b12 b23 b34 b4 b15 b26 b37 b7 b18 b29 b40 b10 b21 b32 b2)
                            | false =>
                              let b6 : S 6 = false := h
                              match h : S 20 with
                              | true =>
                                let r20 : S 20 = true := h
                                let b7 := bDiff hsum 13 7 20 r13 r20
                                let b10 := bHalf hsum 10 20 r20
                                let b22 := bDiff hsum 20 22 1 r20 r1
                                let b34 := bDiff hsum 20 34 13 r20 r13
                                let b18 := bSum hsum 20 39 18 r20 r39
                                let r36 : S 36 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 6 15 hd15 b6 b21 hr b10 b25 b40 b14 b29 b3 b18 b33 b7 b22 b37 b11)
                                let b8 := bSum hsum 13 36 8 r13 r36
                                let b16 := bDiff hsum 20 16 36 r20 r36
                                False.elim (cAP hap 10 15 hd15 b10 b25 b40 b14 b29 b3 b18 b33 b7 b22 b37 b11 b26 b0 b15)
                              | false =>
                                let b20 : S 20 = false := h
                                let r32 : S 32 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 11 3 hd3 b11 b14 b17 b20 b23 b26 b29 hr b35 b38 b0 b3 b6 b9 b12)
                                let b4 := bSum hsum 13 32 4 r13 r32
                                let b16 := bHalf hsum 16 32 r32
                                let b10 := bDiff hsum 32 10 1 r32 r1
                                let b22 := bDiff hsum 32 22 13 r32 r13
                                let b30 := bSum hsum 32 39 30 r32 r39
                                let b7 := bDiff hsum 32 7 39 r32 r39
                                let b34 := bDiff hsum 39 34 32 r39 r32
                                let r28 : S 28 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 2 12 hd12 b2 b14 b26 b38 b9 b21 b33 b4 b16 hr b40 b11 b23 b35 b6)
                                let r8 : S 8 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 7 15 hd15 b7 b22 b37 b11 b26 b0 b15 b30 b4 b19 b34 hr b23 b38 b12)
                                let b5 := bDiff hsum 8 5 13 r8 r13
                                let b36 := bSum hsum 8 28 36 r8 r28
                                let b24 := bDiff hsum 8 24 32 r8 r32
                                let r18 : S 18 = true := Bool.eq_true_of_not_eq_false (fun hr => cAP hap 35 3 hd3 b35 b38 b0 b3 b6 b9 b12 b15 hr b21 b24 b27 b30 b33 b36)
                                False.elim (cAP hap 0 5 hd5 b0 b5 b10 b15 b20 b25 b30 b35 b40 b4 b9 b14 b19 b24 b29)

end SchurVDW.Period41Tree
