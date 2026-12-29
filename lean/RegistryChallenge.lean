-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Statements of the main theorems

Theorem 1.1, Corollary 4.1, Lemma 5.1, Theorem 6.1, and the Section 3.1 CNF encoding
equivalence and clause-count theorems of version 2 of the paper, together with all
definitions they use. Proofs are left open here and proved in `SchurVDW`.
-/

@[expose] public section

namespace SchurVDW

/-- A red set `R` contains a red Schur triple `x + y = z` in `{1, ..., N}`, allowing `x = y`. -/
def HasRedSum (N : ℕ) (R : Finset ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ N ∧ x ∈ R ∧ y ∈ R ∧ x + y ∈ R

/-- A red set `R` leaves a blue `t`-term arithmetic progression `a, a + d, ..., a + (t-1)d`
of positive common difference `d ≥ 1` inside `{1, ..., N}`. -/
def HasBlueAP (N t : ℕ) (R : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ ∀ j : ℕ, j < t → a + j * d ≤ N ∧ a + j * d ∉ R

/-- A red--blue coloring of `{1, ..., N}` (given by its set `R` of red positions) is admissible
at length `t` if `R ⊆ {1, ..., N}` and it contains neither a red Schur triple (allowing `x = y`)
nor a blue `t`-term arithmetic progression of positive common difference. -/
def IsAdmissible (N t : ℕ) (R : Finset ℕ) : Prop :=
  R ⊆ Finset.Icc 1 N ∧ ¬ HasRedSum N R ∧ ¬ HasBlueAP N t R

/-- `{1, ..., N}` admits at least one admissible red--blue coloring at length `t`. -/
def HasAdmissible (N t : ℕ) : Prop :=
  ∃ R : Finset ℕ, IsAdmissible N t R

/-- `N` is the Schur--van der Waerden number `SW(t)`: the least positive integer `N ≥ 1` for
which `{1, ..., N}` admits no admissible coloring at length `t`. -/
def IsSWNumber (t N : ℕ) : Prop :=
  1 ≤ N ∧ ¬ HasAdmissible N t ∧ ∀ M : ℕ, 1 ≤ M → M < N → HasAdmissible M t

/-- A signed Boolean literal: `pos = true` represents `X_var` (red), `pos = false` represents
`¬ X_var` (blue). -/
structure Lit where
  var : ℕ
  pos : Bool
deriving DecidableEq, Repr

/-- A CNF clause, represented as a list of literals. -/
abbrev Clause := List Lit

/-- A CNF formula, represented as a list of clauses. -/
abbrev CNF := List Clause

/-- The sum clause for `x ≤ y`: binary `¬ X_x ∨ ¬ X_{2x}` when `x = y` (duplicate literal
omitted), and ternary `¬ X_x ∨ ¬ X_y ∨ ¬ X_{x+y}` when `x < y`. -/
def sumClause (x y : ℕ) : Clause :=
  if x = y then [⟨x, false⟩, ⟨x + y, false⟩]
  else [⟨x, false⟩, ⟨y, false⟩, ⟨x + y, false⟩]

/-- All sum clauses of `F_{N,t}` in increasing lexicographic order of `(x, y)` with
`1 ≤ x ≤ y` and `x + y ≤ N`. -/
def sumClauses (N : ℕ) : CNF :=
  ((List.range N).map (· + 1)).flatMap fun x =>
    ((List.range N).map (· + 1)).filterMap fun y =>
      if x ≤ y ∧ x + y ≤ N then some (sumClause x y) else none

/-- The progression clause `⋁_{j=0}^{t-1} X_{a + j d}` in increasing order of positions. -/
def apClause (a d t : ℕ) : Clause :=
  (List.range t).map fun j => ⟨a + j * d, true⟩

/-- All `t`-term progression clauses of `F_{N,t}` in increasing lexicographic order of `(d, a)`
with `a, d ≥ 1` and `a + (t - 1) d ≤ N` (for `t ≥ 2`). -/
def apClauses (N : ℕ) : ℕ → CNF
  | 0 => []
  | 1 => []
  | t' + 2 =>
    ((List.range N).map (· + 1)).flatMap fun d =>
      ((List.range N).map (· + 1)).filterMap fun a =>
        if a + (t' + 1) * d ≤ N then some (apClause a d (t' + 2)) else none

/-- The unrestricted base Boolean CNF formula `F_{N,t}` of Section 3.1. -/
def formula (N t : ℕ) : CNF :=
  sumClauses N ++ apClauses N t

/-- A truth assignment `v : ℕ → Bool` satisfies literal `l`. -/
def SatisfiesLit (v : ℕ → Bool) (l : Lit) : Prop :=
  v l.var = l.pos

/-- A truth assignment satisfies a clause when at least one literal in the clause holds. -/
def SatisfiesClause (v : ℕ → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, SatisfiesLit v l

/-- A truth assignment satisfies a CNF formula when it satisfies every clause. -/
def SatisfiesCNF (v : ℕ → Bool) (F : CNF) : Prop :=
  ∀ c ∈ F, SatisfiesClause v c

/-- A CNF formula is satisfiable if some truth assignment satisfies every clause. -/
def IsSatisfiable (F : CNF) : Prop :=
  ∃ v : ℕ → Bool, SatisfiesCNF v F

/-- Satisfaction of a CNF formula by a Boolean assignment restricted to variables in `{1, ..., N}`. -/
def SatisfiesOn (N : ℕ) (v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool) (F : CNF) : Prop :=
  SatisfiesCNF (fun i => if h : 1 ≤ i ∧ i ≤ N then v ⟨i, h⟩ else false) F

/-- An integer modulus `q ≥ 2` (composite moduli allowed) is admissible at length `t` if some
sum-free subset `A ⊆ ZMod q` (disallowing `x + y ∈ A` for all `x, y ∈ A`, including `x = y`)
meets every `t`-term cyclic progression `(a + j d)_{j=0}^{t-1}` with `d ≠ 0` in `ZMod q`. -/
def IsCyclicAdmissible (t q : ℕ) : Prop :=
  2 ≤ q ∧ ∃ A : Set (ZMod q),
    (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) ∧
    (∀ a d : ZMod q, d ≠ 0 → ∃ j : ℕ, j < t ∧ a + (j : ZMod q) * d ∈ A)

/-- `q` is the largest admissible cyclic modulus `M(t)` at length `t`. -/
def IsLargestCyclicModulus (t q : ℕ) : Prop :=
  IsCyclicAdmissible t q ∧ ∀ q' : ℕ, IsCyclicAdmissible t q' → q' ≤ q

/-- A coloring `R` of `{1, ..., N}` has period `m ≥ 1` if positions `i` and `i + m` agree
whenever both lie in `{1, ..., N}`. -/
def HasPeriod (N m : ℕ) (R : Finset ℕ) : Prop :=
  1 ≤ m ∧ ∀ i : ℕ, 1 ≤ i → i + m ≤ N → (i ∈ R ↔ i + m ∈ R)

/-- `m` is the shortest period of coloring `R` on `{1, ..., N}`. -/
def HasShortestPeriod (N m : ℕ) (R : Finset ℕ) : Prop :=
  HasPeriod N m R ∧ ∀ m' : ℕ, 1 ≤ m' → m' < m → ¬ HasPeriod N m' R

/-- Periodic coloring of `{1, ..., N}` coloring position `i` red iff `i % q ∈ B`. -/
def periodicColoring (N q : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun i => i % q ∈ B)

/-- The mod-29 red residue set `B = {1, 3, 7, 12, 17, 22, 26, 28}` of Section 2. -/
def redResidues29 : Finset ℕ :=
  {1, 3, 7, 12, 17, 22, 26, 28}

/-- The mod-41 red residue set `R = {1, 4, 10, 16, 18, 23, 25, 31, 37, 40}` of Section 2. -/
def redResidues41 : Finset ℕ :=
  {1, 4, 10, 16, 18, 23, 25, 31, 37, 40}

/-- The reference period-41 coloring of `{1, ..., 575}` red on `redResidues41` modulo 41. -/
def refColoring575 : Finset ℕ :=
  periodicColoring 575 41 redResidues41

/-- Hamming distance between two colorings `A` and `B` on `{1, ..., N}`: the number of
positions `i ∈ {1, ..., N}` where `A` and `B` disagree. -/
def hammingDist (N : ℕ) (A B : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i => decide (i ∈ A) ≠ decide (i ∈ B))).card

/-- **Theorem 1.1 (length 13).** Given the explicit external unsatisfiability premise for the
base CNF formula `F_{350,13}`, we have `SW(13) = 350`. -/
theorem theorem_1_1_len13 (hunsat13 : ¬ IsSatisfiable (formula 350 13)) :
    IsSWNumber 13 350 := by
  sorry

/-- **Theorem 1.1 (length 14).** Given the explicit external unsatisfiability premise for the
base CNF formula `F_{379,14}`, we have `SW(14) = 379`. -/
theorem theorem_1_1_len14 (hunsat14 : ¬ IsSatisfiable (formula 379 14)) :
    IsSWNumber 14 379 := by
  sorry

/-- **Theorem 1.1 (length 15).** Given the explicit external unsatisfiability premise for the
base CNF formula `F_{576,15}`, we have `SW(15) = 576`. -/
theorem theorem_1_1_len15 (hunsat15 : ¬ IsSatisfiable (formula 576 15)) :
    IsSWNumber 15 576 := by
  sorry

/-- **Corollary 4.1 (length 13).** Given the explicit external unsatisfiability premise for
`F_{350,13}`, the largest admissible cyclic modulus (allowing composite moduli and all nonzero
cyclic steps) at length `13` is `M(13) = 29`. -/
theorem corollary_4_1_len13 (hunsat13 : ¬ IsSatisfiable (formula 350 13)) :
    IsLargestCyclicModulus 13 29 := by
  sorry

/-- **Corollary 4.1 (length 14).** Given the explicit external unsatisfiability premise for
`F_{379,14}`, the largest admissible cyclic modulus at length `14` is `M(14) = 29`. -/
theorem corollary_4_1_len14 (hunsat14 : ¬ IsSatisfiable (formula 379 14)) :
    IsLargestCyclicModulus 14 29 := by
  sorry

/-- **Corollary 4.1 (length 15).** Given the explicit external unsatisfiability premise for
`F_{576,15}`, the largest admissible cyclic modulus at length `15` is `M(15) = 41`. -/
theorem corollary_4_1_len15 (hunsat15 : ¬ IsSatisfiable (formula 576 15)) :
    IsLargestCyclicModulus 15 41 := by
  sorry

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
      ∀ R : Finset ℕ, R ∈ S ↔ IsAdmissible 378 14 R ∧ HasShortestPeriod 378 29 R) := by
  sorry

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
      30 ≤ hammingDist 575 R refColoring575) := by
  sorry

/-- **Section 3.1 (CNF encoding equivalence, unconditional).** For all `N ≥ 1` and `t ≥ 2`,
satisfying Boolean assignments of `F_{N,t}` on `{1, ..., N}` correspond bijectively to
admissible colorings of `{1, ..., N}` at length `t`, and `F_{N,t}` is satisfiable iff
`{1, ..., N}` has an admissible coloring at length `t`. -/
theorem formula_equiv_admissible (N t : ℕ) (hN : 1 ≤ N) (ht : 2 ≤ t) :
    Nonempty ({ v : { i : ℕ // 1 ≤ i ∧ i ≤ N } → Bool // SatisfiesOn N v (formula N t) } ≃
      { R : Finset ℕ // IsAdmissible N t R }) ∧
    (IsSatisfiable (formula N t) ↔ HasAdmissible N t) := by
  sorry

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
      (formula 576 15).length = 94506) := by
  sorry

end SchurVDW
