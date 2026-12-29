-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Definitions for Schur--van der Waerden thresholds, cyclic moduli, and periodic colorings

All definitions used by the main statements of version 2 of the paper live in this single file.
A red--blue coloring of `{1, ..., N}` is represented by its finite subset `R ⊆ Finset.Icc 1 N`
of red positions (so blue positions are `{1, ..., N} \ R`), with no symmetry or periodicity
restriction.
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

end SchurVDW
