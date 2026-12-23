import Googology.Catalog.ArrowScale
import Googology.Catalog.FunctionScale
import Googology.Notation.DiagonalIterates

/-!
# Single values of the functions on the scale of numbers

`FunctionScale` orders the functions. The edges here place single values of them between their
neighbours among the named numbers.
-/

namespace Googology

open ArrowBases DiagonalScale DiagonalIterates

/-! ## The Ackermann–Péter diagonal -/

/-- A(5, 5) + 3 = 2↑↑↑8, and two more steps pay for base three. -/
@[googol_edge] theorem pent3_six_lt_ackermann_five : pent3 6 < ackermann 5 := by
  apply Nat.cast_lt.mpr
  have h1 : ack 5 5 + 3 = arrow 2 3 8 := ack_add_three 3 5
  have h2 : 2 * arrow3 3 6 + 1 ≤ arrow 2 3 8 := two_mul_arrow3_succ_le 1 6
  have h3 := three_mul_le_arrow3 3 6
  omega

/-- A(5, 5) + 3 = 2↑↑↑8 is smaller than 3↑↑↑11 in the base and in the right argument. -/
@[googol_edge] theorem ackermann_five_lt_pent3 : ackermann 5 < pent3 11 := by
  apply Nat.cast_lt.mpr
  have h1 : ack 5 5 + 3 = arrow 2 3 8 := ack_add_three 3 5
  have h2 : arrow 2 3 8 ≤ arrow3 3 8 := arrow_base_mono le_rfl (by decide) 3 8
  have h3 : arrow3 3 8 < arrow3 3 11 := arrow3_strictMono 2 (by decide)
  omega

/-! ## Pentation with base two -/

private theorem binaryPentation_three_eq : arrow 2 3 3 = 65536 := by
  have step (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow, arrow_one]
  rw [show arrow 2 3 3 = arrow 2 2 (arrow 2 3 2) from arrow_succ_succ 2 2 2, arrow_two_two]
  norm_num [step, show arrow 2 2 0 = 1 by rw [arrow]]

/-- 2↑↑↑3 = 2↑↑4 = 65536. -/
@[googol_edge] theorem four_thousand_lt_pentation_three : 4098 < binaryPentation 3 := by
  change ((4098 : ℕ) : ℕ∞) < (arrow 2 3 3 : ℕ)
  rw [binaryPentation_three_eq]
  exact Nat.cast_lt.mpr (by decide)

/-- 2↑↑↑3 = 65536. -/
@[googol_edge] theorem pentation_three_lt : binaryPentation 3 < 187205 := by
  change ((arrow 2 3 3 : ℕ) : ℕ∞) < (187205 : ℕ)
  rw [binaryPentation_three_eq]
  exact Nat.cast_lt.mpr (by decide)

/-! ## Graham's sequence and level ω + 1 -/

/-- Level ω at three is below 3↑↑6, far below the first Graham term. Two more steps on each side
keep that order. -/
@[googol_edge] theorem wainerOmegaSucc_lt_grahamG : wainerOmegaSucc 3 < grahamG 3 := by
  apply Nat.cast_lt.mpr
  have first : 2 * Wainer.block 1 3 < threes 4 := calc
    2 * Wainer.block 1 3 ≤ arrow3 2 6 := two_mul_block_le rfl rfl
    _ < arrow3 2 (arrow3 2 3) := arrow3_strictMono 1 (by rw [arrow3_two_three]; decide)
    _ = threes 3 := (arrow3_succ_three 2).symm
    _ ≤ threes 4 := threes_strict.monotone (by decide)
  -- The value at three becomes a variable, so that Lean never evaluates it.
  have two {x y : ℕ} (hx : 1 ≤ x) (h : 2 * x < y) :
      Wainer.block 1 (Wainer.block 1 x) < threes (threes y) := by
    have : 2 * Wainer.block 1 (Wainer.block 1 x) < threes (threes y) :=
      two_mul_iterate_block_lt hx h 2
    omega
  rw [rise_one_three, grahamSeq_eq]
  exact two ((by decide : 1 ≤ 3).trans (Wainer.le_block 1 3)) first

/-- Graham and Rothschild make seven steps from 12 and Graham's sequence four steps from four.
Two of the additional arrows pay for base three. -/
@[googol_edge] theorem grahamG_four_lt_grahamRothschild : grahamG 4 < grahamRothschild := by
  apply Nat.cast_lt.mpr
  have h1 := grahamSeq_strictMono (by decide : 4 < 7)
  have h2 := iterate_threes_add_three_le (by decide : 1 ≤ 4) (by decide : 4 + 3 ≤ 12) 7
  rw [← grahamSeq_eq] at h2
  omega

/-! ## Level ω² -/

/-- Biggol repeats the passage to an iteration a hundred times above level ω. Level ω² at three
passes through level ω·2 at arguments above a hundred, and there it repeats it more often. -/
@[googol_edge] theorem biggol_lt_wainerOmegaSquared : biggol < wainerOmegaSquared 3 :=
  Nat.cast_lt.mpr (array_lt_block_three (c := 99) (by decide) (by decide))

end Googology
