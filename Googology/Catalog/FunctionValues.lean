import Googology.Catalog.ArrowScale
import Googology.Catalog.FunctionScale

/-!
# Single values of the functions on the scale of numbers

`FunctionScale` orders the functions. The edges here place single values of them between their
neighbours among the named numbers.
-/

namespace Googology

open ArrowBases DiagonalScale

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

end Googology
