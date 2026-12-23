import Googology.Catalog.MoreValues

/-!
# Places for single values

A comparison of two functions is read only at a few arguments. The edges here place values at some
others that are in the register.
-/

namespace Googology

open ArrowBases

/-! ## Below the second Graham number -/

/-- A(n, n) is at most level ω at n, which is at most 3 ↑²ⁿ 3. The arrow count of g₂ is g₁ = 3 ↑⁴ 3,
and for n = 3↑↑3 it is much more than 2n. -/
@[googol_edge] theorem ackermann_lt_grahamG_two : ackermann 7625597484987 < grahamG 2 := by
  apply Nat.cast_lt.mpr
  have key {n : ℕ} (hn : threes 2 = n) : ack n n < grahamSeq 2 := by
    have h2 := add_nine_le_threes 2
    have h3 : 2 * n + 9 ≤ threes 3 := hn ▸ two_mul_threes_le 2
    have h4 : threes 3 < threes 4 := threes_strict (by decide)
    calc ack n n ≤ Wainer.block 1 n := DiagonalScale.ack_le_block (by omega)
      _ ≤ threes (2 * n) := block_le_threes (by omega)
      _ < threes (threes 4) := threes_strict (by omega)
      _ = grahamSeq 2 := (DiagonalIterates.grahamSeq_eq 2).symm
  exact key arrow3_two_three

end Googology
