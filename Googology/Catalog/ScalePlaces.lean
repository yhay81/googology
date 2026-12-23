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

/-! ## Friedman's vectors -/

private theorem ackermann_le_vector {n : ℕ} (hn : 3 ≤ n) :
    ackermann n ≤ friedmanVector (n + 1) := by
  obtain ⟨m, hm, u, hu, bad⟩ := CounterRuns.exists_tuple_run n 1
  have h := AckermannLevels.ack_add_four_le hn
  rw [show 1 + 2 = 3 from rfl] at hm
  rw [friedmanVector, ite_eq_right (Nat.succ_ne_zero n)]
  exact (Nat.cast_le.mpr (by omega : ack n n ≤ m - 1)).trans (le_supOf ⟨fun i => u (i + 1),
    fun i => (hu _ (by omega) (by omega)).2,
    fun i j h => bad _ _ (by omega) (Nat.succ_lt_succ h) (by omega)⟩)

@[googol_edge] theorem ackermann_six_le_friedmanVector : ackermann 6 ≤ friedmanVector 7 :=
  ackermann_le_vector (by decide)

@[googol_edge] theorem ackermann_seven_le_friedmanVector : ackermann 7 ≤ friedmanVector 8 :=
  ackermann_le_vector (by decide)

/-- Counting down in five coordinates takes 2 ↑⁴ 3 − 4 steps, and 2 ↑⁴ 3 is 2↑↑65536. -/
@[googol_edge] theorem tetr3_lt_friedmanVector_five : tetr3 259 < friedmanVector 5 := by
  obtain ⟨m, hm, u, hu, bad⟩ := CounterRuns.exists_tuple_run 4 1
  have tower : arrow 2 4 3 = arrow 2 2 (2 ^ 16) := by
    rw [show arrow 2 4 3 = arrow 2 3 (arrow 2 4 2) from arrow_succ_succ 2 3 2, arrow_two_two,
      show arrow 2 3 4 = arrow 2 2 (arrow 2 3 3) from arrow_succ_succ 2 2 3,
      show arrow 2 3 3 = arrow 2 2 (arrow 2 3 2) from arrow_succ_succ 2 2 2, arrow_two_two]
    congr 1
    rw [show arrow 2 2 4 = arrow 2 1 (arrow 2 2 3) from arrow_succ_succ 2 1 3, arrow_one,
      show arrow 2 2 3 = arrow 2 1 (arrow 2 2 2) from arrow_succ_succ 2 1 2, arrow_two_two,
      arrow_one]
    rfl
  have key {w : ℕ} (h1 : 2 ≤ w) (h2 : w + 2 < 2 ^ 16) : 2 * arrow3 2 w + 1 < arrow 2 4 3 :=
    tower ▸ (two_mul_arrow3_succ_le 0 w).trans_lt (binaryArrow_strict 2 h2)
  have h := key (w := 259) (by decide) (by decide)
  have large := succ_le_arrow3_succ 1 259
  change 259 + 1 ≤ arrow3 2 259 at large
  rw [show 1 + 2 = 3 from rfl] at hm
  rw [friedmanVector, ite_eq_right (by decide)]
  exact (Nat.cast_lt.mpr (by omega : arrow3 2 259 < m - 1)).trans_le
    (le_supOf ⟨fun i => u (i + 1), fun i => (hu _ (by omega) (by omega)).2,
      fun i j h => bad _ _ (by omega) (Nat.succ_lt_succ h) (by omega)⟩)

end Googology
