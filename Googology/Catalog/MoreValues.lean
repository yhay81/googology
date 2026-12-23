import Googology.Catalog.Ackermann
import Googology.Catalog.BowersArrays
import Googology.Catalog.FriedmanBounds
import Googology.Catalog.Goodstein
import Googology.Catalog.WordUpperBounds
import Googology.Notation.AckermannLevels
import Googology.Notation.ArrowBases
import Googology.Notation.CounterRuns
import Googology.Notation.DiagonalIterates
import Googology.Notation.LinearArrayLevels

/-!
# More values on the scale

The edges here place function values that entered the register as neighbours of other values. An
edge between two functions can do that for several values at once.
-/

namespace Googology

/-! ## A word problem -/

/-- The bound m(83) ≤ f_ω(85) is at most 3 ↑⁸⁵ 3, and the boogol is 10 ↑¹⁰⁰ 10. -/
@[googol_edge] theorem friedmanM_eighty_three_lt_boogol : friedmanM 83 < boogol := by
  -- The number of arrows stays a variable, so that Lean never evaluates the numbers.
  have level {r : ℕ} (h : r + 2 ≤ 100) : Wainer.block 1 (r + 2) < arrow 10 100 10 := by
    have h1 := DiagonalIterates.two_mul_block_le (r := r + 1) (n := r + 2) rfl rfl
    have h2 := ArrowBases.add_nine_le_threes r
    have h3 := ArrowBases.two_mul_threes_le r
    calc Wainer.block 1 (r + 2) ≤ arrow3 (r + 1) (r + 2 + (r + 2)) := by omega
      _ ≤ arrow3 (r + 2) 3 := ArrowBases.arrow3_le_threes_succ (by omega)
      _ ≤ arrow3 100 3 := arrow3_level_mono h (by decide)
      _ ≤ arrow 10 100 3 := arrow3_le_arrow_ten 100 3
      _ < arrow 10 100 10 := ArrowBases.arrow_strict (by decide) 100 (by decide)
  exact (friedmanM_le_wainerOmega 83 (Nat.zero_le _)).trans_lt
    (Nat.cast_lt.mpr (level (r := 83) (by decide)))

/-! ## Level ω² -/

/-- Level ω² at three is level ω·2 + 3 at three. A fourth entry of three is worth ω·2, and a third
entry of four is worth three more levels. The baggol has one hundred there. -/
@[googol_edge] theorem wainerOmegaSquared_lt_baggol : wainerOmegaSquared 3 < baggol := by
  apply Nat.cast_lt.mpr
  refine (LinearArrayLevels.rise_block_lt_array 2 3 (by decide : 1 ≤ 3)).trans_le ?_
  rw [LinearArray.Order.value_eq_run, LinearArray.Order.value_eq_run]
  exact LinearArray.Order.run_controls_le (by decide) (by decide) (by decide) (by simp)

/-! ## The Ackermann–Péter diagonal -/

private theorem ackermann_le_friedmanVector {n : ℕ} (hn : 3 ≤ n) :
    ackermann n ≤ friedmanVector (n + 1) := by
  obtain ⟨m, hm, u, hu, bad⟩ := CounterRuns.exists_tuple_run n 1
  have h := AckermannLevels.ack_add_four_le hn
  rw [show 1 + 2 = 3 from rfl] at hm
  rw [friedmanVector, ite_eq_right (Nat.succ_ne_zero n)]
  exact (Nat.cast_le.mpr (by omega : ack n n ≤ m - 1)).trans (le_supOf ⟨fun i => u (i + 1),
    fun i => (hu _ (by omega) (by omega)).2,
    fun i j h => bad _ _ (by omega) (Nat.succ_lt_succ h) (by omega)⟩)

/-- Counting down in n + 1 coordinates takes 2 ↑ⁿ 3 − 4 steps, and A(n, n) = 2 ↑ⁿ⁻² (n + 3) − 3 is
smaller from n = 3 on. The threshold ten is not the least one. It keeps the comparison to numbers
that are in the register. -/
@[googol_edge] theorem ackermann_le_friedmanVector_succ :
    Fn.LeAffine 10 1 1 ackermann friedmanVector := by
  intro n hn
  rw [Nat.one_mul]
  exact ackermann_le_friedmanVector (by omega)

/-- Level ω at n is at most a quarter of 2 ↑ⁿ⁻¹ (n + 4), and A(n + 1, n + 1) is 2 ↑ⁿ⁻¹ (n + 4) − 3.
Four is not the least threshold, because f_ω(3) = 402653184 · 2 ^ 402653184 is also below
A(4, 4) = 2↑↑7 − 3. It keeps the comparison to numbers that are in the register. -/
@[googol_edge] theorem wainerOmega_le_ackermann_succ :
    Fn.LeAffine 4 1 1 wainerOmega ackermann := by
  intro n hn
  rw [Nat.one_mul]
  exact Nat.cast_le.mpr (AckermannLevels.block_le_ack hn)

/-! ## The first Ackermann numbers -/

/-- 2↑↑2 = 4. -/
@[googol_edge] theorem ackermannNumber_two : ackermannNumber 2 = 4 :=
  congrArg Nat.cast (ArrowBases.arrow_two_two 2)

end Googology
