import Googology.Catalog.CubeRamsey
import Googology.Notation.BinaryArrow

/-!
# A lower bound for Lipka's tower bound
-/

namespace Googology

private theorem arrow_two_two_four : arrow 2 2 4 = 65536 := by
  have step (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow, arrow_one]
  norm_num [step, show arrow 2 2 0 = 1 by rw [arrow]]

private theorem c187205_lt_arrow_two_two_five : (187205 : ℕ) < arrow 2 2 5 := by
  have h5 : arrow 2 2 5 = 2 ^ arrow 2 2 4 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, arrow, arrow_one]
  calc 187205 < 2 ^ 18 := by norm_num
    _ ≤ 2 ^ arrow 2 2 4 := Nat.pow_le_pow_right (by decide) (by
        rw [arrow_two_two_four]; norm_num)
    _ = arrow 2 2 5 := h5.symm

private theorem five_le_arrow_two_two_5138 : 5 ≤ arrow 2 2 5138 := by
  have hmono := (binaryArrow_strict 2).monotone (show 5 ≤ 5138 by norm_num)
  exact (show 5 ≤ 187205 by norm_num).trans
    (c187205_lt_arrow_two_two_five.trans_le hmono).le

/-- Lipka's tower bound `2↑↑(2↑↑5138)` is above the explicit witness 187205. -/
@[googol_edge]
theorem c187205_lt_lipkaBound : (187205 : ℕ∞) < lipkaBound := by
  change (187205 : ℕ∞) < ((arrow 2 2 (arrow 2 2 5138) : ℕ) : ℕ∞)
  exact Nat.cast_lt.mpr (c187205_lt_arrow_two_two_five.trans_le
    ((binaryArrow_strict 2).monotone five_le_arrow_two_two_5138))

end Googology
