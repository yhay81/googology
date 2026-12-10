import Googology.Catalog.Arrow
import Googology.Catalog.CubeRamsey

/-!
# Binary pentation below pentation of three

`2↑↑↑5 < 3↑↑↑5`. A tower of twos never exceeds a tower of threes of the same height,
and `2↑↑↑4 = 2↑↑65536` is already below `3↑↑↑4 = 3↑↑(3↑↑↑3)`, so one more level of
pentation keeps the order.
-/

namespace Googology

private theorem tet2_succ' (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by
  rw [arrow, arrow_one]

private theorem pent2_succ' (n : ℕ) : arrow 2 3 (n + 1) = arrow 2 2 (arrow 2 3 n) := by
  rw [arrow]

/-- A tower of twos is at most the tower of threes of the same height: `2↑↑m ≤ 3↑↑m`. -/
theorem tet2_le_tet3 : ∀ m : ℕ, arrow 2 2 m ≤ arrow3 2 m
  | 0 => by
    rw [show arrow 2 2 0 = 1 by rw [arrow], arrow3_succ_zero]
  | m + 1 => by
    rw [tet2_succ', arrow3_two_succ]
    calc 2 ^ arrow 2 2 m ≤ 3 ^ arrow 2 2 m := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ arrow3 2 m := Nat.pow_le_pow_right (by norm_num) (tet2_le_tet3 m)

/-- `2↑↑↑5 < 3↑↑↑5`. -/
@[googol_edge]
theorem binaryPentation_5_lt_pent3_5 : binaryPentation 5 < pent3 5 := by
  apply Nat.cast_lt.mpr
  show arrow 2 3 5 < arrow3 3 5
  -- `2↑↑↑4 = 2↑↑65536`.
  have h4 : arrow 2 3 4 = arrow 2 2 65536 := by
    have h0 : arrow 2 3 0 = 1 := by rw [arrow]
    have t0 : arrow 2 2 0 = 1 := by rw [arrow]
    have t1 : arrow 2 2 1 = 2 := by rw [tet2_succ', t0]; norm_num
    have t2 : arrow 2 2 2 = 4 := by rw [tet2_succ', t1]; norm_num
    have t4 : arrow 2 2 4 = 65536 := by rw [tet2_succ', tet2_succ', t2]; norm_num
    rw [pent2_succ' 3, pent2_succ' 2, pent2_succ' 1, pent2_succ' 0, h0, t1, t2, t4]
  -- `3↑↑↑3 = 3↑↑7625597484987 > 65536`.
  have htri : 65536 < arrow3 3 3 := by
    rw [arrow3_succ_three, arrow3_two_three]
    calc 65536 < 7625597484987 + 1 := by norm_num
      _ ≤ arrow3 2 7625597484987 := succ_le_arrow3_succ 1 7625597484987
  -- `2↑↑↑4 < 3↑↑↑4`.
  have hlow : arrow 2 3 4 < arrow3 3 4 := by
    rw [h4, arrow3_succ_succ 2 3]
    calc arrow 2 2 65536 ≤ arrow3 2 65536 := tet2_le_tet3 65536
      _ < arrow3 2 (arrow3 3 3) := arrow3_strictMono 1 htri
  rw [pent2_succ' 4, arrow3_succ_succ 2 4]
  calc arrow 2 2 (arrow 2 3 4) < arrow 2 2 (arrow3 3 4) := binaryArrow_strict 2 hlow
    _ ≤ arrow3 2 (arrow3 3 4) := tet2_le_tet3 _

end Googology
