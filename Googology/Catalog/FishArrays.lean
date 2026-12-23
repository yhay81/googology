import Googology.Catalog.ArrayOrder
import Googology.Catalog.Fish
import Googology.Notation.FishArray

/-!
# Fish numbers among Bowers's arrays

An Ackermann diagonal is worth one unit of the fourth entry of an array. Fish's first construction
repeats it a number of times that grows with every outer step, which is the work of a fifth entry
of two. Each outer step of the second construction is worth one unit of the fifth entry, so its
63 steps fall between fifth entries of ten and one hundred. The third construction lets the
number itself decide the length of the array.
-/

namespace Googology

open LinearArray LinearArray.Order FishArray

/-- Fish's first construction makes far more than one hundred diagonals, and each of them raises the
fourth entry by one. -/
@[googol_edge] theorem troogol_lt_fishOne : troogol < fishOne := by
  apply Nat.cast_lt.mpr
  rw [value_eq_run]
  exact (run_ten_lt (low := [9]) (up := [0]) (rest := []) (rest' := []) le_rfl le_rfl rfl
    (by decide) (by decide) (by decide : 99 < 100) .nil).trans
      (lt_iterate_next₁ (k := 62) (by decide))

/-- One outer step of the first construction is worth at most one unit of the prime in the array
`{3, b, 1, 1, 2}`, and a third entry of two already provides more than 63 of them. -/
@[googol_edge] theorem fishOne_lt_triggol : fishOne < triggol := by
  apply Nat.cast_lt.mpr
  have more := three_pow_le_run [1, 0, 1] (show 1 ≤ 4 by decide)
  rw [value_eq_run]
  calc _ ≤ run 3 [0, 0, 1] (62 + 4) := iterate_next₁_le 62
    _ < run 3 [0, 0, 1] (run 3 [1, 0, 1] 4) := run_strict le_rfl (by decide) (by omega) _
    _ = run 3 [1, 0, 1] 5 := (run_first_succ 0 [0, 1] (by decide)).symm
    _ ≤ run 10 [9, 99, 1] 10 :=
      run_le_run le_rfl (by decide) (by decide) (by decide) (by simp)

/-- After 62 outer steps of the second construction the function already matches a fifth entry of
63, well above ten. -/
@[googol_edge] theorem pentadecal_lt_fishTwo : pentadecal < fishTwo := by
  apply Nat.cast_lt.mpr
  rw [value_eq_run]
  exact (run_ten_lt (low := [9, 9]) (up := [0, 0]) (rest := []) (rest' := []) le_rfl le_rfl rfl
    (by decide) (by decide) (by decide : 9 < 62) .nil).trans (lt_iterate_next₂ (by decide))

/-- Each outer step of the second construction raises the fifth entry by only one, so 63 steps
stay below one hundred. -/
@[googol_edge] theorem fishTwo_lt_quadroogol : fishTwo < quadroogol := by
  apply Nat.cast_lt.mpr
  have more := three_pow_le_run [2, 0, 63] (show 1 ≤ 6 by decide)
  rw [value_eq_run]
  calc _ ≤ run 3 [1, 0, 63] (4 * 63 + 1) := iterate_next₂_le 63
    _ < run 3 [1, 0, 63] (run 3 [2, 0, 63] 6) := run_strict le_rfl (by decide) (by omega) _
    _ = run 3 [2, 0, 63] 7 := (run_first_succ 1 [0, 63] (by decide)).symm
    _ ≤ run 10 [9, 9, 99] 10 :=
      run_le_run le_rfl (by decide) (by decide) (by decide) (by simp)

/-- A row of tens is below the array `{3, 3, 1, …, 1, 2}` with one entry more. -/
private theorem tens_lt {L : ℕ} (hL : 0 < L) :
    value 10 10 (List.replicate L 10) < run 3 (List.replicate L 0 ++ [1]) 3 := by
  rw [value_eq_run, List.map_replicate, ← run_append_zeros 10 1]
  exact run_ten_lt (rest := []) (rest' := []) le_rfl le_rfl (by simp) (by simpa using hL) (by simp)
    (by decide : 0 < 1) .nil

/-- One application of the function in the third construction takes the length of an array from
its argument, so one passes the goobol with its hundred entries and the next passes the goobolplex
with its goobol entries. -/
@[googol_edge] theorem goobolplex_lt_fishThree : goobolplex < fishThree := by
  have small : 10 ≤ goobol.toNat := by
    change 10 ≤ value 10 10 (List.replicate 98 10)
    rw [value_eq_run]
    exact (run_one 10 _).symm.trans_le
      (run_controls_le (by decide) le_rfl (by decide) (controls_le_refl _))
  have large : goobol.toNat < run 3 (List.replicate 98 0 ++ [1]) 3 := tens_lt (by decide)
  apply Nat.cast_lt.mpr
  exact (tens_lt (by omega)).trans (run_long_long_lt 62 56 (by omega))

end Googology
