import Googology.Catalog.ArrayOrder
import Googology.Catalog.Fish
import Googology.Notation.FishArray

/-!
# Fish numbers among Bowers's arrays

An Ackermann diagonal is worth one unit of the fourth entry of an array. Fish's first construction
repeats it a number of times that grows with every outer step, which is the work of a fifth entry
of two.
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

end Googology
