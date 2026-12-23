import Googology.Catalog.ArrayBounds
import Googology.Notation.LinearArrayOrder

/-!
# The named arrays in order

Two rows of tens and hundreds are decided by the last entry that differs.
-/

namespace Googology

open LinearArray LinearArray.Order

private theorem value_lt {a b c d : ℕ} {cs ds : List ℕ}
    (h : run a (cs.map (· - 1)) b < run c (ds.map (· - 1)) d) :
    ((value a b cs : ℕ) : Num) < (value c d ds : ℕ) := by
  rw [← value_eq_run, ← value_eq_run] at h
  exact Nat.cast_lt.mpr h

/-! ## Rows of tens and hundreds -/

/-- The fourth entry grows from four to ten, which outweighs a third entry of one hundred. -/
@[googol_edge] theorem beegol_lt_tetradecal : beegol < tetradecal :=
  value_lt (run_ten_lt (low := [99]) (up := [9]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 3 < 9) .nil)

/-- Only the fourth entry differs, ten against one hundred. -/
@[googol_edge] theorem tetradecal_lt_troogol : tetradecal < troogol :=
  value_lt (run_ten_lt (low := [9]) (up := [9]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 9 < 99) .nil)

/-- The troogol has an invisible fifth entry of one, and the triggol raises it to two. -/
@[googol_edge] theorem troogol_lt_triggol : troogol < triggol := by
  apply value_lt
  rw [← run_append_zeros 10 1]
  exact run_ten_lt (low := [9, 99]) (up := [9, 99]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 0 < 1) .nil

/-- Only the fifth entry differs, three against four. -/
@[googol_edge] theorem traggol_lt_treegol : traggol < treegol :=
  value_lt (run_ten_lt (low := [9, 99]) (up := [9, 99]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 2 < 3) .nil)

/-- Only the fifth entry differs, ten against one hundred. -/
@[googol_edge] theorem pentadecal_lt_quadroogol : pentadecal < quadroogol :=
  value_lt (run_ten_lt (low := [9, 9]) (up := [9, 9]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 9 < 99) .nil)

/-- Only the sixth entry differs, ten against one hundred. -/
@[googol_edge] theorem hexadecal_lt_quintoogol : hexadecal < quintoogol :=
  value_lt (run_ten_lt (low := [9, 9, 9]) (up := [9, 9, 9]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 9 < 99) .nil)

/-- Ten entries outweigh six, although the sixth entry of the quintoogol is one hundred. -/
@[googol_edge] theorem quintoogol_lt_iteral : quintoogol < iteral :=
  value_lt (run_ten_lt_replicate (low := [9, 9, 9, 99]) (l := 8) (c := 9) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

/-- The iteral is a row of ten tens and the goobol a row of one hundred. -/
@[googol_edge] theorem iteral_lt_goobol : iteral < goobol :=
  value_lt (run_ten_lt_replicate (low := List.replicate 8 9) (l := 98) (c := 9) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide))

end Googology
