import Googology.Catalog.ArrayBounds
import Googology.Notation.LinearArrayOrder

/-!
# The named arrays in order

From the biggol to the goobolplex the names alternate between rows of tens and hundreds and rows
that repeat a small number such as three. Two rows with base ten are decided by the last entry that
differs. This stays true when the larger row has base three, because base ten is worth no more than
a fourfold prime there. In the other direction a row of threes is below a row of tens and hundreds
that is larger in every entry.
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

/-! ## A larger last entry at a smaller base -/

/-- Base ten and a third entry of one hundred do not make up for a fourth entry of two
against three. -/
@[googol_edge] theorem biggol_lt_tetratri : biggol < tetratri :=
  value_lt (run_ten_lt (low := [99]) (up := [2]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 1 < 2) .nil)

/-- The fourth entries are three and four, which decides against base ten. -/
@[googol_edge] theorem baggol_lt_supertet : baggol < supertet :=
  value_lt (run_ten_lt (low := [99]) (up := [3]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 2 < 3) .nil)

/-- The fifth entries are two and three, which outweighs a fourth entry of one hundred. -/
@[googol_edge] theorem triggol_lt_pentatri : triggol < pentatri :=
  value_lt (run_ten_lt (low := [9, 99]) (up := [2, 2]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 1 < 2) .nil)

/-- The fifth entries are four and five, which outweighs a fourth entry of one hundred. -/
@[googol_edge] theorem treegol_lt_superpent : treegol < superpent :=
  value_lt (run_ten_lt (low := [9, 99]) (up := [4, 4]) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : 3 < 4) .nil)

/-- Six threes outweigh five entries, although the fifth entry of the quadroogol is one hundred. -/
@[googol_edge] theorem quadroogol_lt_hexatri : quadroogol < hexatri :=
  value_lt (run_ten_lt_replicate (low := [9, 9, 99]) (l := 4) (c := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

/-! ## Rows that are larger in every entry -/

/-- Each entry of the baggol is at least three. -/
@[googol_edge] theorem tetratri_lt_baggol : tetratri < baggol :=
  value_lt (run_lt_run le_rfl (by decide) (by decide) (by decide) (by simp))

/-- Each entry of the beegol is at least four. -/
@[googol_edge] theorem supertet_lt_beegol : supertet < beegol :=
  value_lt (run_lt_run (by decide) (by decide) (by decide) (by decide) (by simp))

/-- Each entry of the traggol is at least three. -/
@[googol_edge] theorem pentatri_lt_traggol : pentatri < traggol :=
  value_lt (run_lt_run le_rfl (by decide) (by decide) (by decide) (by simp))

/-- Five fives against five tens. -/
@[googol_edge] theorem superpent_lt_pentadecal : superpent < pentadecal :=
  value_lt (run_lt_run (by decide) (by decide) (by decide) (by decide) (by simp))

/-- Six threes against six tens. -/
@[googol_edge] theorem hexatri_lt_hexadecal : hexatri < hexadecal :=
  value_lt (run_lt_run le_rfl (by decide) (by decide) (by decide) (by simp))

/-! ## Rows whose length is itself a large number -/

/-- The dupertri has tritri entries, far more than the one hundred of the goobol. -/
@[googol_edge] theorem goobol_lt_dupertri : goobol < dupertri := by
  have long : 100 < tritri.toNat := by
    change 100 < arrow3 3 3
    have := arrow3_level_mono (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)
    rw [arrow3_two_three] at this
    omega
  apply value_lt
  rw [List.map_replicate, List.map_replicate]
  exact run_ten_lt_replicate (by decide) (by decide) (by decide) (by simp) (by simp)
    (by simp; omega)

/-- The goobolplex has goobol entries, more than the tritri entries of the dupertri, and
each of them is larger. -/
@[googol_edge] theorem dupertri_lt_goobolplex : dupertri < goobolplex := by
  have long : tritri.toNat ≤ goobol.toNat := by
    change arrow 3 (2 + 1) 3 ≤ value 10 10 (List.replicate 98 10)
    rw [← three_entries, value_eq_run, value_eq_run, List.map_replicate]
    exact run_replicate_le (k := 1) (c := 2) le_rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
  apply value_lt
  rw [List.map_replicate, List.map_replicate]
  exact (run_replicate_le le_rfl (by decide : 3 ≤ 10) (by decide) le_rfl (by decide)
    (Nat.sub_le_sub_right long 2)).trans_lt (run_strict (by decide) (by decide) (by decide) _)

end Googology
