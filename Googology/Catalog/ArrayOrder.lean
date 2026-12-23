import Googology.Catalog.ArrayBounds
import Googology.Catalog.Conway
import Googology.Notation.LinearArrayOrder

/-!
# The named arrays in order

From the biggol to the goobolplex the names alternate between rows of tens and hundreds and rows
that repeat a small number such as three. Two rows with base ten are decided by the last entry that
differs. This stays true when the larger row has base three, because base ten is worth no more than
a fourfold prime there. In the other direction a row of threes is below a row of tens and hundreds
that is larger in every entry. Conway's chain of four threes falls between the corporol and
the biggol.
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

/-! ## Conway's chain of four threes

Conway's row iterates `n ↦ 3 ↑ⁿ 3` from 27 and the row of the corporol iterates `n ↦ 10 ↑ⁿ 10`
from ten. After the same number of steps the corporol's row is behind, and one step later it
is ahead.
-/

private theorem tens_lt_threes (n : ℕ) :
    2 ≤ (fun x => arrow 10 x 10)^[n] 10 ∧
      (fun x => arrow 10 x 10)^[n] 10 < (fun x => arrow3 x 3)^[n] 27 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize (fun x => arrow 10 x 10)^[n] 10 = x at ih ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ih.1
    constructor
    · have := (three_mul_le_arrow3 (k + 2) 10).trans (arrow3_le_arrow_ten (k + 2) 10)
      omega
    · calc arrow 10 (k + 2) 10 < arrow3 (k + 2) 11 := arrow_ten_lt_arrow3_succ k 10
        _ ≤ arrow3 (k + 2) (arrow3 (k + 2) 3) :=
          arrow3_mono _ (by have := add_nine_le_arrow3_three (k + 2); omega)
        _ = arrow3 (k + 3) 3 := (arrow3_succ_three (k + 2)).symm
        _ ≤ _ := arrow3_level_mono ih.2 (by decide)

private theorem threes_lt_tens (n : ℕ) :
    (fun x => arrow3 x 3)^[n] 27 < (fun x => arrow 10 x 10)^[n + 1] 10 := by
  have ahead {x y : ℕ} (h : x < y) : arrow3 x 3 < arrow 10 y 10 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    calc arrow3 x 3 ≤ arrow3 (x + k + 1) 3 := arrow3_level_mono h.le (by decide)
      _ < arrow3 (x + k + 1) 10 := arrow3_strictMono _ (by decide)
      _ ≤ _ := arrow3_le_arrow_ten _ _
  induction n with
  | zero =>
    have h := ahead (by decide : 1 < 10)
    rwa [arrow3_one] at h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ahead ih

/-- The chain iterates more than 99 times, starting above the ten of the corporol. -/
@[googol_edge] theorem corporol_lt_chain3333 : corporol < chain3333 := by
  apply Nat.cast_lt.mpr
  rw [one_two 10 100 (by decide)]
  have expand (x : ℕ) : x ≤ arrow3 x 3 := by have := add_nine_le_arrow3_three x; omega
  have grow {m n : ℕ} (h : m ≤ n) :
      (fun x => arrow3 x 3)^[m] 27 ≤ (fun x => arrow3 x 3)^[n] 27 :=
    Function.monotone_iterate_of_id_le expand h 27
  change _ < (fun x => arrow3 x 3)^[(fun x => arrow3 x 3)^[26] 27 - 1] 27
  refine (tens_lt_threes 99).2.trans_le (grow ?_)
  have first : arrow3 2 3 ≤ (fun x => arrow3 x 3)^[1] 27 :=
    arrow3_level_mono (by decide : 2 ≤ 27) (by decide)
  have := first.trans (grow (by decide : 1 ≤ 26))
  rw [arrow3_two_three] at this
  omega

/-- The chain applies its first row twice to 27. The biggol applies the row of the corporol,
which is ahead after one more step, far more often. -/
@[googol_edge] theorem chain3333_lt_biggol : chain3333 < biggol := by
  let row := run 10 [0, 1]
  have ahead (n : ℕ) (hn : 0 < n) : (fun x => arrow3 x 3)^[n - 1] 27 < row (n + 1) := by
    have h := threes_lt_tens (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    exact h.trans_eq (one_two 10 (n + 1) (by decide)).symm
  have mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : row m ≤ row n :=
    run_controls_le (by decide) hm h (controls_le_refl _)
  have next (b : ℕ) (hb : 1 ≤ b) : run 10 [1, 1] (b + 1) = row (run 10 [1, 1] b) :=
    run_pivot_succ 10 0 0 [1] hb
  have start : 28 ≤ run 10 [1, 1] 8 := calc
    28 ≤ 10 ^ 8 := by decide
    _ = run 10 [0, 0] 8 := (run_zeros 10 2 8).symm
    _ ≤ _ := run_controls_le (by decide) (by decide) le_rfl (by simp)
  apply Nat.cast_lt.mpr
  change (fun x => arrow3 x 3)^[(fun x => arrow3 x 3)^[26] 27 - 1] 27 < _
  have pos := Nat.zero_lt_of_lt (tens_lt_threes 26).2
  have inner := ahead 27 (by decide)
  change (fun x => arrow3 x 3)^[26] 27 < row 28 at inner
  generalize (fun x => arrow3 x 3)^[26] 27 = c at pos inner ⊢
  calc (fun x => arrow3 x 3)^[c - 1] 27 < row (c + 1) := ahead c pos
    _ ≤ row (row (run 10 [1, 1] 8)) :=
      mono (Nat.succ_pos c) (inner.trans_le (mono (by decide) start))
    _ = run 10 [1, 1] 10 := by rw [next 9 (by decide), next 8 (by decide)]
    _ ≤ value 10 10 [100, 2] := by
      rw [value_eq_run]
      exact run_controls_le (by decide) (by decide) le_rfl (by simp)

end Googology
