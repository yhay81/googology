import Googology.Notation.ArrowBases
import Googology.Catalog.ArrayBounds
import Googology.Catalog.CubeRamsey
import Googology.Catalog.FriedmanBounds

/-!
# One scale for the numbers written with arrows

Bowers's named arrays, Friedman's lower bounds and the bounds for geometric Ramsey problems use
Knuth's arrows with bases two, three, four, five, seven and ten. A change of base is worth at most
three steps of the right argument (`ArrowBases`), so these numbers fall into one order. The edges
here join neighbours in that order.
-/

namespace Googology

open ArrowBases

/-! ## Two and three arrows -/

/-- Tritri is a tower of 3↑↑3 threes, and the giggolplex is a tower of giggol tens. -/
@[googol_edge] theorem tritri_lt_giggolplex : tritri < giggolplex := by
  apply Nat.cast_lt.mpr
  rw [arrow3_succ_three 2]
  have h : arrow3 2 3 < arrow 10 2 100 :=
    (arrow3_strictMono 1 (by decide : 3 < 100)).trans_le (arrow3_le_arrow_ten 2 100)
  exact (arrow3_strictMono 1 h).trans_le (arrow3_le_arrow_ten 2 _)

/-- A tower of 5138 twos is higher than a giggol by more than the three levels that pay for
base two. -/
@[googol_edge] theorem giggolplex_lt_lipka : giggolplex < lipkaBound := by
  apply Nat.cast_lt.mpr
  change arrow 10 2 (arrow 10 2 100) < arrow 2 2 (arrow 2 2 5138)
  have h : 3 + arrow 2 2 103 ≤ arrow 2 2 (3 + 103) := (binaryArrow_strict 2).add_le_nat 3 103
  have h1 : arrow 10 2 100 < arrow 2 2 103 :=
    arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 0 100
  have h2 : arrow 2 2 (3 + 103) ≤ arrow 2 2 5138 := (binaryArrow_strict 2).monotone (by decide)
  exact (arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 0 _).trans_le
    ((binaryArrow_strict 2).monotone (by omega))

private theorem pentation_two_three : arrow 2 3 3 = arrow 2 2 4 := by
  rw [show arrow 2 3 3 = arrow 2 2 (arrow 2 3 2) from arrow_succ_succ 2 2 2, arrow_two_two]

/-- Both apply n ↦ 2↑↑n three times, to 4 since 2↑↑↑3 = 2↑↑4, and to 9. -/
@[googol_edge] theorem pentation_five_lt_lavrov : binaryPentation 5 < lavrovBound := by
  apply Nat.cast_lt.mpr
  rw [arrow_succ_succ 2 2 4, arrow_succ_succ 2 2 3, pentation_two_three]
  have h := binaryArrow_strict 2
  exact h (h (h (by decide : 4 < 9)))

/-- Since 2↑↑↑3 = 65536 is below 3↑↑↑2 = 3↑↑3, base three stays ahead with one step less. -/
@[googol_edge] theorem pentation_six_lt_pent3_five : binaryPentation 6 < pent3 5 := by
  apply Nat.cast_lt.mpr
  have step {x y : ℕ} (h : arrow 2 3 x < arrow3 3 y) : arrow 2 3 (x + 1) < arrow3 3 (y + 1) := by
    rw [arrow_succ_succ, arrow3_succ_succ]
    exact (arrow_base_mono le_rfl (by decide) 2 _).trans_lt (arrow3_strictMono 1 h)
  have start : arrow 2 3 3 < arrow3 3 2 := by
    rw [pentation_two_three, arrow_succ_succ 2 1 3, arrow_succ_succ 2 1 2, arrow_two_two,
      arrow_one, arrow_one, show arrow3 3 2 = arrow3 2 (arrow3 3 1) from arrow3_succ_succ 2 1,
      arrow3_one_arg, arrow3_two_three]
    decide
  exact step (step (step start))

/-- With the same three arrows and the same argument, ten beats three. -/
@[googol_edge] theorem pent3_lt_gaggol : pent3 100 < gaggol :=
  Nat.cast_lt.mpr (arrow_base_strict (by decide : 2 ≤ 3) (by decide : 3 < 10) 3 99)

/-- The larger base is worth less than one more step of pentation. -/
@[googol_edge] theorem gaggol_lt_pent3 : gaggol < pent3 101 :=
  Nat.cast_lt.mpr (arrow_ten_lt_arrow3_succ 1 100)

/-- The first Graham term is pentation at tritri, and 7625597484987 = 3↑↑3 is below tritri. -/
@[googol_edge] theorem pent3_lt_grahamG_one : pent3 7625597484987 < grahamG 1 := by
  apply Nat.cast_lt.mpr
  rw [grahamSeq_one, arrow3_succ_three 3, ← arrow3_two_three]
  exact arrow3_strictMono 2 (threes_strict (by decide : 2 < 3))

/-! ## Four to a hundred arrows -/

/-- Base three and right argument three against four and four, with four arrows on both sides. -/
@[googol_edge] theorem grahamG_one_lt_tritet : grahamG 1 < tritet := by
  apply Nat.cast_lt.mpr
  rw [grahamSeq_one]
  exact (arrow_base_strict (by decide : 2 ≤ 3) (by decide : 3 < 4) 4 2).trans
    (arrow_strict (by decide) 4 (by decide : 3 < 4))

/-- Four arrows on both sides, and both the base and the right argument of the geegol are larger. -/
@[googol_edge] theorem tritet_lt_geegol : tritet < geegol :=
  Nat.cast_lt.mpr ((arrow_base_strict (by decide : 2 ≤ 4) (by decide : 4 < 10) 4 3).trans
    (arrow_strict (by decide) 4 (by decide : 4 < 100)))

/-- Four arrows on both sides. Eighteen more steps outweigh the smaller base. -/
@[googol_edge] theorem geegol_lt_friedmanBinary : geegol < friedmanBinaryBound :=
  Nat.cast_lt.mpr ((arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 2 100).trans
    (binaryArrow_strict 4 (by decide : 103 < 118)))

/-- The tripent 5↑⁵5 is 5↑⁴ with right argument 5↑⁵4, far above 118. -/
@[googol_edge] theorem friedmanBinary_lt_tripent : friedmanBinaryBound < tripent := by
  apply Nat.cast_lt.mpr
  rw [arrow_succ_succ 5 4 4]
  have h : 118 ≤ arrow 5 5 4 := calc
    118 ≤ 5 ^ 4 := by decide
    _ = arrow 5 1 4 := (arrow_one 5 4).symm
    _ ≤ arrow 5 5 4 := arrow_rank_mono (by decide) (by decide) (by decide : 1 ≤ 5)
  exact (arrow_base_strict le_rfl (by decide : 2 < 5) 4 117).trans_le
    ((arrow_strict (by decide) 4).monotone h)

/-- Five arrows on both sides, and both the base and the right argument of the gigol are larger. -/
@[googol_edge] theorem tripent_lt_gigol : tripent < gigol :=
  Nat.cast_lt.mpr ((arrow_base_strict (by decide : 2 ≤ 5) (by decide : 5 < 10) 5 4).trans
    (arrow_strict (by decide) 5 (by decide : 5 < 100)))

/-- Six arrows on both sides, with right arguments 100 and 184. -/
@[googol_edge] theorem goggol_lt_friedmanAnalytic : goggol < friedmanAnalyticBound :=
  Nat.cast_lt.mpr ((arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 4 100).trans
    (binaryArrow_strict 6 (by decide : 103 < 184)))

/-- The trisept 7↑⁷7 is 7↑⁶ with right argument 7↑⁷6, far above 184. -/
@[googol_edge] theorem friedmanAnalytic_lt_trisept : friedmanAnalyticBound < trisept := by
  apply Nat.cast_lt.mpr
  rw [arrow_succ_succ 7 6 6]
  have h : 184 ≤ arrow 7 7 6 := calc
    184 ≤ 7 ^ 6 := by decide
    _ = arrow 7 1 6 := (arrow_one 7 6).symm
    _ ≤ arrow 7 7 6 := arrow_rank_mono (by decide) (by decide) (by decide : 1 ≤ 7)
  exact (arrow_base_strict le_rfl (by decide : 2 < 7) 6 183).trans_le
    ((arrow_strict (by decide) 6).monotone h)

/-- Seven arrows on both sides, and both the base and the right argument of the gagol are larger. -/
@[googol_edge] theorem trisept_lt_gagol : trisept < gagol :=
  Nat.cast_lt.mpr ((arrow_base_strict (by decide : 2 ≤ 7) (by decide : 7 < 10) 7 6).trans
    (arrow_strict (by decide) 7 (by decide : 7 < 100)))

end Googology
