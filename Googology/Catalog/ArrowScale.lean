import Googology.Notation.ArrowIterates
import Googology.Catalog.ArrayBounds
import Googology.Catalog.Conway
import Googology.Catalog.CubeRamsey
import Googology.Catalog.FriedmanBounds
import Googology.Catalog.Goodstein
import Googology.Catalog.Moser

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

/-! ## Between a hundred arrows and the third Graham term -/

/-- A hundred arrows between tens against 7197 arrows after a two. -/
@[googol_edge] theorem boogol_lt_dougherty : boogol < doughertyBound :=
  Nat.cast_lt.mpr ((arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 98 10).trans_le
    ((binaryArrow_rank_mono 13 (by decide : 100 ≤ 7197)).trans
      ((binaryArrow_strict 7197).monotone (by decide : 13 ≤ 158386))))

private theorem dougherty_args : 158386 ≤ threes 7197 := calc
  158386 ≤ 7625597484987 := by decide
  _ = threes 2 := arrow3_two_three.symm
  _ ≤ threes 7197 := threes_strict.monotone (by decide)

private theorem threes_two_le_mega : 7625597484987 ≤ polygon 2 2 := by
  rw [← arrow3_two_three]
  exact (arrow3_mono 2 (by decide : 3 ≤ 258)).trans arrow3_two_le_polygon_two_two

/-- Dougherty's bound is below 3 ↑⁷¹⁹⁸ 3, and the second Graham term has g₁ arrows. -/
@[googol_edge] theorem dougherty_lt_grahamG_two : doughertyBound < grahamG 2 := by
  apply Nat.cast_lt.mpr
  have hg : 7198 < grahamSeq 1 := calc
    7198 < 7625597484987 := by decide
    _ = threes 2 := arrow3_two_three.symm
    _ ≤ threes 4 := threes_strict.monotone (by decide)
    _ = grahamSeq 1 := grahamSeq_one.symm
  exact ((arrow_base_mono le_rfl (by decide) 7197 158386).trans
    (arrow3_le_threes_succ dougherty_args)).trans_lt (threes_strict hg)

/-- Moser's polygon has about a mega sides, and each side is worth an arrow. -/
@[googol_edge] theorem dougherty_lt_moser : doughertyBound < moser := by
  apply Nat.cast_lt.mpr
  have hm := threes_two_le_mega
  generalize polygon 2 2 = m at *
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7202 ≤ m)
  rw [show k + 7202 - 3 = (k + 7198) + 1 by omega, polygon_succ_two]
  have inner : 256 ≤ polygon (k + 7198) 2 := by
    rw [← polygon_one_two]
    exact polygon_level_mono (by omega) (by decide)
  calc arrow 2 7197 158386 ≤ arrow3 7197 158386 := arrow_base_mono le_rfl (by decide) _ _
    _ ≤ arrow3 7198 3 := arrow3_le_threes_succ dougherty_args
    _ < arrow3 7198 256 := arrow3_strictMono 7197 (by decide)
    _ ≤ arrow3 (k + 7198 + 1) 256 := arrow3_level_mono (by omega) (by decide)
    _ ≤ polygon (k + 7198) 256 := arrow3_le_polygon _ (by decide)
    _ ≤ polygon (k + 7198) (polygon (k + 7198) 2) := polygon_mono _ inner

/-- The arrow count g₁ of the second Graham term is smaller than the arrow count boogol. -/
@[googol_edge] theorem grahamG_two_lt_boogolplex : grahamG 2 < boogolplex := by
  apply Nat.cast_lt.mpr
  have hg : grahamSeq 1 < arrow 10 100 10 :=
    Nat.cast_lt.mp (grahamG_one_lt_tridecal.trans tridecal_lt_boogol)
  exact (threes_strict hg).trans_le ((arrow3_le_arrow_ten _ 3).trans
    ((arrow_strict (by decide) _).monotone (by decide : 3 ≤ 10)))

/-- Level ω at n is at least 2 ↑ⁿ⁻¹ n. The first of its three steps from 3 passes 100, the second
the boogol, and the third the boogolplex. -/
@[googol_edge] theorem boogolplex_lt_wainerOmegaSucc : boogolplex < wainerOmegaSucc 3 := by
  apply Nat.cast_lt.mpr
  change arrow 10 (arrow 10 100 10) 10 < _
  rw [rise_one_three]
  have step {n x : ℕ} (h : n < x) (hx : 13 ≤ x) : arrow 10 n 10 < Wainer.block 1 x :=
    (arrow_ten_ten_lt_friedmanDiagonal h hx).trans_le (friedmanDiagonal_le_block (by omega))
  have start : 100 < Wainer.block 1 3 := by
    have h (e : ℕ) : 100 < 2 ^ e * 402653184 :=
      (by decide : 100 < 402653184).trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e))
    rw [block_three]
    exact h _
  have start' : 13 ≤ Wainer.block 1 3 := (by decide : 13 ≤ 100).trans start.le
  exact step (step start start') (start'.trans (Wainer.le_block 1 _))

/-- Level ω at n is at most 3 ↑²ⁿ 3, so three such steps from 3 stay below three steps of
n ↦ 2 ↑ⁿ 3 from 12. The Graham–Rothschild bound makes seven. -/
@[googol_edge] theorem wainerOmegaSucc_lt_grahamRothschild :
    wainerOmegaSucc 3 < grahamRothschild := by
  apply Nat.cast_lt.mpr
  rw [rise_one_three]
  let F := fun m => arrow 2 m 3
  change _ < F^[7] 12
  -- One level-ω step fits inside one step of `F`, with room to double the value.
  have step {n x : ℕ} (hn : 1 ≤ n) (h : 2 * n + 3 ≤ x) : 2 * Wainer.block 1 n + 3 ≤ F x := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ 2 * n)
    have h1 := block_le_threes hn
    have h2 := two_mul_threes_le (2 * n)
    have h3 : threes (2 * n + 1) < arrow 2 (2 * n + 3) 3 := by
      rw [hk]
      exact threes_lt_arrow_two_three k
    have h4 : arrow 2 (2 * n + 3) 3 ≤ F x := binaryArrow_rank_mono 3 h
    omega
  have grow (n : ℕ) := Wainer.le_block 1 n
  have pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Wainer.block 1 n := hn.trans (grow n)
  have idle {n x : ℕ} (hn : 1 ≤ n) (h : 2 * n + 3 ≤ x) : 2 * n + 3 ≤ F x := by
    have := step hn h
    have := grow n
    omega
  have p1 := pos (by decide : 1 ≤ 3)
  have p3 := pos (pos p1)
  have h := idle p3 (idle p3 (idle p3 (idle p3 (step (pos p1) (step p1 (step (x := 12)
    (by decide : 1 ≤ 3) (by decide)))))))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

/-- Each step n ↦ 2 ↑ⁿ 3 is at most the step n ↦ 3 ↑ⁿ 3 of the chain, which makes 63 of them
from 27, against seven from 12. -/
@[googol_edge] theorem grahamRothschild_lt_chainLower : grahamRothschild < chainLower := by
  apply Nat.cast_lt.mpr
  change (fun m => arrow 2 m 3)^[7] 12 < threes^[63] 27
  calc (fun m => arrow 2 m 3)^[7] 12 ≤ threes^[7] 12 :=
        (threes_strict.monotone.le_iterate_of_le arrow_two_three_le_threes 7 12)
    _ < threes^[7] 27 := threes_strict.iterate 7 (by decide)
    _ ≤ threes^[63] 27 := Function.monotone_iterate_of_id_le
        (fun n => (Nat.le_add_right n 9).trans (add_nine_le_threes n)) (by decide : 7 ≤ 63) 27

/-! ## Above Graham's number -/

/-- The corporol iterates n ↦ 10 ↑ⁿ 10, and one step from 10 already passes the 27 where the chain
starts. After it 98 steps are left against the chain's 64. -/
@[googol_edge] theorem chainUpper_lt_corporol : chainUpper < corporol := by
  apply Nat.cast_lt.mpr
  rw [LinearArray.one_two 10 100 (by decide)]
  change threes^[64] 27 < (fun n => arrow 10 n 10)^[99] 10
  have big (n : ℕ) : threes n ≤ arrow 10 n 10 :=
    (arrow3_mono n (by decide : 3 ≤ 10)).trans (arrow3_le_arrow_ten n 10)
  have start : 27 < threes 10 := calc
    27 < 7625597484987 := by decide
    _ = threes 2 := arrow3_two_three.symm
    _ ≤ threes 10 := threes_strict.monotone (by decide)
  calc threes^[64] 27 < threes^[64] (threes 10) := threes_strict.iterate 64 start
    _ = threes^[65] 10 := (Function.iterate_succ_apply threes 64 10).symm
    _ ≤ threes^[99] 10 := Function.monotone_iterate_of_id_le
        (fun n => (Nat.le_add_right n 9).trans (add_nine_le_threes n)) (by decide : 65 ≤ 99) 10
    _ ≤ (fun n => arrow 10 n 10)^[99] 10 := threes_strict.monotone.iterate_le_of_le big 99 10

/-- Friedman's bound iterates his diagonal A(187196) times. Twelve steps climb from 1 to at
least 13, and each later step passes one step n ↦ 10 ↑ⁿ 10 of the corporol, which makes 99. -/
@[googol_edge] theorem corporol_lt_friedmanFour : corporol < friedmanFourBound := by
  apply Nat.cast_lt.mpr
  rw [LinearArray.one_two 10 100 (by decide)]
  let A := fun n => arrow 2 (n - 1) n
  change (fun n => arrow 10 n 10)^[99] 10 < A^[A 187196] 1
  have grow {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ A n := succ_le_friedmanDiagonal hn
  have warm (m : ℕ) : m + 1 ≤ A^[m] 1 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have := grow ((Nat.le_add_left 1 m).trans ih)
      omega
  have climb (m : ℕ) : (fun n => arrow 10 n 10)^[m] 10 < A^[m + 12] 1 := by
    induction m with
    | zero => exact (by decide : 10 < 0 + 12 + 1).trans_le (warm (0 + 12))
    | succ m ih =>
      rw [show m + 1 + 12 = (m + 12) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply' A]
      have := warm (m + 12)
      exact arrow_ten_ten_lt_friedmanDiagonal ih (by omega)
  have count : 99 + 12 ≤ A 187196 :=
    (by decide : 99 + 12 ≤ 187196 + 1).trans (grow (by decide))
  have nonneg (n : ℕ) : n ≤ A n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · exact (Nat.le_succ n).trans (grow hn)
  exact (climb 99).trans_le (Function.monotone_iterate_of_id_le nonneg count 1)

/-- One step of Friedman's diagonal is at most one step n ↦ 3 ↑ⁿ 3. The chain of four threes makes
3→3→27→2 − 1 such steps, more than A(187196). -/
@[googol_edge] theorem friedmanFour_lt_four_threes : friedmanFourBound < chain3333 := by
  apply Nat.cast_lt.mpr
  let A := fun n => arrow 2 (n - 1) n
  change A^[A 187196] 1 < threes^[threes^[26] 27 - 1] 27
  have nonneg (n : ℕ) : n ≤ threes n := (Nat.le_add_right n 9).trans (add_nine_le_threes n)
  have count : A 187196 ≤ threes^[26] 27 - 1 := by
    have h1 : A 187196 ≤ threes 187196 := friedmanDiagonal_le_threes _
    have h2 : 187196 ≤ threes 27 := calc
      187196 ≤ 7625597484987 := by decide
      _ = threes 2 := arrow3_two_three.symm
      _ ≤ threes 27 := threes_strict.monotone (by decide)
    have h3 : threes 187196 ≤ threes (threes 27) := threes_strict.monotone h2
    have h4 := add_nine_le_threes (threes (threes 27))
    have h5 : threes (threes (threes 27)) ≤ threes^[26] 27 :=
      Function.monotone_iterate_of_id_le nonneg (by decide : 3 ≤ 26) 27
    omega
  calc A^[A 187196] 1 ≤ threes^[A 187196] 1 :=
        threes_strict.monotone.le_iterate_of_le friedmanDiagonal_le_threes _ 1
    _ < threes^[A 187196] 27 := threes_strict.iterate _ (by decide)
    _ ≤ threes^[threes^[26] 27 - 1] 27 := Function.monotone_iterate_of_id_le nonneg count 27

end Googology
