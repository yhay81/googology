import Googology.Notation.ArrowBases
import Googology.Notation.Goodstein
import Googology.Notation.PolygonBounds

/-!
# Iterated recursions on the arrow scale

The finite levels of the Löb–Wainer hierarchy, polygons, and the maps `n ↦ 2 ↑ⁿ 3` and
`n ↦ 2 ↑ⁿ⁻¹ n` all add one arrow for each step of their own recursion. This file places each of
them against values of `2 ↑ᵏ` or `3 ↑ᵏ`. An iteration of level ω, or of one of the two maps, can
then be compared step by step with an iteration of `threes`, that is of `n ↦ 3 ↑ⁿ 3`.
-/

namespace Googology.ArrowBases

/-! ## The Löb–Wainer hierarchy -/

theorem rise_one (n : ℕ) : Wainer.rise Nat.succ (0 + 1) n = n + n := by
  have iter (m : ℕ) : Nat.succ^[m] n = n + m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact iter n

/-- Level two of the hierarchy is `2ⁿ n`. -/
theorem rise_two (n : ℕ) : Wainer.rise Nat.succ 2 n = 2 ^ n * n := by
  have iter (m : ℕ) : (Wainer.rise Nat.succ (0 + 1))^[m] n = 2 ^ m * n := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, rise_one]; ring
  exact iter n

theorem rise_three (f : ℕ → ℕ) (r : ℕ) :
    Wainer.rise f (r + 1) 3 = Wainer.rise f r (Wainer.rise f r (Wainer.rise f r 3)) := rfl

theorem rise_one_three (f : ℕ → ℕ) : Wainer.rise f 1 3 = f (f (f 3)) := rfl

/-- Level ω at three is `2ᵐ m` for `m = 402653184`. -/
theorem block_three : Wainer.block 1 3 = 2 ^ 402653184 * 402653184 := by
  rw [show Wainer.block 1 3 = Wainer.rise Nat.succ (2 + 1) 3 from rfl, rise_three,
    show Wainer.rise Nat.succ 2 3 = 24 from rise_two 3,
    show Wainer.rise Nat.succ 2 24 = 402653184 from rise_two 24, rise_two]

/-- Finite level `r + 1` at `n` is at least `2 ↑ʳ n`: it iterates the previous level from `n`,
where the arrows iterate theirs from one. -/
theorem arrow_two_le_rise : ∀ r {n}, 1 ≤ n → arrow 2 r n ≤ Wainer.rise Nat.succ (r + 1) n
  | 0, n, _ => by
    rw [rise_one, arrow]
    omega
  | r + 1, n, hn => by
    have iter (m : ℕ) : arrow 2 (r + 1) m ≤ (Wainer.rise Nat.succ (r + 1))^[m] n := by
      induction m with
      | zero => rw [arrow_succ_zero]; exact hn
      | succ m ih =>
        rw [arrow_succ_succ, Function.iterate_succ_apply']
        have pos := (Nat.le_add_left 1 m).trans (succ_le_arrow le_rfl r m)
        exact ((binaryArrow_strict r).monotone ih).trans (arrow_two_le_rise r (pos.trans ih))
    exact iter n

/-- Twice level `r + 1` at `n` is at most `3 ↑ʳ 2n`. The factor two absorbs the starting value. -/
theorem two_mul_rise_le : ∀ r n, 2 * Wainer.rise Nat.succ (r + 1) n ≤ arrow3 r (n + n)
  | 0, n => by
    rw [rise_one, arrow3_zero]
    omega
  | r + 1, n => by
    have iter (m : ℕ) :
        2 * (Wainer.rise Nat.succ (r + 1))^[m] n ≤ arrow3 (r + 1) (n + m) := by
      induction m with
      | zero =>
        have := three_mul_le_arrow3 (r + 1) n
        rw [Function.iterate_zero_apply]
        change 2 * n ≤ arrow3 (r + 1) n
        omega
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← Nat.add_assoc, arrow3_succ_succ]
        exact (two_mul_rise_le r _).trans (arrow3_mono r (by omega))
    exact iter n

/-- Level ω at `n` is at least `2 ↑ⁿ⁻¹ n`. -/
theorem friedmanDiagonal_le_block {n : ℕ} (hn : 1 ≤ n) :
    arrow 2 (n - 1) n ≤ Wainer.block 1 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact arrow_two_le_rise m hn

/-- Level ω at `n` is at most `threes (2n)`. -/
theorem block_le_threes {n : ℕ} (hn : 1 ≤ n) : Wainer.block 1 n ≤ threes (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : 2 * Wainer.block 1 (m + 1) ≤ arrow3 m (m + 1 + (m + 1)) := two_mul_rise_le m (m + 1)
  have h2 : arrow3 m (m + 1 + (m + 1)) ≤ arrow3 (2 * m + 1) (m + 1 + (m + 1)) :=
    arrow3_level_mono (by omega) (by omega)
  have h3 := arrow3_le_threes_succ (k := 2 * m + 1) (w := m + 1 + (m + 1))
    (by have := add_nine_le_threes (2 * m + 1); omega)
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
  omega

/-! ## The Graham–Rothschild and Friedman steps -/

/-- `2 ↑ⁿ 3` with two more arrows passes `3 ↑ⁿ 3`. -/
theorem threes_lt_arrow_two_three (k : ℕ) : threes (k + 2) < arrow 2 (k + 4) 3 := by
  have h3 (j : ℕ) : arrow 2 (j + 1) 3 = arrow 2 j 4 := by
    rw [show arrow 2 (j + 1) 3 = arrow 2 j (arrow 2 (j + 1) 2) from arrow_succ_succ 2 j 2,
      arrow_two_two]
  have h4 : arrow 2 (k + 3) 4 = arrow 2 (k + 2) (arrow 2 (k + 2) 4) := by
    rw [← h3 (k + 2)]
    exact arrow_succ_succ 2 (k + 2) 3
  have h := two_mul_arrow3_succ_le k 3
  rw [h3, h4]
  change arrow3 (k + 2) 3 < _
  exact (by omega : arrow3 (k + 2) 3 < arrow 2 (k + 2) (3 + 2)).trans_le
    ((binaryArrow_strict (k + 2)).monotone (succ_le_arrow le_rfl (k + 1) 4))

theorem arrow_two_three_le_threes (n : ℕ) : arrow 2 n 3 ≤ threes n :=
  arrow_base_mono le_rfl (by decide) n 3

/-- Friedman's diagonal `2 ↑ⁿ⁻¹ n` is at most `threes n`. -/
theorem friedmanDiagonal_le_threes : ∀ n, arrow 2 (n - 1) n ≤ threes n
  | 0 => by simp [arrow]
  | n + 1 => (arrow_base_mono le_rfl (by decide) n (n + 1)).trans
    (arrow3_le_threes_succ (by have := add_nine_le_threes n; omega))

theorem succ_le_friedmanDiagonal : ∀ {n}, 1 ≤ n → n + 1 ≤ arrow 2 (n - 1) n
  | 1, _ => by rw [arrow_one_arg]
  | n + 2, _ => succ_le_arrow le_rfl n (n + 2)

/-- Once the value is at least thirteen, Friedman's diagonal passes `m ↦ 10 ↑ᵐ 10` at every
smaller `m`. -/
theorem arrow_ten_ten_lt_friedmanDiagonal {m n : ℕ} (h : m < n) (hn : 13 ≤ n) :
    arrow 10 m 10 < arrow 2 (n - 1) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
  exact ((arrow_rank_mono (by decide) (by decide) (by omega : m ≤ k + 2)).trans_lt
    (arrow_lt_arrow_add_three (by decide) le_rfl le_rfl k 10)).trans_le
    ((binaryArrow_strict (k + 2)).monotone hn)

/-! ## Polygons -/

/-- A polygon with `k + 3` sides around `n ≥ 3` is worth at least `k + 1` arrows. -/
theorem arrow3_le_polygon : ∀ k {n}, 3 ≤ n → arrow3 (k + 1) n ≤ polygon k n
  | 0, n, hn => by
    rw [arrow3_one, polygon_zero]
    exact Nat.pow_le_pow_left hn n
  | k + 1, n, hn => by
    have iter (m : ℕ) : arrow3 (k + 2) m ≤ (polygon k)^[m] n := by
      induction m with
      | zero => rw [arrow3_succ_zero]; exact (by decide : 1 ≤ 3).trans hn
      | succ m ih =>
        rw [arrow3_succ_succ, Function.iterate_succ_apply']
        exact (arrow3_mono (k + 1) ih).trans (arrow3_le_polygon k
          (hn.trans (Function.id_le_iterate_of_id_le (le_polygon k) m n)))
    exact iter n

end Googology.ArrowBases
