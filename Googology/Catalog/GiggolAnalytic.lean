import Googology.Catalog.Bowers
import Googology.Catalog.FriedmanBounds

/-!
# The giggol below Friedman's analytic bound

The giggol `10↑↑100` lies below `3↑↑101`, and a tower of `n` threes is below a tower of `2n`
twos. The resulting tower of 202 twos is below `2↑↑(2↑↑↑183) ≤ 2↑^6 184`, Friedman's explicit
analytic bound.
-/

namespace Googology

private theorem tower_four : arrow 2 2 4 = 65536 := by
  have step (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow, arrow_one]
  norm_num [step, show arrow 2 2 0 = 1 by rw [arrow]]

private theorem two_mul_le_two_pow (n : ℕ) (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl <;> decide
    · have hpow : 2 ≤ 2 ^ n := by
        have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using h1
      have := ih h
      rw [pow_succ]
      omega

private theorem three_tower_lt_two_tower : ∀ n : ℕ, 1 ≤ n →
    arrow3 2 n < arrow 2 2 (2 * n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hzero : n = 0
    · subst hzero
      norm_num [arrow, arrow_one]
    · have hn' : 1 ≤ n := by omega
      have ih' := ih hn'
      have hx0 : 0 < arrow3 2 n := by
        have h := succ_le_arrow3_succ 1 n
        change n + 1 ≤ arrow3 2 n at h
        omega
      have h3 : 3 ^ arrow3 2 n < 4 ^ arrow3 2 n :=
        Nat.pow_lt_pow_left (by decide : 3 < 4) (Nat.pos_iff_ne_zero.mp hx0)
      have h4 : (4 : ℕ) ^ arrow3 2 n = 2 ^ (2 * arrow3 2 n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]
      have h3' : 3 ^ arrow3 2 n < 2 ^ (2 * arrow3 2 n) := by
        rw [h4] at h3
        exact h3
      have hy : 2 ≤ arrow 2 2 (2 * n) := by
        have h1 : arrow 2 2 1 = 2 := by norm_num [arrow]
        have hmono : arrow 2 2 1 ≤ arrow 2 2 (2 * n) :=
          (binaryArrow_strict 2).monotone (by omega)
        omega
      have h2 : 2 * arrow3 2 n < 2 ^ arrow 2 2 (2 * n) := by
        have hlt : 2 * arrow3 2 n < 2 * arrow 2 2 (2 * n) := by omega
        exact hlt.trans_le (two_mul_le_two_pow _ hy)
      have hpow : 2 ^ (2 * arrow3 2 n) < 2 ^ (2 ^ arrow 2 2 (2 * n)) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) h2
      have hstep1 : arrow 2 2 (2 * n + 1) = 2 ^ arrow 2 2 (2 * n) := by
        have h := arrow_succ_succ 2 1 (2 * n)
        simpa [arrow_one] using h
      have hstep2 : arrow 2 2 (2 * n + 2) = 2 ^ arrow 2 2 (2 * n + 1) := by
        have h := arrow_succ_succ 2 1 (2 * n + 1)
        simpa [arrow_one] using h
      have hgoal : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hgoal, show 2 * n + 2 = (2 * n + 1) + 1 from rfl, hstep2, hstep1]
      calc arrow3 2 (n + 1) = 3 ^ arrow3 2 n := arrow3_two_succ n
        _ < 2 ^ (2 * arrow3 2 n) := h3'
        _ < 2 ^ (2 ^ arrow 2 2 (2 * n)) := hpow

private theorem two_hundred_two_lt_arrow_two_three_183 : 202 < arrow 2 3 183 := by
  have h1 : arrow 2 2 4 ≤ arrow 2 2 183 :=
    (binaryArrow_strict 2).monotone (by decide : 4 ≤ 183)
  have h2 : arrow 2 2 183 ≤ arrow 2 3 183 :=
    binaryArrow_rank_mono 183 (by decide : 2 ≤ 3)
  have h3 : (202 : ℕ) < arrow 2 2 4 := by rw [tower_four]; norm_num
  exact h3.trans_le (h1.trans h2)

@[googol_edge]
theorem giggol_lt_friedmanAnalytic : giggol < friedmanAnalyticBound := by
  apply Nat.cast_lt.mpr
  have h101 : arrow3 2 101 < arrow 2 2 (2 * 101) :=
    three_tower_lt_two_tower 101 (by decide)
  have hstep : arrow 2 3 184 = arrow 2 2 (arrow 2 3 183) := by
    have h := arrow_succ_succ 2 2 183
    simpa using h
  have hmid : arrow 2 2 (2 * 101) < arrow 2 3 184 := by
    rw [hstep]
    exact binaryArrow_strict 2 two_hundred_two_lt_arrow_two_three_183
  have hrank : arrow 2 3 184 ≤ arrow 2 6 184 :=
    binaryArrow_rank_mono 184 (by decide : 3 ≤ 6)
  calc arrow 10 2 100 < arrow3 2 101 := arrow_ten_lt_arrow3_succ 0 100
    _ < arrow 2 2 (2 * 101) := h101
    _ < arrow 2 3 184 := hmid
    _ ≤ arrow 2 6 184 := hrank

end Googology
