import Googology.Notation.ArrowTen
import Googology.Notation.BinaryArrow

/-!
# Arrows with different bases on one scale

With at least two arrows the base matters very little. Passing from base three to base ten is worth
less than one more step of the right argument (`ArrowTen`), and passing from base two to base three
is worth at most two steps. So for bases from two to ten, `a ↑ᵏ w < b ↑ᵏ (w + 3)`, whichever of the
two bases is larger. A comparison of two numbers with the same count of arrows then becomes a
comparison of their right arguments.

The second half does the same for the arrow count. The map `n ↦ 3 ↑ⁿ 3` turns a value into an arrow
count, and `3 ↑ᵏ w` with `w ≤ 3 ↑ᵏ 3` is at most `3 ↑ᵏ⁺¹ 3`.
-/

namespace Googology.ArrowBases

theorem succ_le_arrow {a : ℕ} (ha : 2 ≤ a) : ∀ k w, w + 1 ≤ arrow a (k + 1) w
  | _, 0 => by rw [arrow_succ_zero]
  | 0, w + 1 => by
    rw [arrow_one]
    exact Nat.succ_le_of_lt (Nat.lt_pow_self ha)
  | k + 1, w + 1 => by
    rw [arrow_succ_succ]
    exact (Nat.succ_le_succ (succ_le_arrow ha (k + 1) w)).trans (succ_le_arrow ha k _)

theorem arrow_one_arg (a : ℕ) : ∀ k, arrow a k 1 = a
  | 0 => by simp [arrow]
  | k + 1 => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, arrow_succ_succ, arrow_succ_zero]
    exact arrow_one_arg a k

/-- Every base from two on is strictly increasing in the right argument. -/
theorem arrow_strict {a : ℕ} (ha : 2 ≤ a) : ∀ k, StrictMono (arrow a k)
  | 0 => fun x y h => by
    simp only [arrow]
    exact Nat.mul_lt_mul_of_pos_left h (by omega)
  | k + 1 => by
    apply strictMono_nat_of_lt_succ
    intro w
    rw [arrow_succ_succ]
    cases k with
    | zero =>
      have := succ_le_arrow ha 0 w
      have := Nat.mul_le_mul_right (arrow a (0 + 1) w) ha
      simp only [arrow] at *
      omega
    | succ k => exact Nat.lt_of_succ_le (succ_le_arrow ha k _)

/-- One more arrow never gives a smaller number, from right argument one on. -/
theorem arrow_rank_mono {a : ℕ} (ha : 2 ≤ a) {w : ℕ} (hw : 1 ≤ w) :
    Monotone (fun k => arrow a k w) := by
  apply monotone_nat_of_le_succ
  intro k
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [arrow_succ_succ]
  exact (arrow_strict ha k).monotone (succ_le_arrow ha k v)

/-- From right argument one on, a larger base gives a larger number. -/
theorem arrow_base_strict {a b : ℕ} (ha : 2 ≤ a) (h : a < b) :
    ∀ k w, arrow a k (w + 1) < arrow b k (w + 1)
  | k, 0 => by rw [Nat.zero_add, arrow_one_arg, arrow_one_arg]; exact h
  | 0, w + 1 => by
    simp only [arrow]
    exact Nat.mul_lt_mul_of_pos_right h (by omega)
  | k + 1, w + 1 => by
    rw [arrow_succ_succ, arrow_succ_succ b]
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le'
      ((Nat.le_add_left 1 _).trans (succ_le_arrow ha k (w + 1)))
    have hstep := arrow_base_strict ha h k v
    rw [← hv] at hstep
    exact hstep.trans ((arrow_strict (ha.trans h.le) k) (arrow_base_strict ha h (k + 1) w))

theorem arrow_base_mono {a b : ℕ} (ha : 2 ≤ a) (h : a ≤ b) (k w : ℕ) :
    arrow a k w ≤ arrow b k w := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  cases w with
  | zero => cases k <;> simp [arrow]
  | succ w => exact (arrow_base_strict ha h k w).le

/-- Two and two give four, with any number of arrows. -/
theorem arrow_two_two : ∀ k, arrow 2 k 2 = 4
  | 0 => by simp [arrow]
  | k + 1 => by
    rw [show arrow 2 (k + 1) 2 = arrow 2 k (arrow 2 (k + 1) 1) from arrow_succ_succ 2 k 1,
      arrow_one_arg]
    exact arrow_two_two k

/-- Base three is worth at most two steps of the right argument at base two. The factor two and
the added one carry the induction through each new arrow. -/
theorem two_mul_arrow3_succ_le : ∀ k w, 2 * arrow3 (k + 2) w + 1 ≤ arrow 2 (k + 2) (w + 2)
  | 0, 0 => by rw [arrow3_succ_zero, arrow_two_two]; decide
  | 0, w + 1 => by
    have ih := two_mul_arrow3_succ_le 0 w
    have hx := succ_le_arrow3_succ 1 w
    rw [show w + 1 + 2 = (w + 2) + 1 from rfl, arrow3_two_succ, arrow_succ_succ, arrow_one]
    simp only [Nat.zero_add] at ih
    generalize arrow3 2 w = x at *
    calc 2 * 3 ^ x + 1 ≤ 2 * 4 ^ x := by
          have : 3 ^ x < 4 ^ x := Nat.pow_lt_pow_left (by decide) (by omega)
          omega
      _ = 2 ^ (2 * x + 1) := by rw [pow_succ, pow_mul]; ring
      _ ≤ 2 ^ arrow 2 2 (w + 2) := Nat.pow_le_pow_right (by decide) ih
  | k + 1, 0 => by rw [arrow3_succ_zero, arrow_two_two]; decide
  | k + 1, w + 1 => by
    have ih := two_mul_arrow3_succ_le (k + 1) w
    have hx := succ_le_arrow3_succ (k + 2) w
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl] at *
    rw [show w + 1 + 2 = (w + 2) + 1 from rfl, arrow3_succ_succ, arrow_succ_succ]
    exact (two_mul_arrow3_succ_le k _).trans ((arrow_strict le_rfl (k + 2)).monotone (by omega))

/-- For two bases from two to ten and at least two arrows, three more steps of the right argument
outweigh any change of base. -/
theorem arrow_lt_arrow_add_three {a b : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 10) (hb : 2 ≤ b) (k w : ℕ) :
    arrow a (k + 2) w < arrow b (k + 2) (w + 3) :=
  calc arrow a (k + 2) w ≤ arrow 10 (k + 2) w := arrow_base_mono ha ha' _ _
    _ < arrow3 (k + 2) (w + 1) := arrow_ten_lt_arrow3_succ k w
    _ ≤ arrow 2 (k + 2) (w + 3) := by
      have h := two_mul_arrow3_succ_le k (w + 1)
      rw [show w + 1 + 2 = w + 3 from rfl] at h
      omega
    _ ≤ arrow b (k + 2) (w + 3) := arrow_base_mono le_rfl hb _ _

/-! ## Values as arrow counts -/

/-- `n ↦ 3 ↑ⁿ 3`, the step of Graham's sequence. -/
def threes (n : ℕ) : ℕ := arrow3 n 3

theorem threes_succ (n : ℕ) : threes (n + 1) = arrow3 n (threes n) := arrow3_succ_three n

theorem add_nine_le_threes (n : ℕ) : n + 9 ≤ threes n := add_nine_le_arrow3_three n

theorem two_mul_threes_le (n : ℕ) : 2 * threes n + 9 ≤ threes (n + 1) := by
  have h := three_mul_le_arrow3 n (threes n)
  have := add_nine_le_threes n
  rw [threes_succ]
  omega

theorem threes_strict : StrictMono threes := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := two_mul_threes_le n
  omega

/-- A right argument up to `3 ↑ᵏ 3` is worth at most one more arrow. -/
theorem arrow3_le_threes_succ {k w : ℕ} (h : w ≤ threes k) : arrow3 k w ≤ threes (k + 1) := by
  rw [threes_succ]
  exact arrow3_mono k h

end Googology.ArrowBases
