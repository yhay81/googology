import Googology.Notation.DiagonalScale
import Googology.Notation.LinearArray

/-!
# Iterates of diagonals from different starting points

Graham's sequence, the Graham–Rothschild bound, level ω + 1 of the Löb–Wainer hierarchy and Bowers's
arrays with fourth entry two all iterate a diagonal of the arrow notation, each from its own start.
If one step keeps a small lead, then any number of steps keeps it. So it is enough to compare the
starting points and the numbers of steps.
-/

namespace Googology.DiagonalIterates

open ArrowBases DiagonalScale

theorem two_mul_block_le {r n m : ℕ} (hn : n = r + 1) (hm : m = n + n) :
    2 * Wainer.block 1 n ≤ arrow3 r m := by
  subst hm hn
  exact two_mul_rise_le r (r + 1)

theorem grahamSeq_eq (n : ℕ) : grahamSeq n = threes^[n] 4 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Level ω keeps behind `n ↦ 3 ↑ⁿ 3` once it is behind by a factor of two. -/
theorem two_mul_block_lt_threes {x y : ℕ} (hx : 1 ≤ x) (h : 2 * x < y) :
    2 * Wainer.block 1 x < threes y := by
  have h1 := block_le_threes hx
  have h2 := two_mul_threes_le (2 * x)
  have h3 := threes_strict.monotone (by omega : 2 * x + 1 ≤ y)
  omega

theorem two_mul_iterate_block_lt {x y : ℕ} (hx : 1 ≤ x) (h : 2 * x < y) (j : ℕ) :
    2 * (Wainer.block 1)^[j] x < threes^[j] y := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact two_mul_block_lt_threes
      (hx.trans (Function.id_le_iterate_of_id_le (Wainer.le_block 1) j x)) ih

/-- The Graham–Rothschild step `n ↦ 2 ↑ⁿ 3` keeps a lead of three over `n ↦ 3 ↑ⁿ 3`. -/
theorem iterate_threes_add_three_le {x y : ℕ} (hx : 1 ≤ x) (h : x + 3 ≤ y) (j : ℕ) :
    threes^[j] x + 3 ≤ (fun m => arrow 2 m 3)^[j] y := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have grow : x ≤ threes^[j] x := Function.id_le_iterate_of_id_le
      (fun n => (Nat.le_add_right n 9).trans (add_nine_le_threes n)) j x
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ threes^[j] x)
    rw [hz] at ih ⊢
    have h1 := two_mul_threes_le (z + 1)
    have h2 := threes_lt_arrow_two_three z
    have h3 := binaryArrow_rank_mono 3 (by omega : z + 4 ≤ (fun m => arrow 2 m 3)^[j] y)
    simp only at h3
    have h4 := add_nine_le_threes (z + 1)
    have : z + 1 + 1 = z + 2 := rfl
    rw [this] at h1
    omega

/-! ## Four-entry arrays

At fourth entry two and base ten, an array is an iteration that starts from ten. The third entry
counts how often the passage to an iteration is repeated, as the levels above ω do. -/

private theorem iterate_lt_iterate {f g : ℕ → ℕ} {x : ℕ} (hx : 10 < x) (hg : ∀ y, y ≤ g y)
    (h : ∀ {y z}, y < z → x ≤ z → f y < g z) (j : ℕ) : f^[j] 10 < g^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h ih (Function.id_le_iterate_of_id_le hg j x)

theorem array_lt_rise : ∀ c {b x : ℕ}, b ≤ x → 13 ≤ x →
    LinearArray.value 10 b [c + 1, 2] < Wainer.rise (Wainer.block 1) (c + 1) x
  | 0, b, x, hb, hx => by
    rw [LinearArray.one_two 10 b (by decide)]
    refine (iterate_lt_iterate (by omega) (Wainer.le_block 1) (fun h hz => ?_) (b - 1)).trans_le
      (Function.monotone_iterate_of_id_le (Wainer.le_block 1) (by omega : b - 1 ≤ x) x)
    exact (arrow_ten_ten_lt_friedmanDiagonal h (hx.trans hz)).trans_le
      (friedmanDiagonal_le_block (by omega))
  | c + 1, b, x, hb, hx => by
    have grow := Wainer.le_rise (Wainer.le_block 1) (c + 1)
    rw [LinearArray.four_succ]
    exact (iterate_lt_iterate (by omega) grow
      (fun h hz => array_lt_rise c h.le (hx.trans hz)) (b - 1)).trans_le
      (Function.monotone_iterate_of_id_le grow (by omega : b - 1 ≤ x) x)

/-- Level ω·2 at `x` is level ω + x at `x`, and level ω² at three starts with level ω at three. -/
theorem array_lt_block_three {b c : ℕ} (hb : b ≤ 100) (hc : c + 1 ≤ 100) :
    LinearArray.value 10 b [c + 1, 2] < Wainer.block 3 3 := by
  obtain ⟨x, hx, large⟩ : ∃ x, x = Wainer.block 1 3 ∧ 100 ≤ x := by
    -- The exponent stays a variable, so that Lean never evaluates the power.
    have h (e : ℕ) : 100 ≤ 2 ^ e * 402653184 :=
      (by decide : 100 ≤ 402653184).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e))
    refine ⟨_, rfl, ?_⟩
    rw [block_three]
    exact h _
  have grow := (inflating_block 2).strict.monotone
  calc LinearArray.value 10 b [c + 1, 2] < Wainer.rise (Wainer.block 1) (c + 1) x :=
        array_lt_rise c (by omega) (by omega)
    _ ≤ Wainer.block 2 x := rise_level_mono (inflating_block 1) (by omega) (by omega)
    _ ≤ Wainer.block 2 (Wainer.block 2 3) := by
      rw [hx]
      exact grow (block_level_mono (by decide) (by decide : 1 ≤ 2))
    _ ≤ Wainer.block 2 (Wainer.block 2 (Wainer.block 2 3)) := Wainer.le_block 2 _
    _ = Wainer.rise (Wainer.block 2) 1 3 := (rise_one_three _).symm
    _ ≤ Wainer.block 3 3 := rise_level_mono (inflating_block 2) (by decide) (by decide : 1 ≤ 3)

end Googology.DiagonalIterates
