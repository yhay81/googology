import Googology.Catalog.Goodstein
import Googology.Catalog.Skewes
import Googology.Catalog.TreeIterations
import Googology.Notation.ArrowIterates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numbers around the googol and the googolplex

Bounds from number theory, tree and graph sequences and the Löb–Wainer hierarchy that are short
towers of exponents. They are placed against the googol, the googolplex and the googolduplex.
-/

namespace Googology

/-- Giroux's lower bound for the weak tree number of 3 has fifteen digits. -/
@[googol_edge] theorem weakTreeBound_lt_googol : (844424930131960 : ℕ∞) < googol := by
  have h : (844424930131960 : ℕ) < 10 ^ 100 := by norm_num
  show (844424930131960 : ℕ∞) < ((10 ^ 100 : ℕ) : ℕ∞)
  exact_mod_cast h

/-- The level-ω value at 3 is 402653184 · 2^402653184, and the graph sequence has about
2^(3·2^95) members. -/
@[googol_edge] theorem wainerOmega_lt_subcubicSequenceBound :
    wainerOmega 3 < subcubicSequenceBound := by
  have compare {m n : ℕ} (hm : m < 2 ^ 29) (h : m + 30 ≤ n) : 2 ^ m * m < 2 ^ n - 9 := by
    have h1 : 2 ^ m * m ≤ 2 ^ m * 2 ^ 29 := Nat.mul_le_mul_left _ hm.le
    have h2 : 2 ^ (m + 30) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [show m + 30 = m + 29 + 1 from rfl, pow_succ, pow_add] at h2
    omega
  apply Nat.cast_lt.mpr
  rw [ArrowBases.block_three]
  exact compare (by decide) (by decide)

/-- The exponent 3 · 2^95 has thirty digits, and the googolplex has a googol of zeros. -/
@[googol_edge] theorem subcubicSequenceBound_lt_googolplex :
    subcubicSequenceBound < googolplex := by
  have compare {m n : ℕ} (hm : m ≠ 0) (h : m ≤ n) : 2 ^ m - 9 < 10 ^ n :=
    (Nat.sub_le _ _).trans_lt ((Nat.pow_lt_pow_left (by decide) hm).trans_le
      (Nat.pow_le_pow_right (by decide) h))
  exact Nat.cast_lt.mpr (compare (by decide) (by decide))

/-! ### The 1955 bounds of Skewes -/

private theorem ten_pow_lt_exp {n : ℕ} {x : ℝ} (h : (3 * n + 1 : ℕ) ≤ x) :
    ((10 ^ n : ℕ) : ℝ) < Real.exp x := by
  have h10 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  calc ((10 ^ n : ℕ) : ℝ) = 10 ^ n := by push_cast; rfl
    _ ≤ Real.exp 3 ^ n := pow_le_pow_left₀ (by norm_num) h10 n
    _ = Real.exp (n * 3) := (Real.exp_nat_mul 3 n).symm
    _ < Real.exp x := Real.exp_lt_exp.mpr (by push_cast at h; linarith)

/-- One more exponential on each side. The added one in the exponent pays for the smaller base e. -/
private theorem ten_pow_succ_lt_exp {n : ℕ} {x : ℝ} (h : ((10 ^ (n + 1) : ℕ) : ℝ) < x) :
    ((10 ^ (10 ^ n + 1) : ℕ) : ℝ) < Real.exp x := by
  apply ten_pow_lt_exp
  have h1 : 3 * (10 ^ n + 1) + 1 ≤ 10 ^ (n + 1) := by
    have := Nat.one_le_pow n 10 (by decide)
    rw [pow_succ]
    omega
  exact (Nat.cast_le.mpr h1).trans h.le

private theorem three_exp {n : ℕ} {x : ℝ} (h : (3 * (n + 1) + 1 : ℕ) ≤ Real.exp x) :
    ((10 ^ (10 ^ n + 1) : ℕ) : ℝ) < Real.exp (Real.exp (Real.exp x)) :=
  ten_pow_succ_lt_exp (ten_pow_lt_exp h)

private theorem lt_ceil_of_succ {n : ℕ} {x : ℝ} (h : ((10 ^ (n + 1) : ℕ) : ℝ) < x) :
    ((10 ^ n : ℕ) : ℕ∞) < (⌈x⌉₊ : ℕ) :=
  Nat.cast_lt.mpr ((Nat.pow_lt_pow_succ (by decide)).trans (Nat.lt_ceil.mpr h))

private theorem exp_seven {x : ℝ} (h : 7 ≤ x) : ((3 * (100 + 1) + 1 : ℕ) : ℝ) ≤ Real.exp x := by
  have h1 := Real.exp_one_gt_d9
  calc ((3 * (100 + 1) + 1 : ℕ) : ℝ) ≤ 2.7 ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
    _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp x := Real.exp_le_exp.mpr h

/-- Skewes's X₁ is about 10^(10^962), and the googolplex is 10^(10^100). -/
@[googol_edge] theorem googolplex_lt_skewesConditional : googolplex < skewesConditional :=
  lt_ceil_of_succ (three_exp (exp_seven (by norm_num)))

private theorem exp_le_three_pow {n : ℕ} {x : ℝ} (h : x ≤ n) : Real.exp x ≤ ((3 ^ n : ℕ) : ℝ) := by
  have h1 := Real.exp_one_lt_d9
  calc Real.exp x ≤ Real.exp n := Real.exp_le_exp.mpr h
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n
    _ = ((3 ^ n : ℕ) : ℝ) := by push_cast; rfl

/-- Replacing e by three and 7.703 by eight gives 3^(3^(3^8)), and 3↑↑5 is 3^(3^(3^27)). -/
@[googol_edge] theorem skewesConditional_lt_tetr3_five : skewesConditional < tetr3 5 := by
  apply Nat.cast_lt.mpr
  have h8 : (7703 / 1000 : ℝ) ≤ (8 : ℕ) := by norm_num
  have bound := Nat.ceil_le.mpr (exp_le_three_pow (exp_le_three_pow (exp_le_three_pow h8)))
  refine bound.trans_lt ?_
  rw [arrow3_two_succ 4, arrow3_two_succ 3, arrow3_two_three]
  have h {m n : ℕ} (hmn : m < n) : 3 ^ m < 3 ^ n := Nat.pow_lt_pow_right (by decide) hmn
  exact h (h (by decide : 3 ^ 8 < 7625597484987))

/-- Skewes's unconditional bound is about 10^(10^(10^964)), and the googolduplex is
10^(10^(10^100)). -/
@[googol_edge] theorem googolduplex_lt_skewesUnconditional : googolduplex < skewesUnconditional :=
  lt_ceil_of_succ (ten_pow_succ_lt_exp (three_exp (exp_seven (by norm_num))))

end Googology
