import Googology.Catalog.Skewes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The conditional Skewes bound is strictly below the unconditional one

`skewesConditional` is the ceiling of exp(exp(exp(7.703))); `skewesUnconditional` is the
ceiling of one more exponential at 7.705. Moving from 7.703 to 7.705 adds more than one to
the inner exponential, and each further exponential turns a gap of more than one into a
gap of more than one, so the unconditional argument exceeds the conditional argument by
more than one. `Nat.ceil` turns that into a strict inequality.
-/

namespace Googology

/-- If two positive reals differ by more than one, one exponential keeps them more than one
apart. -/
private theorem exp_add_one_lt {r s : ℝ} (hr : 0 < r) (h : r + 1 < s) :
    Real.exp r + 1 < Real.exp s := by
  have h_exp : Real.exp (r + 1) < Real.exp s := Real.exp_lt_exp.mpr h
  have h_two : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h_pos : 0 < Real.exp r := Real.exp_pos r
  have h_mul : 2 * Real.exp r < Real.exp 1 * Real.exp r :=
    mul_lt_mul_of_pos_right h_two h_pos
  have h_r : 1 < Real.exp r := (Real.one_lt_exp_iff).mpr hr
  have h_step : Real.exp r + 1 < 2 * Real.exp r := by linarith
  calc
    Real.exp r + 1 < 2 * Real.exp r := h_step
    _ < Real.exp 1 * Real.exp r := h_mul
    _ = Real.exp (1 + r) := by rw [Real.exp_add]
    _ = Real.exp (r + 1) := by rw [add_comm]
    _ < Real.exp s := h_exp

private theorem exp_7703_add_one_lt_exp_7705 :
    Real.exp (7703 / 1000 : ℝ) + 1 < Real.exp (7705 / 1000 : ℝ) := by
  have hx : (500 : ℝ) < Real.exp (7703 / 1000 : ℝ) := by
    have h7 : (500 : ℝ) < Real.exp (7 : ℝ) := by
      have hbase : (2.7182818283 : ℝ) < Real.exp (1 : ℝ) := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ 7 < (Real.exp (1 : ℝ)) ^ 7 :=
        pow_lt_pow_left₀ (n := 7) hbase (by norm_num) (by norm_num)
      have hval : (500 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
      have hexp : Real.exp (7 : ℝ) = (Real.exp (1 : ℝ)) ^ 7 := by
        rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [hexp]
      linarith
    have hmono : Real.exp (7 : ℝ) < Real.exp (7703 / 1000 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hsmall : (1 : ℝ) + 2 / 1000 < Real.exp (2 / 1000 : ℝ) := by
    have h := Real.add_one_lt_exp (x := (2 / 1000 : ℝ)) (by norm_num)
    linarith
  have hprod : Real.exp (7703 / 1000 : ℝ) * (1 + 2 / 1000 : ℝ) <
      Real.exp (7703 / 1000 : ℝ) * Real.exp (2 / 1000 : ℝ) :=
    mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)
  have hsum : Real.exp (7703 / 1000 : ℝ) + 1 <
      Real.exp (7703 / 1000 : ℝ) * (1 + 2 / 1000 : ℝ) := by
    nlinarith [hx, Real.exp_pos (7703 / 1000 : ℝ)]
  calc
    Real.exp (7703 / 1000 : ℝ) + 1 <
        Real.exp (7703 / 1000 : ℝ) * (1 + 2 / 1000 : ℝ) := hsum
    _ < Real.exp (7703 / 1000 : ℝ) * Real.exp (2 / 1000 : ℝ) := hprod
    _ = Real.exp (7703 / 1000 + 2 / 1000 : ℝ) := by rw [← Real.exp_add]
    _ = Real.exp (7705 / 1000 : ℝ) := by norm_num

@[googol_edge]
theorem skewesConditional_lt_unconditional :
    skewesConditional < skewesUnconditional := by
  apply Nat.cast_lt.mpr
  have h1 := exp_add_one_lt (Real.exp_pos (7703 / 1000 : ℝ)) exp_7703_add_one_lt_exp_7705
  have h2 := exp_add_one_lt (Real.exp_pos (Real.exp (7703 / 1000 : ℝ))) h1
  have h3 := Real.add_one_lt_exp
    (x := Real.exp (Real.exp (Real.exp (7705 / 1000 : ℝ))))
    (Real.exp_ne_zero _)
  have hab : Real.exp (Real.exp (Real.exp (7703 / 1000 : ℝ))) + 1 <
      Real.exp (Real.exp (Real.exp (Real.exp (7705 / 1000 : ℝ)))) := by
    linarith
  have hcast : ((⌈Real.exp (Real.exp (Real.exp (7703 / 1000 : ℝ)))⌉₊ : ℕ) : ℝ) <
      ((⌈Real.exp (Real.exp (Real.exp (Real.exp (7705 / 1000 : ℝ))))⌉₊ : ℕ) : ℝ) := by
    have ha := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ Real.exp (Real.exp (Real.exp (7703 / 1000 : ℝ))) by positivity)
    have hb := Nat.le_ceil (Real.exp (Real.exp (Real.exp (Real.exp (7705 / 1000 : ℝ)))))
    exact ha.trans (hab.trans_le hb)
  exact_mod_cast hcast

end Googology
