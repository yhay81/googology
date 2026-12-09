import Googology.Catalog.Arrow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Skewes’s prime-counting bounds

Two papers give explicit bounds for a sign change of the difference between the prime count and the logarithmic integral.
-/

namespace Googology

/-- On p. 278 of his 1933 paper, Skewes exhibits the integer x₀ = 10^(10^(10^34)).
Assuming the Riemann hypothesis, π(x) exceeds li(x) for some x below this bound. -/
@[googol_node "Skewes’s 1933 bound"]
def skewes : Num := ((10 ^ (10 ^ (10 ^ 34)) : ℕ) : ℕ∞)

/-- The ceiling of X₁ = exp(exp(exp(7.703))) in Part I of Skewes's 1955 paper.
The prime-counting crossover below X₁ follows under his hypothesis (H) on zeros of ζ.
The ceiling gives an integer upper bound for the register. -/
@[googol_node "Skewes’s 1955 conditional bound X₁"]
noncomputable def skewesConditional : Num :=
  (⌈Real.exp (Real.exp (Real.exp (7703 / 1000 : ℝ)))⌉₊ : ℕ)

/-- The ceiling of exp(exp(exp(exp(7.705)))). At the end of Part II, Skewes gives
this upper bound for a sign change without assuming the Riemann hypothesis. -/
@[googol_node "Skewes’s 1955 unconditional bound"]
noncomputable def skewesUnconditional : Num :=
  (⌈Real.exp (Real.exp (Real.exp (Real.exp (7705 / 1000 : ℝ))))⌉₊ : ℕ)

/-- The decimal tower 10^(10^(10^1000)), printed as a further upper bound at the end
of the 1955 paper. Its exponent 1000 is itself written as 10³ there. -/
@[googol_node "Skewes’s 1955 decimal bound"]
def skewesDecimal : Num := ((10 ^ (10 ^ (10 ^ 1000)) : ℕ) : ℕ∞)

private theorem two_powers_lt {a b : ℕ} (h : a < b) :
    ((10 ^ (10 ^ a) : ℕ) : ℕ∞) < ((10 ^ (10 ^ b) : ℕ) : ℕ∞) :=
  Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by decide : 1 < 10)
    (Nat.pow_lt_pow_right (by decide : 1 < 10) h))

private theorem three_powers_lt {a b : ℕ} (h : a < b) :
    ((10 ^ (10 ^ (10 ^ a)) : ℕ) : ℕ∞) < ((10 ^ (10 ^ (10 ^ b)) : ℕ) : ℕ∞) :=
  two_powers_lt (Nat.pow_lt_pow_right (by decide : 1 < 10) h)

@[googol_edge] theorem googolplex_lt_skewes : googolplex < skewes :=
  two_powers_lt (a := 100) (b := 10 ^ 34) (by norm_num)

@[googol_edge] theorem skewes_lt_googolduplex : skewes < googolduplex :=
  three_powers_lt (a := 34) (b := 100) (by decide)

@[googol_edge] theorem googolduplex_lt_skewesDecimal : googolduplex < skewesDecimal :=
  three_powers_lt (a := 100) (b := 1000) (by decide)

@[googol_edge] theorem skewes_finite : skewes ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesConditional_finite : skewesConditional ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesUnconditional_finite : skewesUnconditional ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesDecimal_finite : skewesDecimal ≠ ⊤ := ENat.natCast_ne_top _

@[googol_edge] theorem skewesConditional_le_unconditional : skewesConditional ≤ skewesUnconditional := by
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  iterate 3 apply Real.exp_le_exp.mpr
  linarith [Real.add_one_le_exp (7705 / 1000 : ℝ)]

/-- Skewes's unconditional bound is far below the decimal tower 10^(10^(10^1000)) that he
prints at the end of Part II (p. 69); cf. Skewes (1955), *On the difference π(x) − li(x) (II)*,
https://doi.org/10.1112/plms/s3-5.1.48. The real inequality
`exp (exp (exp (exp 7.705))) < 10^(10^(10^1000))`, rounded up, gives a weak integer bound. -/
@[googol_edge] theorem skewesUnconditional_le_decimal : skewesUnconditional ≤ skewesDecimal := by
  unfold skewesUnconditional skewesDecimal
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  -- `2.3 < log 10`, the decimal logarithm that drives every estimate below
  have hlog : (2.3 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_gt_d9
    linarith
  -- `exp 7.705 < 2303`
  have hx : Real.exp (7705 / 1000 : ℝ) < 2303 := by
    have hsplit : (7705 / 1000 : ℝ) = 7 + 705 / 1000 := by norm_num
    rw [hsplit, Real.exp_add]
    have h7 : Real.exp 7 < 1097 := by
      have h : Real.exp 7 = Real.exp 1 ^ 7 := by simp
      rw [h]
      calc Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 :=
            pow_lt_pow_left₀ (Real.exp_one_lt_d9) (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < 1097 := by norm_num
    have h705 : Real.exp (705 / 1000 : ℝ) < 2.025 := by
      have h := Real.exp_bound' (x := (705 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 4)
        (by norm_num)
      exact h.trans_lt (by norm_num [Finset.sum_range_succ])
    calc Real.exp 7 * Real.exp (705 / 1000) < 1097 * 2.025 := by gcongr
      _ < 2303 := by norm_num
  -- `exp 2303 < 2.3 * 10^1000`
  have h2303 : Real.exp 2303 < 2.3 * ((10 ^ 1000 : ℕ) : ℝ) := by
    have h3 : Real.exp 3 < 21 := by
      have h : Real.exp 3 = Real.exp 1 ^ 3 := by simp
      rw [h]
      calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ (Real.exp_one_lt_d9) (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < 21 := by norm_num
    have h100 : Real.exp 100 < 2.7 * (10 : ℝ) ^ 43 := by
      have h10 : Real.exp 10 < 22027 := by
        have h : Real.exp 10 = Real.exp 1 ^ 10 := by simp
        rw [h]
        calc Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
              pow_lt_pow_left₀ (Real.exp_one_lt_d9) (le_of_lt (Real.exp_pos 1)) (by norm_num)
          _ < 22027 := by norm_num
      have h : Real.exp 100 = Real.exp 10 ^ 10 := by
        have e : (100 : ℝ) = ↑(10 : ℕ) * 10 := by push_cast; norm_num
        rw [e, Real.exp_nat_mul]
      rw [h]
      calc Real.exp 10 ^ 10 < 22027 ^ 10 := pow_lt_pow_left₀ h10 (by positivity) (by norm_num)
        _ < 2.7 * (10 : ℝ) ^ 43 := by norm_num
    have heq : Real.exp 2303 = Real.exp 100 ^ 23 * Real.exp 3 := by
      have e1 : (2303 : ℝ) = 2300 + 3 := by norm_num
      have e2 : (2300 : ℝ) = ↑(23 : ℕ) * 100 := by push_cast; norm_num
      rw [e1, Real.exp_add, e2, Real.exp_nat_mul]
    have hkey : (2.7 : ℝ) ^ 23 * 21 < 2.3 * (10 : ℝ) ^ 11 := by
      set_option maxRecDepth 10000 in
      norm_num
    rw [heq]
    calc Real.exp 100 ^ 23 * Real.exp 3 < (2.7 * (10 : ℝ) ^ 43) ^ 23 * 21 := by gcongr
      _ = (2.7 : ℝ) ^ 23 * 21 * (10 : ℝ) ^ 989 := by
          rw [mul_pow, ← pow_mul, show (43 * 23 : ℕ) = 989 from rfl,
            mul_right_comm]
      _ < 2.3 * (10 : ℝ) ^ 1000 := by
          calc (2.7 : ℝ) ^ 23 * 21 * (10 : ℝ) ^ 989
              < (2.3 * (10 : ℝ) ^ 11) * (10 : ℝ) ^ 989 :=
                mul_lt_mul_of_pos_right hkey (by positivity)
            _ = 2.3 * (10 : ℝ) ^ 1000 := by
                rw [mul_assoc, ← pow_add]
      _ = 2.3 * ((10 ^ 1000 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
  -- `exp (2.3 * 10^1000) < 10^(10^1000)`, since `2.3 < log 10`
  have hc : Real.exp (2.3 * ((10 ^ 1000 : ℕ) : ℝ)) < ((10 ^ (10 ^ 1000) : ℕ) : ℝ) := by
    have hR : ((10 ^ (10 ^ 1000) : ℕ) : ℝ) = Real.exp (↑(10 ^ 1000 : ℕ) * Real.log 10) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) (10 ^ 1000),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
      exact congrArg Real.exp (mul_comm _ _)
    rw [hR]
    apply Real.exp_lt_exp.mpr
    have hT : (0 : ℝ) < ((10 ^ 1000 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (by norm_num : (0 : ℕ) < 10) 1000)
    calc 2.3 * ((10 ^ 1000 : ℕ) : ℝ) < Real.log 10 * ((10 ^ 1000 : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hlog hT
      _ = ((10 ^ 1000 : ℕ) : ℝ) * Real.log 10 := by ring
  -- `exp (10^(10^1000)) < 10^(10^(10^1000))`, since `1 < log 10`
  have hd : Real.exp (((10 ^ (10 ^ 1000) : ℕ) : ℝ)) < ((10 ^ (10 ^ (10 ^ 1000)) : ℕ) : ℝ) := by
    have hR : ((10 ^ (10 ^ (10 ^ 1000)) : ℕ) : ℝ) =
        Real.exp (↑(10 ^ (10 ^ 1000) : ℕ) * Real.log 10) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) (10 ^ (10 ^ 1000)),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
      exact congrArg Real.exp (mul_comm _ _)
    rw [hR]
    apply Real.exp_lt_exp.mpr
    have hT : (0 : ℝ) < ((10 ^ (10 ^ 1000) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (by norm_num : (0 : ℕ) < 10) (10 ^ 1000))
    exact lt_mul_of_one_lt_right hT (by linarith)
  have hw : Real.exp (Real.exp (Real.exp (Real.exp (7705 / 1000)))) <
      ((10 ^ (10 ^ (10 ^ 1000)) : ℕ) : ℝ) :=
    (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr hx))).trans
      ((Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr h2303)).trans
        ((Real.exp_lt_exp.mpr hc).trans hd))
  exact le_of_lt hw

end Googology
