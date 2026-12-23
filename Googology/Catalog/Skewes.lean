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

/-- Bound a power of e with the first digits of e. -/
private theorem exp_nat_le (n : ℕ) : Real.exp n ≤ 2.7182818286 ^ n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n

private theorem exp_le_three_pow {x : ℝ} {n : ℕ} (h : x ≤ n) :
    Real.exp x ≤ ((3 ^ n : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  exact ((Real.exp_le_exp.mpr h).trans (exp_nat_le n)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n)

private theorem exp_le_ten_pow {x : ℝ} {n : ℕ} (h : x ≤ n) :
    Real.exp x ≤ ((10 ^ n : ℕ) : ℝ) :=
  (exp_le_three_pow h).trans (Nat.cast_le.mpr (Nat.pow_le_pow_left (by decide) n))

/-- The exponent stays a variable here, so that the kernel never evaluates the tower. -/
private theorem ceil_exp_lt {x : ℝ} {n : ℕ} (h : x ≤ ((10 ^ n : ℕ) : ℝ)) :
    ⌈Real.exp x⌉₊ < 10 ^ (10 ^ n) :=
  (Nat.ceil_le.mpr (exp_le_three_pow h)).trans_lt
    (Nat.pow_lt_pow_left (by decide) (Nat.pow_pos (by decide)).ne')

/-- Replacing e by 3 in the outermost exponential and by 10 in the next one leaves
exp(exp(7.705)) ≤ 10^1000 to show. The number exp(7.705) is about 2219, and 10^1000 is above
e^2300, since 10^10 is above e^23. A power of 3 is strictly below the same power of 10. -/
@[googol_edge]
theorem skewesUnconditional_lt_decimal : skewesUnconditional < skewesDecimal := by
  -- 7.705 is below 54/7, and e^54 is below 2300^7.
  have h1 : Real.exp (7705 / 1000) ≤ 2300 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    calc Real.exp ((7 : ℕ) * (7705 / 1000)) ≤ Real.exp (54 : ℕ) :=
          Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 2.7182818286 ^ 54 := exp_nat_le 54
      _ ≤ 2300 ^ 7 := by norm_num
  have h2 : Real.exp (Real.exp (7705 / 1000)) ≤ ((10 ^ 1000 : ℕ) : ℝ) := by
    calc Real.exp (Real.exp (7705 / 1000)) ≤ Real.exp ((100 : ℕ) * (23 : ℕ)) :=
          Real.exp_le_exp.mpr (h1.trans (by norm_num))
      _ = Real.exp (23 : ℕ) ^ 100 := Real.exp_nat_mul _ _
      _ ≤ (10 ^ 10) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos _).le ((exp_nat_le 23).trans (by norm_num)) 100
      _ = (10 : ℝ) ^ (10 * 100) := (pow_mul _ _ _).symm
      _ = ((10 ^ 1000 : ℕ) : ℝ) := (Nat.cast_pow 10 _).symm
  exact Nat.cast_lt.mpr (ceil_exp_lt (exp_le_ten_pow h2))

/-- Skewes gives a strict real inequality, which stays strict after rounding up. -/
@[googol_edge]
theorem skewesUnconditional_le_decimal : skewesUnconditional ≤ skewesDecimal :=
  skewesUnconditional_lt_decimal.le

end Googology
