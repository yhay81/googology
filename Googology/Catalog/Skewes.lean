import Googology.Catalog.Arrow
import Mathlib.Analysis.Complex.Exponential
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

/-- The 1955 decimal bound is smaller than a tower of six threes. The
factor-three margin carries through each change of base. -/
@[googol_edge]
theorem skewesDecimal_lt_tetr3_six : skewesDecimal < tetr3 6 := by
  have carry {n t : ℕ} (hn : n ≠ 0) (h : 3 * n + 1 ≤ t) :
      3 * 10 ^ n + 1 ≤ 3 ^ t := by
    have hh : 10 ^ n < 3 ^ (3 * n) := ten_pow_lt_three_pow hn le_rfl
    have hm : 3 * 10 ^ n < 3 * 3 ^ (3 * n) :=
      Nat.mul_lt_mul_of_pos_left hh (by decide)
    rw [← pow_succ' 3 (3 * n)] at hm
    exact (Nat.succ_le_of_lt hm).trans (Nat.pow_le_pow_right (by decide) h)
  have h3 : 3 * 1000 + 1 ≤ arrow3 2 3 := by rw [arrow3_two_three]; decide
  have h4 : 3 * 10 ^ 1000 + 1 ≤ arrow3 2 4 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, arrow3_two_succ]
    exact carry (by decide) h3
  have h5 : 3 * 10 ^ (10 ^ 1000) + 1 ≤ arrow3 2 5 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, arrow3_two_succ]
    exact carry (ten_pow_ne_zero _) h4
  have finish {n t : ℕ} (hn : n ≠ 0) (h : 3 * n + 1 ≤ t) : 10 ^ n < 3 ^ t :=
    ten_pow_lt_three_pow hn (Nat.le_of_succ_le h)
  have h6 : (10 ^ (10 ^ (10 ^ 1000)) : ℕ) < arrow3 2 6 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, arrow3_two_succ]
    exact finish (n := 10 ^ (10 ^ 1000)) (t := arrow3 2 5) (ten_pow_ne_zero _) h5
  exact Nat.cast_lt.mpr h6

@[googol_edge] theorem skewes_finite : skewes ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesConditional_finite : skewesConditional ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesUnconditional_finite : skewesUnconditional ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem skewesDecimal_finite : skewesDecimal ≠ ⊤ := ENat.natCast_ne_top _

@[googol_edge] theorem skewesConditional_le_unconditional : skewesConditional ≤ skewesUnconditional := by
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  iterate 3 apply Real.exp_le_exp.mpr
  linarith [Real.add_one_le_exp (7705 / 1000 : ℝ)]

end Googology
