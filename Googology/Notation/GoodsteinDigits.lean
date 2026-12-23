import Googology.Notation.FirstWitness
import Googology.Notation.Goodstein
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Goodstein sequences with at most four digits

From the third term on, the Goodstein sequences of 4 and 5 are below the fourth power of their base,
and the base is at least four. Then every exponent is below the base, so the base change keeps the
digits, and one step only subtracts one from a numeral with four digits.

`Reaches n s e a c d` says that the sequence of `n` has the digits `e, a, c, d` at the step whose next
base is `s`. Counting by the next base makes the descent short to state: removing one unit of the
second digit doubles `s`, and removing one unit of the third digit turns `s` into `s * 2 ^ s`.
-/

namespace Googology.GoodsteinDigits

open Goodstein

/-! ## Base change keeps the digits -/

private theorem rebase_zero (b c : ℕ) (hb : 2 ≤ b) : rebase b c 0 hb = 0 := by
  rw [rebase]
  simp

/-- The base change treats the leading digit `d` in front of `b ^ k` separately. -/
private theorem rebase_lead {b c k d r : ℕ} (hb : 2 ≤ b) (hd : d < b) (hr : r < b ^ k) :
    rebase b c (d * b ^ k + r) hb =
      (if d = 0 then 0 else d * c ^ rebase b c k hb) + rebase b c r hb := by
  by_cases h0 : d = 0
  · simp [h0]
  · have hpos : 0 < b ^ k := Nat.pow_pos (by omega)
    have hlow : b ^ k ≤ d * b ^ k + r :=
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)).trans (Nat.le_add_right _ _)
    have hhigh : d * b ^ k + r < b ^ (k + 1) := by
      rw [pow_succ]
      nlinarith
    have hlog : Nat.log b (d * b ^ k + r) = k :=
      (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hlow, hhigh⟩
    have hdiv : (d * b ^ k + r) / b ^ k = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
    have hmod : (d * b ^ k + r) % b ^ k = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [rebase, dite_eq_right (by omega)]
    simp only [hlog, hdiv, hmod, ite_eq_right h0]

private theorem rebase_small {b c d : ℕ} (hb : 2 ≤ b) (hd : d < b) : rebase b c d hb = d := by
  have h := rebase_lead (c := c) (k := 0) (r := 0) hb hd (by simp)
  simp only [pow_zero, mul_one, add_zero, rebase_zero] at h
  rw [h]
  split <;> omega

private theorem rebase_digit {b c k d r : ℕ} (hb : 2 ≤ b) (hk : k < b) (hd : d < b)
    (hr : r < b ^ k) : rebase b c (d * b ^ k + r) hb = d * c ^ k + rebase b c r hb := by
  rw [rebase_lead hb hd hr, rebase_small hb hk]
  split
  · simp [*]
  · rfl

/-- The number with the digits `e, a, c, d` in base `b`. -/
def digits (b e a c d : ℕ) : ℕ := e * b ^ 3 + (a * b ^ 2 + (c * b ^ 1 + d))

private theorem rebase_digits {b b' e a c d : ℕ} (hb : 2 ≤ b) (h4 : 4 ≤ b) (he : e < b)
    (ha : a < b) (hc : c < b) (hd : d < b) :
    rebase b b' (digits b e a c d) hb = digits b' e a c d := by
  have h1 : c * b ^ 1 + d < b ^ 2 := by nlinarith
  have h2 : a * b ^ 2 + (c * b ^ 1 + d) < b ^ 3 := by
    rw [pow_succ b 2]
    nlinarith
  rw [digits, rebase_digit hb (by omega) he h2, rebase_digit hb (by omega) ha h1,
    rebase_digit hb (by omega) hc (by simpa using hd), rebase_small hb hd, digits]

/-! ## The descent -/

/-- The Goodstein sequence of `n` has the digits `e, a, c, d` at the step whose next base is `s`. -/
def Reaches (n s e a c d : ℕ) : Prop :=
  ∃ t, t + 3 = s ∧ term n t = digits (t + 2) e a c d

/-- One step subtracts one from the numeral, whose digits the base change has kept. -/
theorem Reaches.next {n s e a c d e' a' c' d' : ℕ} (h : Reaches n s e a c d) (hs : 5 ≤ s)
    (he : e < s - 1) (ha : a < s - 1) (hc : c < s - 1) (hd : d < s - 1)
    (hdigits : digits s e a c d - 1 = digits s e' a' c' d') : Reaches n (s + 1) e' a' c' d' := by
  obtain ⟨t, rfl, ht⟩ := h
  refine ⟨t + 1, by omega, ?_⟩
  rw [term, ht, rebase_digits (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact hdigits

/-- The last digit runs down to zero, one step at a time. -/
theorem Reaches.units {n e a c : ℕ} : ∀ {d s : ℕ}, Reaches n s e a c d → 5 ≤ s → e < s - 1 →
    a < s - 1 → c < s - 1 → d < s - 1 → Reaches n (s + d) e a c 0
  | 0, _, h, _, _, _, _, _ => h
  | d + 1, s, h, hs, he, ha, hc, hd => by
    have h' : Reaches n (s + 1) e a c d := h.next hs he ha hc hd (by simp only [digits]; omega)
    rw [show s + (d + 1) = s + 1 + d by omega]
    exact h'.units (by omega) (by omega) (by omega) (by omega) (by omega)

/-- One unit of the second digit doubles the next base. -/
theorem Reaches.double {n s e a c : ℕ} (h : Reaches n s e a (c + 1) 0) (hs : 5 ≤ s)
    (he : e < s - 1) (ha : a < s - 1) (hc : c + 1 < s - 1) : Reaches n (2 * s) e a c 0 := by
  have h' : Reaches n (s + 1) e a c (s - 1) := by
    refine h.next hs he ha hc (by omega) ?_
    have : (c + 1) * s ^ 1 = c * s ^ 1 + s := by ring
    simp only [digits]
    omega
  rw [show 2 * s = s + 1 + (s - 1) by omega]
  exact h'.units (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `j` units of the second digit double the next base `j` times. -/
theorem Reaches.doubles {n e a c : ℕ} : ∀ {j s : ℕ}, Reaches n s e a (c + j) 0 → 5 ≤ s →
    e < s - 1 → a < s - 1 → c + j < s - 1 → Reaches n (s * 2 ^ j) e a c 0
  | 0, s, h, _, _, _, _ => by simpa using h
  | j + 1, s, h, hs, he, ha, hc => by
    rw [show s * 2 ^ (j + 1) = 2 * s * 2 ^ j by ring]
    exact (h.double hs he ha hc).doubles (by omega) (by omega) (by omega) (by omega)

/-- One unit of the third digit leaves the largest possible second digit, at twice the base. -/
theorem Reaches.borrow {n s e a : ℕ} (h : Reaches n s e (a + 1) 0 0) (hs : 5 ≤ s)
    (he : e < s - 1) (ha : a + 1 < s - 1) : Reaches n (2 * s) e a (s - 1) 0 := by
  have h' : Reaches n (s + 1) e a (s - 1) (s - 1) := by
    refine h.next hs he ha (by omega) (by omega) ?_
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have : (a + 1) * (r + 1) ^ 2 = a * (r + 1) ^ 2 + (r * (r + 1) ^ 1 + r) + 1 := by ring
    simp only [digits, Nat.add_sub_cancel]
    omega
  rw [show 2 * s = s + 1 + (s - 1) by omega]
  exact h'.units (by omega) (by omega) (by omega) (by omega) (by omega)

/-- One unit of the third digit turns the next base `s` into `s * 2 ^ s`. -/
theorem Reaches.power {n s e a : ℕ} (h : Reaches n s e (a + 1) 0 0) (hs : 5 ≤ s)
    (he : e < s - 1) (ha : a + 1 < s - 1) : Reaches n (s * 2 ^ s) e a 0 0 := by
  have h' := h.borrow hs he ha
  rw [show s - 1 = 0 + (s - 1) by omega] at h'
  have h'' := h'.doubles (by omega) (by omega) (by omega) (by omega)
  have : s * 2 ^ s = 2 * s * 2 ^ (s - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rwa [this]

/-! ## From digits to the length of the sequence -/

/-- If nothing up to `n` satisfies `P`, then the first witness is above `n`. -/
theorem lt_firstWitness {P : ℕ → Prop} {n : ℕ} (h : ∀ k ≤ n, ¬ P k) :
    ((n : ℕ) : ℕ∞) < firstWitness P := by
  classical
  unfold firstWitness
  split
  · next hex => exact Nat.cast_lt.mpr (Nat.lt_of_not_le fun hle => h _ hle (Nat.find_spec hex))
  · exact ENat.natCast_lt_top n

/-- Zero stays zero. -/
private theorem term_zero_of_le {n t t' : ℕ} (h : t ≤ t') (ht : term n t = 0) : term n t' = 0 := by
  induction h with
  | refl => exact ht
  | step _ ih => rw [term, ih, rebase_zero]

/-- A digit that is still there bounds the length of the sequence from below. -/
theorem Reaches.lt_firstWitness {n s e a c d : ℕ} (h : Reaches n s e a c d)
    (hpos : 0 < e ∨ 0 < a ∨ 0 < c ∨ 0 < d) :
    ((s - 3 : ℕ) : ℕ∞) < firstWitness fun t => term n t = 0 := by
  obtain ⟨t, rfl, ht⟩ := h
  have hne : term n t ≠ 0 := by
    rw [ht, digits]
    have : 0 < t + 2 := by omega
    rcases hpos with h | h | h | h <;> positivity
  rw [Nat.add_sub_cancel]
  exact Googology.GoodsteinDigits.lt_firstWitness fun k hk hz => hne (term_zero_of_le hk hz)

/-- When all digits are gone, the sequence has ended. -/
theorem Reaches.firstWitness_le {n s : ℕ} (h : Reaches n s 0 0 0 0) :
    (firstWitness fun t => term n t = 0) ≤ ((s - 3 : ℕ) : ℕ∞) := by
  obtain ⟨t, rfl, ht⟩ := h
  exact Googology.firstWitness_le (by rw [Nat.add_sub_cancel, ht]; simp [digits])

/-! ## The sequence of 4 -/

/-- The sequence of 4 starts 4, 26, 41, and 41 is 221 in base 4. -/
private theorem four_start : Reaches 4 5 0 2 2 1 := ⟨2, rfl, by decide +kernel⟩

/-- After 21 steps the sequence of 4 is twice the square of its base. -/
private theorem four_square : Reaches 4 24 0 2 0 0 :=
  Reaches.doubles (j := 2) (c := 0)
    (four_start.units (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Later it is exactly the square of its base. -/
theorem four_one_square : Reaches 4 (24 * 2 ^ 24) 0 1 0 0 :=
  four_square.power (by decide) (by decide) (by decide)

/-- After more than a googol of steps the sequence of 4 has not ended. The square of the base leaves
a second digit of `24 * 2 ^ 24 - 1`, and the first 400 units of it already double the base 400
times. -/
theorem ten_pow_lt_firstWitness_four :
    ((10 ^ 100 : ℕ) : ℕ∞) < firstWitness fun t => term 4 t = 0 := by
  have h := four_one_square.borrow (by decide) (by decide) (by decide)
  rw [show 24 * 2 ^ 24 - 1 = (24 * 2 ^ 24 - 401) + 400 by decide] at h
  have h' := (h.doubles (by decide) (by decide) (by decide) (by decide)).lt_firstWitness
    (Or.inr (Or.inr (Or.inl (by decide))))
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) h'
  have hpow : 10 ^ 100 ≤ 2 ^ 400 :=
    calc 10 ^ 100 ≤ (2 ^ 4) ^ 100 := Nat.pow_le_pow_left (by decide) 100
      _ = 2 ^ 400 := (pow_mul 2 4 100).symm
  have hone : 1 ≤ 2 ^ 400 := Nat.one_le_two_pow
  generalize 2 ^ 400 = x at hpow hone ⊢
  omega

/-! ## The sequence of 5 -/

/-- The sequence of 5 starts 5, 27, 255, and 255 is 3333 in base 4. -/
private theorem five_start : Reaches 5 5 3 3 3 3 := ⟨2, rfl, by decide +kernel⟩

/-- When the two last digits are gone, the next base is 64. -/
private theorem five_square : Reaches 5 64 3 3 0 0 :=
  Reaches.doubles (j := 3) (c := 0)
    (five_start.units (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- The sequence of 5 is longer than the sequence of 4. With `N = 24 * 2 ^ 24` the sequence of 4 has
ended when the next base is `N * 2 ^ N`. With `M = 64 * 2 ^ 64` the sequence of 5 still has its first
digit 3 when the next base is `M * 2 ^ M`. -/
theorem firstWitness_four_lt_five :
    (firstWitness fun t => term 4 t = 0) < firstWitness fun t => term 5 t = 0 := by
  -- `N` and `M` stay variables, so that Lean never tries to evaluate `2 ^ N` or `2 ^ M`.
  obtain ⟨N, hN, hN', four⟩ : ∃ N, 5 ≤ N ∧ N ≤ 24 * 2 ^ 24 ∧ Reaches 4 N 0 1 0 0 :=
    ⟨_, by decide, le_rfl, four_one_square⟩
  obtain ⟨M, hM, five⟩ : ∃ M, 24 * 2 ^ 24 ≤ M ∧ Reaches 5 M 3 2 0 0 :=
    ⟨64 * 2 ^ 64, by decide, five_square.power (by decide) (by decide) (by decide)⟩
  have hNM : N ≤ M := hN'.trans hM
  have h5 : 5 ≤ M := hN.trans hNM
  refine (four.power hN (by omega) (by omega)).firstWitness_le.trans_lt
    (lt_of_le_of_lt (Nat.cast_le.mpr ?_)
      ((five.power h5 (by omega) (by omega)).lt_firstWitness (Or.inl (by decide))))
  exact Nat.sub_le_sub_right (Nat.mul_le_mul hNM (Nat.pow_le_pow_right (by decide) hNM)) 3

end Googology.GoodsteinDigits
