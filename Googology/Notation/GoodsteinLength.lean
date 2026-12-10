import Googology.Notation.Goodstein
import Mathlib.Tactic.Ring

namespace Googology.Goodstein

open Googology.Wainer

/-! ## Base change of a short hereditary form -/

theorem rebase_zero {b c : ℕ} (hb : 2 ≤ b) : rebase b c 0 hb = 0 := by
  unfold rebase
  simp

theorem rebase_of_lt {b c n : ℕ} (hb : 2 ≤ b) (hn : n < b) : rebase b c n hb = n := by
  unfold rebase
  by_cases h : n = 0
  · simp [h]
  · simp only [h, dite_false]
    have hk : Nat.log b n = 0 := Nat.log_of_lt hn
    simp [hk, rebase_zero, Nat.div_one, Nat.mod_one]

theorem rebase_pos {b c n : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hn : 0 < n) :
    0 < rebase b c n hb := by
  unfold rebase
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp only [hn0, dite_false]
  set k := Nat.log b n
  have hp : b ^ k ≤ n := Nat.pow_log_le_self b hn0
  have hdiv : 1 ≤ n / b ^ k := Nat.div_pos hp (Nat.pow_pos (by omega))
  have hpow : 1 ≤ c ^ rebase b c k hb := Nat.one_le_pow _ c hc
  have hmul : 1 ≤ n / b ^ k * c ^ rebase b c k hb := by
    have : (1 : ℕ) * 1 ≤ n / b ^ k * c ^ rebase b c k hb := Nat.mul_le_mul hdiv hpow
    simpa using this
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _ |>.trans' hmul)

/-- A coefficient below the base, and a remainder below the base, change base in one piece. -/
theorem rebase_linear {b c q r : ℕ} (hb : 2 ≤ b) (hq : q < b) (hr : r < b) :
    rebase b c (q * b + r) hb = q * c + r := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa using rebase_of_lt hb hr
  · have hlt : q * b + r < b * b := by
      calc
        q * b + r < q * b + b := Nat.add_lt_add_left hr _
        _ = (q + 1) * b := by ring
        _ ≤ b * b := Nat.mul_le_mul_right _ hq
    have hle : b ≤ q * b + r := by
      have hq1 : (1 : ℕ) ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have hbq : b * 1 ≤ b * q := Nat.mul_le_mul_left b hq1
      rw [Nat.mul_one, Nat.mul_comm] at hbq
      exact le_trans hbq (Nat.le_add_right _ _)
    have hk : Nat.log b (q * b + r) = 1 := by
      refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
      · rw [Nat.pow_one]; exact hle
      · rw [show (1 + 1 : ℕ) = 2 by decide, Nat.pow_two]; exact hlt
    have hdiv : (q * b + r) / b = q := by
      refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
      rw [Nat.add_one_mul]
      exact Nat.add_lt_add_left hr _
    have hmod : (q * b + r) % b = r := Nat.mul_add_mod_of_lt hr
    unfold rebase
    have hpos : q * b + r ≠ 0 := by omega
    simp only [hpos, dite_false, hk, Nat.pow_one, hdiv, hmod, rebase_of_lt hb (by omega : 1 < b),
      rebase_of_lt hb hr, Nat.pow_one]

/-- Below the square of the base, one step stays below the next square. -/
private theorem coeffStep_lt (b q r : ℕ) (hb : 2 ≤ b) (hq : q < b) (hr : r < b) :
    q * (b + 1) + r < (b + 1) * (b + 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
  subst hk
  have hb1 : (2 + k) + 1 = k + 3 := by omega
  rw [hb1]
  have hqle : q ≤ k + 1 := by omega
  have hrle : r ≤ k + 1 := by omega
  have h1 : q * (k + 3) ≤ (k + 1) * (k + 3) := Nat.mul_le_mul_right _ hqle
  have h2 : q * (k + 3) + r ≤ (k + 1) * (k + 3) + (k + 1) := Nat.add_le_add h1 hrle
  have hfac : (k + 1) * (k + 3) + (k + 1) = (k + 1) * (k + 4) := by ring
  have hlt : (k + 1) * (k + 4) < (k + 3) * (k + 3) := by
    have heq : (k + 1) * (k + 4) + (k + 5) = (k + 3) * (k + 3) := by ring
    exact (Nat.lt_add_of_pos_right (by omega : 0 < k + 5)).trans_eq heq
  exact h2.trans_lt (by rw [hfac]; exact hlt)

theorem rebase_square {b c q r : ℕ} (hb : 3 ≤ b) (hq : q < b) (hr : r < b ^ 2) :
    rebase b c (q * b ^ 2 + r) (by omega) = q * c ^ 2 + rebase b c r (by omega) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hle : b ^ 2 ≤ q * b ^ 2 + r := by
      have hbq : b ^ 2 * 1 ≤ b ^ 2 * q := Nat.mul_le_mul_left _ hq1
      rw [Nat.mul_one, Nat.mul_comm] at hbq
      exact le_trans hbq (Nat.le_add_right _ _)
    have hlt : q * b ^ 2 + r < b ^ 3 := by
      calc
        q * b ^ 2 + r < q * b ^ 2 + b ^ 2 := Nat.add_lt_add_left hr _
        _ = (q + 1) * b ^ 2 := by ring
        _ ≤ b * b ^ 2 := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)
        _ = b ^ 2 * b := by ac_rfl
        _ = b ^ 3 := by rw [← Nat.pow_succ, show Nat.succ 2 = 3 by decide]
    have hk : Nat.log b (q * b ^ 2 + r) = 2 :=
      Nat.log_eq_of_pow_le_of_lt_pow hle (by rw [show (2 + 1 : ℕ) = 3 by decide]; exact hlt)
    have hdiv : (q * b ^ 2 + r) / b ^ 2 = q := by
      refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
      rw [Nat.add_one_mul]
      exact Nat.add_lt_add_left hr _
    have hmod : (q * b ^ 2 + r) % b ^ 2 = r := Nat.mul_add_mod_of_lt hr
    have h2 : (2 : ℕ) < b := by omega
    conv_lhs => unfold rebase
    split
    · next h => omega
    · simp only [hk, hdiv, hmod]
      rw [rebase_of_lt (by omega) h2]

/-- The value after `t` base-change-and-subtract steps, starting in base `b`. -/
def descend (b : ℕ) (hb : 2 ≤ b) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | t + 1 =>
      rebase (b + t) (b + t + 1) (descend b hb v t) (Nat.le_trans hb (Nat.le_add_right b t)) - 1

theorem descend_base {b b' v t : ℕ} (hb : 2 ≤ b) (h : b = b') :
    descend b hb v t = descend b' (h ▸ hb) v t := by
  subst h
  rfl

theorem descend_shift {b v t k : ℕ} (hb : 2 ≤ b) :
    descend b hb v (t + k) =
      descend (b + t) (Nat.le_trans hb (Nat.le_add_right b t)) (descend b hb v t) k := by
  induction k with
  | zero => simp [descend]
  | succ k ih =>
    rw [Nat.add_succ, descend, ih, descend]
    have hbase : b + (t + k) = b + t + k := by omega
    simp only [hbase]

theorem descend_small {b v k : ℕ} (hb : 2 ≤ b) (hv : v < b) (hk : k ≤ v) :
    descend b hb v k = v - k := by
  induction k with
  | zero => simp [descend]
  | succ k ih =>
    have hk' : k ≤ v := Nat.le_of_succ_le hk
    rw [descend, ih hk']
    have hlt : v - k < b + k := by omega
    rw [rebase_of_lt (Nat.le_trans hb (Nat.le_add_right b k)) hlt]
    omega

theorem descend_linear_prefix {b q r k : ℕ} (hb : 2 ≤ b) (hq : q < b) (hr : r < b)
    (hk : k ≤ r) :
    descend b hb (q * b + r) k = q * (b + k) + (r - k) := by
  induction k with
  | zero => simp [descend]
  | succ k ih =>
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    rw [descend, ih hk']
    have hq' : q < b + k := Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
    have hr' : r - k < b + k := by omega
    rw [rebase_linear (Nat.le_trans hb (Nat.le_add_right b k)) hq' hr']
    have hrest : 1 ≤ r - k := by omega
    have hstep : b + k + 1 = b + (k + 1) := by omega
    rw [hstep, Nat.add_sub_assoc hrest]
    have : r - k - 1 = r - (k + 1) := by omega
    rw [this]

theorem descend_linear_borrow {b q : ℕ} (hb : 2 ≤ b) (hq1 : 1 ≤ q) (hq : q < b) :
    descend b hb (q * b) 1 = (q - 1) * (b + 1) + b := by
  simp only [descend, Nat.add_zero]
  rw [show q * b = q * b + 0 by omega, rebase_linear hb hq (by omega)]
  have hc : 1 ≤ b + 1 := by omega
  calc
    q * (b + 1) + 0 - 1 = q * (b + 1) - 1 := by omega
    _ = (q - 1 + 1) * (b + 1) - 1 := by rw [Nat.sub_add_cancel hq1]
    _ = ((q - 1) * (b + 1) + (b + 1)) - 1 := by rw [Nat.add_mul, Nat.one_mul]
    _ = (q - 1) * (b + 1) + ((b + 1) - 1) := Nat.add_sub_assoc hc _
    _ = (q - 1) * (b + 1) + b := by omega

private theorem mul_sub_one_split (q c : ℕ) (hq : 1 ≤ q) (hc : 1 ≤ c) :
    q * c - 1 = (q - 1) * c + (c - 1) := by
  calc
    q * c - 1 = (q - 1 + 1) * c - 1 := by rw [Nat.sub_add_cancel hq]
    _ = ((q - 1) * c + c) - 1 := by rw [Nat.add_mul, Nat.one_mul]
    _ = (q - 1) * c + (c - 1) := Nat.add_sub_assoc hc _

/-- Steps until `q * b + r` reaches 0. `2 ^ q * (b + r + 1) - (b + 1)`. -/
def linSteps (b q r : ℕ) : ℕ := 2 ^ q * (b + r + 1) - (b + 1)

theorem linSteps_zero (b r : ℕ) : linSteps b 0 r = r := by
  unfold linSteps
  simp

theorem linSteps_succ (b q r : ℕ) :
    linSteps b (q + 1) r = r + 1 + linSteps (b + r + 1) q (b + r) := by
  unfold linSteps
  set m := b + r + 1 with hm
  have hsum : m + (b + r) + 1 = 2 * m := by omega
  have hmul : 2 ^ q * (2 * m) = 2 ^ (q + 1) * m := by
    calc
      2 ^ q * (2 * m) = 2 ^ q * 2 * m := by ring
      _ = 2 ^ (q + 1) * m := by rw [← Nat.pow_succ]
  rw [hsum, hmul]
  have hm1 : 1 ≤ m := by omega
  have htwo : 2 ≤ 2 ^ (q + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hle : m + 1 ≤ 2 ^ (q + 1) * m := by
    calc
      m + 1 ≤ m + m := by omega
      _ = 2 * m := by ring
      _ ≤ 2 ^ (q + 1) * m := Nat.mul_le_mul_right _ htwo
  generalize hP : 2 ^ (q + 1) * m = P at hle ⊢
  omega

theorem descend_linear_jump {b q r : ℕ} (hb : 2 ≤ b) (hq : q + 1 < b) (hr : r < b) :
    descend b hb ((q + 1) * b + r) (r + 1) = q * (b + r + 1) + (b + r) := by
  rw [descend_shift (t := r), descend_linear_prefix hb hq hr le_rfl, Nat.sub_self, Nat.add_zero]
  have hb' : 2 ≤ b + r := Nat.le_trans hb (Nat.le_add_right _ _)
  have hq' : q + 1 < b + r := Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  rw [descend_linear_borrow hb' (by omega) hq']
  have : (q + 1) - 1 = q := by omega
  rw [this]

theorem descend_linear_zero {b q r : ℕ} (hb : 2 ≤ b) (hq : q < b) (hr : r < b) :
    descend b hb (q * b + r) (linSteps b q r) = 0 := by
  induction q generalizing b r with
  | zero =>
    rw [linSteps_zero]
    simp only [zero_mul, zero_add]
    rw [descend_small hb hr le_rfl, Nat.sub_self]
  | succ q ih =>
    rw [linSteps_succ, descend_shift (t := r + 1), descend_linear_jump hb hq hr]
    exact ih (b := b + r + 1) (r := b + r) (by omega) (by omega) (by omega)

theorem descend_linear_pos {b q r s : ℕ} (hb : 2 ≤ b) (hq : q < b) (hr : r < b)
    (hs : s < linSteps b q r) : descend b hb (q * b + r) s ≠ 0 := by
  induction q generalizing b r s with
  | zero =>
    rw [linSteps_zero] at hs
    simp only [zero_mul, zero_add]
    rw [descend_small hb hr (Nat.le_of_lt hs)]
    exact Nat.sub_ne_zero_of_lt hs
  | succ q ih =>
    by_cases hsr : s ≤ r
    · rw [descend_linear_prefix hb hq hr hsr]
      apply ne_of_gt
      have hq1 : 1 ≤ q + 1 := by omega
      calc
        (0 : ℕ) < b + s := by omega
        _ = 1 * (b + s) := by ring
        _ ≤ (q + 1) * (b + s) := Nat.mul_le_mul_right _ hq1
        _ ≤ (q + 1) * (b + s) + (r - s) := Nat.le_add_right _ _
    · have hge : r + 1 ≤ s := Nat.succ_le_of_lt (Nat.lt_of_not_ge hsr)
      obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [linSteps_succ] at hs
      rw [descend_shift (t := r + 1), descend_linear_jump hb hq hr]
      apply ih (b := b + r + 1) (r := b + r) (by omega) (by omega) (by omega)
      exact (Nat.add_lt_add_iff_left).mp hs

theorem square_split (b : ℕ) : b * b - 1 = (b - 1) * b + (b - 1) := by
  cases b with
  | zero => decide
  | succ b =>
    have h : (b + 1) * (b + 1) = b * (b + 1) + b + 1 := by ring
    have hsub : (b + 1) * (b + 1) - 1 = b * (b + 1) + b := by
      rw [h]
      omega
    simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsub

theorem linSteps_square (b : ℕ) (hb : 1 ≤ b) :
    linSteps b (b - 1) (b - 1) = b * 2 ^ b - (b + 1) := by
  unfold linSteps
  have hsum : b + (b - 1) + 1 = 2 * b := by omega
  rw [hsum]
  have hpow : 2 ^ (b - 1) * (2 * b) = b * 2 ^ b := by
    have hb1 : b - 1 + 1 = b := by omega
    calc
      2 ^ (b - 1) * (2 * b) = 2 ^ (b - 1) * 2 * b := by ring
      _ = 2 ^ (b - 1 + 1) * b := by rw [← Nat.pow_succ]
      _ = 2 ^ b * b := by rw [hb1]
      _ = b * 2 ^ b := by ac_rfl
  rw [hpow]

theorem descend_square {b : ℕ} (hb : 2 ≤ b) :
    descend b hb (b ^ 2 - 1) (rise Nat.succ 2 b - (b + 1)) = 0 := by
  rw [Nat.pow_two, square_split b]
  have hsteps : linSteps b (b - 1) (b - 1) = rise Nat.succ 2 b - (b + 1) := by
    have hb1 : 1 ≤ b := by omega
    refine (linSteps_square b hb1).trans ?_
    rw [← rise_two]
  rw [← hsteps]
  exact descend_linear_zero hb (by omega) (by omega)

theorem descend_square_pos {b s : ℕ} (hb : 2 ≤ b) (hs : s < rise Nat.succ 2 b - (b + 1)) :
    descend b hb (b ^ 2 - 1) s ≠ 0 := by
  rw [Nat.pow_two, square_split b]
  have hsteps : rise Nat.succ 2 b - (b + 1) = linSteps b (b - 1) (b - 1) := by
    have hb1 : 1 ≤ b := by omega
    exact (rise_two b) ▸ (linSteps_square b hb1).symm
  rw [hsteps] at hs
  exact descend_linear_pos hb (by omega) (by omega) hs

theorem one_step_lt_square {b v : ℕ} (hb : 2 ≤ b) (hv : v < b * b) :
    rebase b (b + 1) v hb - 1 < (b + 1) * (b + 1) := by
  have hq : v / b < b := Nat.div_lt_of_lt_mul hv
  have hr : v % b < b := Nat.mod_lt _ (by omega)
  have hv' : v = v / b * b + v % b := by
    symm
    rw [Nat.mul_comm]
    exact Nat.div_add_mod v b
  rw [hv', rebase_linear hb hq hr]
  exact lt_of_le_of_lt (Nat.sub_le _ 1) (coeffStep_lt b (v / b) (v % b) hb hq hr)

theorem descend_below_square {b v t : ℕ} (hb : 2 ≤ b) (hv : v < b * b) :
    descend b hb v t < (b + t) * (b + t) := by
  induction t generalizing b v with
  | zero => simpa [descend] using hv
  | succ t ih =>
    rw [show t + 1 = 1 + t by omega, descend_shift]
    have hstep : descend b hb v 1 < (b + 1) * (b + 1) := by
      simpa [descend] using one_step_lt_square hb hv
    have hih := ih (by omega) hstep
    have : b + 1 + t = b + (1 + t) := by omega
    simpa [this] using hih

theorem descend_stick {b q r t : ℕ} (hb : 3 ≤ b) (hq : q < b) (hr : r < b ^ 2)
    (hpos : ∀ s < t, descend b (by omega) r s ≠ 0) :
    descend b (by omega) (q * b ^ 2 + r) t =
      q * (b + t) ^ 2 + descend b (by omega) r t := by
  induction t with
  | zero => simp [descend]
  | succ t ih =>
    have ihv := ih (fun s hs => hpos s (Nat.lt_succ_of_lt hs))
    have hne : descend b (by omega) r t ≠ 0 := hpos t (Nat.lt_succ_self _)
    have hlow : descend b (by omega) r t < (b + t) ^ 2 := by
      rw [Nat.pow_two]
      exact descend_below_square (by omega) (by simpa [Nat.pow_two] using hr)
    rw [descend, ihv, descend]
    rw [rebase_square (by omega : 3 ≤ b + t) (by omega : q < b + t) hlow]
    have h1 : 1 ≤ rebase (b + t) (b + t + 1) (descend b (by omega) r t) (by omega) :=
      Nat.succ_le_of_lt (rebase_pos (by omega) (by omega) (Nat.pos_of_ne_zero hne))
    rw [Nat.add_sub_assoc h1]
    have : b + t + 1 = b + (t + 1) := by omega
    simp [this]

theorem descend_square_borrow {b q : ℕ} (hb : 3 ≤ b) (hq1 : 1 ≤ q) (hq : q < b) :
    descend b (by omega) (q * b ^ 2) 1 =
      (q - 1) * (b + 1) ^ 2 + ((b + 1) ^ 2 - 1) := by
  simp only [descend, Nat.add_zero]
  rw [show q * b ^ 2 = q * b ^ 2 + 0 by omega]
  rw [rebase_square hb hq (Nat.pow_pos (by omega)), rebase_zero]
  have : q * (b + 1) ^ 2 + 0 - 1 = q * (b + 1) ^ 2 - 1 := by omega
  rw [this]
  exact mul_sub_one_split q ((b + 1) ^ 2) hq1 (Nat.one_le_pow _ _ (by omega))

/-- A leading coefficient `q` in front of `β² - 1` survives `f₂` iterated `q + 1` times. -/
theorem descend_coeff {q β : ℕ} (hβ : 3 ≤ β) (hq : q < β) :
    descend β (by omega) (q * β ^ 2 + (β ^ 2 - 1))
      ((rise Nat.succ 2)^[q + 1] β - (β + 1)) = 0 := by
  induction q generalizing β with
  | zero =>
    simp only [zero_mul, zero_add, Function.iterate_succ_apply, Function.iterate_zero]
    exact descend_square (by omega)
  | succ q ih =>
    set F := rise Nat.succ 2 β
    have hβ1 : 1 ≤ β := by omega
    have hF : β + 1 ≤ F := rise_two_succ_le β hβ1
    set T := F - (β + 1)
    have hlow_pos : ∀ s, s < T → descend β (by omega) (β ^ 2 - 1) s ≠ 0 :=
      fun s hs => descend_square_pos (by omega) hs
    have hAt := descend_stick (b := β) (q := q + 1) (r := β ^ 2 - 1) (t := T) hβ (by omega)
      (Nat.sub_lt (Nat.pow_pos (by omega)) (by decide)) hlow_pos
    have hzero_low : descend β (by omega) (β ^ 2 - 1) T = 0 := descend_square (by omega)
    have hbaseT : β + T = F - 1 := by omega
    have hvalT : descend β (by omega) ((q + 1) * β ^ 2 + (β ^ 2 - 1)) T =
        (q + 1) * (F - 1) ^ 2 := by
      rw [hAt, hzero_low, hbaseT, Nat.add_zero]
    have hborrow : descend β (by omega) ((q + 1) * β ^ 2 + (β ^ 2 - 1)) (T + 1) =
        q * F ^ 2 + (F ^ 2 - 1) := by
      rw [descend_shift (t := T), hAt, hzero_low, Nat.add_zero]
      rw [descend_square_borrow (by omega) (by omega) (by omega)]
      have hFeq : β + T + 1 = F := by omega
      have hq1 : (q + 1) - 1 = q := by omega
      simp [hFeq, hq1]
    have hF3 : 3 ≤ F := by omega
    have hqF : q < F := by omega
    have hrest := ih (β := F) hF3 hqF
    have hG : F + 1 ≤ (rise Nat.succ 2)^[q + 1] F := by
      rw [Function.iterate_succ_apply']
      have hpos : 1 ≤ (rise Nat.succ 2)^[q] F :=
        le_trans (by omega : 1 ≤ F) (rise_iter_ge q F)
      exact le_trans (Nat.succ_le_succ (rise_iter_ge q F))
        (rise_two_succ_le ((rise Nat.succ 2)^[q] F) hpos)
    have hiter : (rise Nat.succ 2)^[q + 2] β = (rise Nat.succ 2)^[q + 1] F := by
      rw [show q + 2 = (q + 1) + 1 from rfl, Function.iterate_succ_apply]
    have htot : T + 1 + ((rise Nat.succ 2)^[q + 1] F - (F + 1)) =
        (rise Nat.succ 2)^[(q + 1) + 1] β - (β + 1) := by
      rw [show (q + 1) + 1 = q + 2 from rfl, hiter]
      omega
    rw [← htot, descend_shift (t := T + 1), hborrow]
    have hbase : β + (T + 1) = F := by omega
    rw [descend_base (by omega) hbase]
    exact hrest

theorem term_eq_descend (start t : ℕ) :
    term start t = descend 2 (by decide) start t := by
  induction t with
  | zero => simp [term, descend]
  | succ t ih =>
    rw [term, descend, ih]
    have hbase : 2 + t = t + 2 := by omega
    simp only [hbase]

theorem term_add (start s t : ℕ) :
    term start (s + t) = descend (2 + s) (by omega) (term start s) t := by
  rw [term_eq_descend, term_eq_descend, descend_shift]

theorem descend_three_cube :
    descend 3 (by decide) (2 * 3 ^ 2 + (3 ^ 2 - 1))
      ((rise Nat.succ 2)^[2 + 1] 3 - (3 + 1)) = 0 :=
  descend_coeff (q := 2) (β := 3) (by decide) (by decide)

/-- Starting at 4, the sequence reaches 0 strictly before `f_ω(3)`. -/
theorem term_four_before_wainer : term 4 (block 1 3 - 3) = 0 := by
  have hone : term 4 1 = 26 := by decide +kernel
  have hval : (26 : ℕ) = 2 * 3 ^ 2 + (3 ^ 2 - 1) := by decide
  have hidx : (rise Nat.succ 2)^[3] 3 = (rise Nat.succ 2)^[2 + 1] 3 :=
    congrArg (fun k => (rise Nat.succ 2)^[k] 3) (by decide : (3 : ℕ) = 2 + 1)
  have h4 : 4 ≤ (rise Nat.succ 2)^[2 + 1] 3 := le_of_le_of_eq four_le_f2_cube hidx
  have hcut : block 1 3 - 3 = 1 + ((rise Nat.succ 2)^[2 + 1] 3 - (3 + 1)) := by
    apply Eq.trans (congrArg (fun n => n - 3) (block_one_three.trans hidx))
    generalize N : (rise Nat.succ 2)^[2 + 1] 3 = n at h4 ⊢
    omega
  rw [hcut, term_add, hone, hval]
  exact descend_three_cube

end Googology.Goodstein
