import Googology.Notation.ArrowIterates
import Mathlib.Computability.Ackermann

/-!
# Diagonals of the arrow recursion

Several functions raise the arrow count together with the right argument: the Péter diagonal
`A(n, n)`, Conway and Guy's `n ↑ⁿ n`, and level ω of the Löb–Wainer hierarchy. Each value is placed
between two values of `2 ↑ᵏ` or `3 ↑ᵏ` with nearly the same arrow count `k`, which puts these
diagonals in one order. The step of Graham's sequence is again a diagonal, so the sequence itself
is compared with the iterates of level ω one step at a time.

The last part shows that every level of the hierarchy is strictly increasing in its argument and
nondecreasing in the level.
-/

namespace Googology.DiagonalScale

open ArrowBases

/-! ## The Péter diagonal -/

/-- Row `m + 2` of the Ackermann–Péter function is `2 ↑ᵐ` with the argument and the value both
shifted by three. -/
theorem ack_add_three : ∀ m n, ack (m + 2) n + 3 = arrow 2 m (n + 3)
  | 0, n => by rw [ack_two]; simp only [arrow]; ring
  | m + 1, 0 => by
    rw [ack_succ_zero, ack_add_three m 1,
      show arrow 2 (m + 1) (0 + 3) = arrow 2 m (arrow 2 (m + 1) 2) from arrow_succ_succ 2 m 2,
      arrow_two_two]
  | m + 1, n + 1 => by
    rw [ack_succ_succ, ack_add_three m, ack_add_three (m + 1) n]
    exact (arrow_succ_succ 2 m (n + 3)).symm

/-- `2 ↑↑↑ m` leaves room for the two steps that pay for base three. -/
theorem add_three_le_binaryPentation {m : ℕ} (hm : 3 ≤ m) : m + 3 ≤ arrow 2 3 m := by
  have h3 : 6 ≤ arrow 2 3 3 := by
    have h : arrow 2 3 3 = 2 ^ arrow 2 2 3 := by
      rw [show arrow 2 3 3 = arrow 2 2 (arrow 2 3 2) from arrow_succ_succ 2 2 2, arrow_two_two,
        show arrow 2 2 4 = arrow 2 1 (arrow 2 2 3) from arrow_succ_succ 2 1 3, arrow_one]
    rw [h]
    exact (by decide : 6 ≤ 2 ^ 4).trans
      (Nat.pow_le_pow_right (by decide) (succ_le_arrow le_rfl 1 3))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := (binaryArrow_strict 3).add_le_nat k 3
  rw [Nat.add_comm k 3] at this
  omega

theorem tetration_le_binaryPentation {n : ℕ} (hn : 4 ≤ n) : arrow3 2 n ≤ arrow 2 3 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have h : 2 * arrow3 2 (m + 1) + 1 ≤ arrow 2 2 (m + 1 + 2) := two_mul_arrow3_succ_le 0 (m + 1)
  rw [arrow_succ_succ 2 2 m]
  exact (by omega : arrow3 2 (m + 1) ≤ arrow 2 2 (m + 1 + 2)).trans
    ((binaryArrow_strict 2).monotone (add_three_le_binaryPentation (by omega)))

theorem pentation_le_ack {n : ℕ} (hn : 5 ≤ n) : arrow3 3 n ≤ ack n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have h : 2 * arrow3 3 (m + 2) + 1 ≤ arrow 2 3 (m + 2 + 2) := two_mul_arrow3_succ_le 1 (m + 2)
  have pos : m + 2 + 1 ≤ arrow3 3 (m + 2) := succ_le_arrow3_succ 2 (m + 2)
  have step : arrow 2 3 (m + 2 + 2) < arrow 2 3 (m + 2 + 3) := binaryArrow_strict 3 (by omega)
  have rank : arrow 2 3 (m + 2 + 3) ≤ arrow 2 m (m + 2 + 3) :=
    binaryArrow_rank_mono (m + 2 + 3) (by omega : 3 ≤ m)
  have value := ack_add_three m (m + 2)
  omega

/-! ## Level ω -/

theorem ack_le_block {n : ℕ} (hn : 2 ≤ n) : ack n n ≤ Wainer.block 1 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [show Wainer.block 1 (0 + 2) = Wainer.rise Nat.succ 2 2 from rfl, rise_two,
      ack_two]
    decide
  have value := ack_add_three m (m + 2)
  -- Two of the `m + 2` iterations of the level below already suffice.
  have first : m + 2 + 3 ≤ Wainer.rise Nat.succ (m + 1) (m + 2) := by
    have h := arrow_two_le_rise m (by omega : 1 ≤ m + 2)
    have h0 := binaryArrow_rank_mono (m + 2) (Nat.zero_le m)
    simp only [arrow] at h0
    omega
  have second := ((binaryArrow_strict m).monotone first).trans
    (arrow_two_le_rise m (by omega : 1 ≤ Wainer.rise Nat.succ (m + 1) (m + 2)))
  have rest : Wainer.rise Nat.succ (m + 1) (Wainer.rise Nat.succ (m + 1) (m + 2)) ≤
      Wainer.block 1 (m + 2) :=
    Function.id_le_iterate_of_id_le (Wainer.le_rise Nat.le_succ (m + 1)) m _
  omega

theorem block_le_diagonal {n : ℕ} (hn : 3 ≤ n) : Wainer.block 1 n ≤ arrow n n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have upper : 2 * Wainer.block 1 (m + 1) ≤ arrow3 m (m + 1 + (m + 1)) := two_mul_rise_le m (m + 1)
  have room : m + 1 + (m + 1) ≤ arrow (m + 1) (m + 1) m :=
    (by omega : m + 1 + (m + 1) ≤ 3 * m).trans
      ((three_mul_le_arrow3 (m + 1) m).trans (arrow_base_mono (by decide) hn _ _))
  rw [arrow_succ_succ]
  exact (by omega : Wainer.block 1 (m + 1) ≤ arrow3 m (m + 1 + (m + 1))).trans
    ((arrow_base_mono (by decide) hn m _).trans ((arrow_strict (by omega) m).monotone room))

/-- `n ↑ⁿ n` grows with the base, the arrow count and the right argument together. -/
theorem diagonal_strict : StrictMono (fun n => arrow n n n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => rw [arrow_one_arg]; simp [arrow]
  | 1 => rw [arrow_one_arg, arrow_two_two]; decide
  | n + 2 =>
    exact ((arrow_base_mono (by omega) (by omega) _ _).trans
      (arrow_rank_mono (by omega : 2 ≤ n + 2 + 1) (by omega : 1 ≤ n + 2)
        (by omega : n + 2 ≤ n + 2 + 1))).trans_lt
      (arrow_strict (by omega) _ (by omega : n + 2 < n + 2 + 1))

/-! ## Graham's sequence -/

/-- For any base `a`, a right argument larger by `a` pays for the change to base three. The factor
`a` and the added `a` carry the induction through each new arrow. -/
theorem mul_arrow_add_le {a : ℕ} (ha : 2 ≤ a) :
    ∀ k w, a * arrow a (k + 2) w + a ≤ arrow3 (k + 2) (w + a)
  | k, 0 => by
    have := three_mul_le_arrow3 (k + 2) a
    rw [arrow_succ_zero, Nat.zero_add]
    omega
  | 0, w + 1 => by
    have ih := mul_arrow_add_le ha 0 w
    rw [show w + 1 + a = w + a + 1 by ring, arrow3_two_succ, arrow_succ_succ, arrow_one]
    simp only [Nat.zero_add] at ih
    generalize arrow a 2 w = x at *
    have sq : a ^ 2 ≤ 3 ^ a := by rw [pow_two]; exact sq_le_three_pow a
    have grow : a * a ^ x + a ≤ a ^ (x + 2) := by
      have h1 : 1 ≤ a ^ x := Nat.one_le_pow _ _ (by omega)
      have : a ^ (x + 2) = a * (a * a ^ x) := by ring
      rw [this]
      nlinarith [Nat.mul_le_mul ha h1]
    have square : (a ^ (x + 2)) ^ 2 ≤ (3 ^ (a * x + a)) ^ 2 :=
      calc (a ^ (x + 2)) ^ 2 = (a ^ 2) ^ (x + 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (3 ^ a) ^ (x + 2) := Nat.pow_le_pow_left sq _
        _ = 3 ^ (a * x + 2 * a) := by rw [← pow_mul]; ring_nf
        _ ≤ 3 ^ ((a * x + a) * 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        _ = (3 ^ (a * x + a)) ^ 2 := pow_mul _ _ _
    exact grow.trans (((Nat.pow_le_pow_iff_left (by decide)).mp square).trans
      (Nat.pow_le_pow_right (by decide) ih))
  | k + 1, w + 1 => by
    have ih := mul_arrow_add_le ha (k + 1) w
    have hx := Nat.le_mul_of_pos_left (arrow a (k + 1 + 2) w) (by omega : 0 < a)
    rw [show w + 1 + a = w + a + 1 by ring, show k + 1 + 2 = k + 2 + 1 from rfl,
      arrow3_succ_succ, arrow_succ_succ]
    exact (mul_arrow_add_le ha k _).trans (arrow3_mono (k + 2) (by
      rw [show k + 1 + 2 = k + 2 + 1 from rfl] at *
      omega))

theorem add_four_le_grahamSeq (n : ℕ) : n + 4 ≤ grahamSeq n := grahamSeq_strictMono.add_le_nat n 0

theorem diagonal_le_grahamSeq : ∀ n, arrow n n n ≤ grahamSeq n
  | 0 => by simp [arrow]
  | 1 => by
    rw [arrow_one_arg]
    exact (by decide : 1 ≤ 1 + 4).trans (add_four_le_grahamSeq 1)
  | n + 2 => by
    have change := mul_arrow_add_le (by omega : 2 ≤ n + 2) n (n + 2)
    have drop := Nat.le_mul_of_pos_left (arrow (n + 2) (n + 2) (n + 2)) (by omega : 0 < n + 2)
    have room : n + 2 + (n + 2) ≤ threes (n + 2) := by
      have : 2 * threes (n + 1) + 9 ≤ threes (n + 2) := two_mul_threes_le (n + 1)
      have := add_nine_le_threes (n + 1)
      omega
    calc arrow (n + 2) (n + 2) (n + 2) ≤ arrow3 (n + 2) (n + 2 + (n + 2)) := by omega
      _ ≤ threes (n + 2 + 1) := arrow3_le_threes_succ room
      _ ≤ threes (grahamSeq (n + 1)) :=
        threes_strict.monotone (by have := add_four_le_grahamSeq (n + 1); omega)

/-- From five on, level ω stays above the step of Graham's sequence at the argument before. -/
theorem threes_lt_block {x : ℕ} (hx : 4 ≤ x) : threes x < Wainer.block 1 (x + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ x)
  have h := two_mul_arrow3_succ_le k (k + 1)
  have base : threes (k + 2) ≤ arrow3 (k + 2) (k + 1) := arrow3_mono (k + 2) (by omega)
  have level := friedmanDiagonal_le_block (by omega : 1 ≤ k + 2 + 1)
  simp only [Nat.add_sub_cancel, show k + 1 + 2 = k + 2 + 1 from rfl] at *
  omega

/-- Graham's sequence starts at four and level ω is iterated from `n ≥ 5`. The lead of one is kept
at every step. -/
theorem grahamSeq_lt_iterate_block {n : ℕ} (hn : 5 ≤ n) (j : ℕ) :
    grahamSeq j < (Wainer.block 1)^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hj := add_four_le_grahamSeq j
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ (Wainer.block 1)^[j] n)
    rw [hx] at ih ⊢
    exact (threes_strict.monotone (by omega : grahamSeq j ≤ x)).trans_lt
      (threes_lt_block (by omega))

/-! ## Growth along the hierarchy -/

/-- Strictly increasing, and above the argument from one on. -/
structure Inflating (f : ℕ → ℕ) : Prop where
  strict : StrictMono f
  lt : ∀ {n}, 1 ≤ n → n < f n

theorem rise_le_succ {f : ℕ → ℕ} (hf : Inflating f) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Wainer.rise f r n ≤ Wainer.rise f (r + 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Function.id_le_iterate_of_id_le (Wainer.le_rise (fun _ => hf.strict.le_apply) r) m _

theorem rise_level_mono {f : ℕ → ℕ} (hf : Inflating f) {n : ℕ} (hn : 1 ≤ n) :
    Monotone (fun r => Wainer.rise f r n) :=
  monotone_nat_of_le_succ fun r => rise_le_succ hf r hn

theorem Inflating.rise {f : ℕ → ℕ} (hf : Inflating f) : ∀ r, Inflating (Wainer.rise f r)
  | 0 => hf
  | r + 1 => by
    have ih := Inflating.rise hf r
    refine ⟨fun n m h => ?_, fun {n} hn => (ih.lt hn).trans_le (rise_le_succ hf r hn)⟩
    exact (ih.strict.iterate n h).trans_le
      (Function.monotone_iterate_of_id_le (fun _ => ih.strict.le_apply) h.le m)

theorem Inflating.diagonal {f : ℕ → ℕ} (hf : Inflating f) :
    Inflating (fun n => Wainer.rise f n n) where
  strict n _ h := ((hf.rise n).strict h).trans_le (rise_level_mono hf (by omega) h.le)
  lt {n} hn := (hf.rise n).lt hn

theorem inflating_block : ∀ q, Inflating (Wainer.block q)
  | 0 => ⟨strictMono_id.add_const 1, fun _ => Nat.lt_succ_self _⟩
  | q + 1 => (inflating_block q).diagonal

theorem block_level_mono {n : ℕ} (hn : 1 ≤ n) : Monotone (fun q => Wainer.block q n) :=
  monotone_nat_of_le_succ fun q => rise_level_mono (inflating_block q) hn (Nat.zero_le n)

theorem block_diagonal_strict : StrictMono (fun n => Wainer.block n n) := fun n _ h =>
  ((inflating_block n).strict h).trans_le (block_level_mono (by omega) h.le)

/-- Level ω + 1 is at most level ω². They agree at one. -/
theorem rise_block_le_diagonal : ∀ n, Wainer.rise (Wainer.block 1) 1 n ≤ Wainer.block n n
  | 0 => Nat.zero_le _
  | 1 => le_rfl
  | n + 2 =>
    calc Wainer.rise (Wainer.block 1) 1 (n + 2) ≤ Wainer.block 2 (n + 2) :=
          rise_level_mono (inflating_block 1) (by omega) (by omega : 1 ≤ n + 2)
      _ ≤ Wainer.block (n + 2) (n + 2) := block_level_mono (by omega) (by omega : 2 ≤ n + 2)

end Googology.DiagonalScale
