import Googology.Notation.ArrowTen
import Googology.Notation.BeaverReach
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Kropitz's six-state machine of May 2022

The machine is `1RB0LD_1RC0RF_1LC1LA_0LE1RZ_1LF0RB_0RC0RE`, analysed by Pavel Kropitz, Shawn
Ligocki and Pascal Michel, https://bbchallenge.org/~pascal.michel/beh.html .

Write `1 0ⁿ 11 0ᵐ` for the tape with these symbols to the left of a blank scanned in state C, and
blanks to the right. Three rules drive the run.

* The inner loop turns `0 1 0ᵐ` into `1 0ᵐ⁺³`: one zero of the left block buys three on the right.
* Running that loop until the left block is empty turns `0⁴ 11 0ᵐ` into `11 0³ᵐ⁺¹⁷`.
* After `n / 4` such rounds from `m = 5`, the remainder `n % 4` decides. Remainder zero halts with
  `m + 3` ones. The others return to the shape `1 0ⁿ 11 0⁵` with `n` about `3 ^ (n / 4 + 3) / 2`.

All values of `m` on the way are `2` modulo `3`, so they are written `3 * j + 2`. The sweeps
over the working block have period three, which is why this residue matters.
-/

namespace Googology.Beaver.Kropitz

open Macro

/-- The transition table, with the states A to F numbered 0 to 5. -/
def machine : Machine 6
  | 0, false => (true, true, some 1)
  | 0, true => (false, false, some 3)
  | 1, false => (true, true, some 2)
  | 1, true => (false, true, some 5)
  | 2, false => (true, false, some 2)
  | 2, true => (true, false, some 0)
  | 3, false => (false, false, some 4)
  | 3, true => (true, true, none)
  | 4, false => (true, false, some 5)
  | 4, true => (false, true, some 1)
  | 5, false => (false, true, some 2)
  | 5, true => (false, true, some 4)

/-- A block of `m` blanks followed by `L`. -/
abbrev zeros (m : ℕ) (L : List Bool) : List Bool := List.replicate m false ++ L

/-- A block of `m` ones followed by `R`. -/
abbrev marks (m : ℕ) (R : List Bool) : List Bool := List.replicate m true ++ R

theorem zeros_push (m : ℕ) (L : List Bool) : zeros m (false :: L) = zeros (m + 1) L := by
  rw [zeros, zeros, List.replicate_succ', List.append_assoc]; rfl

theorem marks_push (m : ℕ) (R : List Bool) :
    List.replicate m true ++ true :: R = true :: marks m R := by
  rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl

/-- The tape `L` with state C scanning the first blank on its right. -/
abbrev atEdge (L : List Bool) : Config 6 := ⟨some 2, L, false, []⟩

/-- State C carries ones to the left across a block of blanks. -/
theorem sweep (m : ℕ) (L R : List Bool) :
    Reach machine ⟨some 2, zeros m L, false, R⟩ ⟨some 2, L, false, marks m R⟩ :=
  sweep_left rfl m L R

/-- States B, F, E in turn erase ones on the way back, three at a time. -/
theorem wipe (j : ℕ) (L R : List Bool) :
    Reach machine ⟨some 1, L, true, marks (3 * j) R⟩ ⟨some 1, zeros (3 * j) L, true, R⟩ := by
  induction j generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    have first : Reach machine ⟨some 1, L, true, marks (3 * (j + 1)) R⟩
        ⟨some 1, false :: false :: false :: L, true, marks (3 * j) R⟩ := ⟨3, rfl⟩
    have h := first.trans (ih (false :: false :: false :: L))
    rwa [zeros_push, zeros_push, zeros_push] at h

/-- The inner loop moves the last `1` one place to the left and leaves three more blanks after it. -/
theorem inner_step (j : ℕ) (L : List Bool) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: false :: L)))
      (atEdge (zeros (3 * (j + 1) + 2) (true :: L))) := by
  have turn : Reach machine ⟨some 2, true :: false :: L, false, marks (3 * j + 2) []⟩
      ⟨some 1, true :: L, true, marks (3 * (j + 1)) []⟩ := ⟨3, rfl⟩
  exact (sweep _ _ _).trans (turn.trans ((wipe (j + 1) _ _).trans ⟨2, rfl⟩))

theorem inner_loop (z j : ℕ) (L : List Bool) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: zeros z L)))
      (atEdge (zeros (3 * (j + z) + 2) (true :: L))) := by
  induction z generalizing j with
  | zero => exact ⟨0, rfl⟩
  | succ z ih =>
    have h := (inner_step j (zeros z L)).trans (ih (j + 1))
    rwa [show j + 1 + z = j + (z + 1) by omega] at h

/-- Four blanks of the counter turn the working block `0ᵐ` into `0³ᵐ⁺¹⁷`. -/
theorem outer_step (j : ℕ) (L : List Bool) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: true :: zeros 4 L)))
      (atEdge (zeros (3 * (3 * j + 7) + 2) (true :: true :: L))) := by
  have turn : Reach machine
      ⟨some 2, true :: true :: zeros 4 L, false, marks (3 * j + 2) []⟩
      ⟨some 1, true :: L, true, marks (3 * (j + 2)) [true]⟩ :=
    ⟨15, by simp [step, machine, Nat.mul_add, List.replicate_succ, marks_push]⟩
  have rebuild : Reach machine ⟨some 1, zeros (3 * (j + 2)) (true :: L), true, [true]⟩
      (atEdge (zeros (3 * 0 + 2) (true :: zeros (3 * j + 7) (true :: L)))) :=
    ⟨8, by simp [step, machine, zeros, Nat.mul_add, List.replicate_succ]⟩
  have h := (sweep _ _ _).trans (turn.trans ((wipe (j + 2) _ _).trans
    (rebuild.trans (inner_loop (3 * j + 7) 0 (true :: L)))))
  rwa [Nat.zero_add] at h

/-- After `k` outer steps the working block has `3 * j' + 2` blanks, where
`2 * j' + 7 = 3 ^ k * (2 * j + 7)`. -/
theorem outer_loop (k j : ℕ) (L : List Bool) :
    ∃ j', 2 * j' + 7 = 3 ^ k * (2 * j + 7) ∧
      Reach machine (atEdge (zeros (3 * j + 2) (true :: true :: zeros (4 * k) L)))
        (atEdge (zeros (3 * j' + 2) (true :: true :: L))) := by
  induction k generalizing j with
  | zero => exact ⟨j, by simp, 0, rfl⟩
  | succ k ih =>
    obtain ⟨j', hj, h⟩ := ih (3 * j + 7)
    refine ⟨j', by rw [hj, pow_succ]; ring, Reach.trans ?_ h⟩
    have e : zeros (4 * (k + 1)) L = zeros 4 (zeros (4 * k) L) := by
      rw [zeros, zeros, zeros, ← List.append_assoc, List.replicate_append_replicate,
        show 4 * (k + 1) = 4 + 4 * k by omega]
    rw [e]
    exact outer_step j _

/-- The tape `1 0ⁿ 11 0⁵`, with `z` blanks already visited on its far left. -/
abbrev shape (n z : ℕ) : Config 6 :=
  atEdge (zeros 5 (true :: true :: zeros n (true :: zeros z [])))

/-- The last pass over a block of ones builds the marks `11 0⁵` for the next round. -/
theorem restart (j : ℕ) (L : List Bool) :
    Reach machine ⟨some 1, L, true, marks (3 * j + 5) []⟩
      (atEdge (zeros 5 (true :: true :: zeros (3 * j + 5) L))) := by
  have split : marks (3 * j + 5) [] = marks (3 * (j + 1)) [true, true] := by
    simp [Nat.mul_add, List.replicate_succ, marks_push]
  have rebuild : Reach machine ⟨some 1, zeros (3 * (j + 1)) L, true, [true, true]⟩
      (atEdge (zeros (3 * 0 + 2) (true :: false :: true :: zeros (3 * j + 5) L))) :=
    ⟨15, by simp [step, machine, zeros, Nat.mul_add, List.replicate_succ]⟩
  rw [split]
  exact (wipe (j + 1) _ _).trans (rebuild.trans (inner_step 0 _))

theorem exit_one (j z : ℕ) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: true :: zeros 1 (true :: zeros z []))))
      (shape (3 * j + 5) z) := by
  have turn : Reach machine
      ⟨some 2, true :: true :: zeros 1 (true :: zeros z []), false, marks (3 * j + 2) []⟩
      ⟨some 1, true :: zeros z [], true, marks (3 * j + 5) []⟩ :=
    ⟨9, by simp [step, machine, List.replicate_succ]⟩
  exact (sweep _ _ _).trans (turn.trans (restart j _))

theorem exit_two (j z : ℕ) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: true :: zeros 2 (true :: zeros z []))))
      (shape (3 * j + 5) (z + 1)) := by
  have turn : Reach machine
      ⟨some 2, true :: true :: zeros 2 (true :: zeros z []), false, marks (3 * j + 2) []⟩
      ⟨some 1, true :: zeros (z + 1) [], true, marks (3 * j + 5) []⟩ :=
    ⟨11, by simp [step, machine, List.replicate_succ]⟩
  exact (sweep _ _ _).trans (turn.trans (restart j _))

theorem exit_three (j z : ℕ) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: true :: zeros 3 (true :: zeros z []))))
      (shape (3 * j + 11) (z - 4)) := by
  have turn : Reach machine
      ⟨some 2, true :: true :: zeros 3 (true :: zeros z []), false, marks (3 * j + 2) []⟩
      ⟨some 1, true :: zeros (z - 4) [], true, marks (3 * (j + 2) + 5) []⟩ := by
    refine ⟨27, ?_⟩
    rcases z with _ | _ | _ | _ | z <;>
      simp [step, machine, Nat.mul_add, List.replicate_succ]
  exact (sweep _ _ _).trans (turn.trans (restart (j + 2) _))

theorem exit_halt (j : ℕ) (L : List Bool) :
    Reach machine (atEdge (zeros (3 * j + 2) (true :: true :: true :: L)))
      ⟨none, true :: L, false, marks (3 * j + 4) []⟩ :=
  (sweep _ _ _).trans ⟨4, by simp [step, machine, List.replicate_succ]⟩

/-- The next length of the counter, for a remainder of `n` modulo four other than zero. -/
def next (n : ℕ) : ℕ :=
  if n % 4 = 3 then (3 ^ (n / 4 + 3) + 1) / 2 else (3 ^ (n / 4 + 3) - 11) / 2

theorem three_pow_odd (e : ℕ) : 3 ^ e % 2 = 1 := by simp [Nat.pow_mod]

theorem twenty_seven_le (k : ℕ) : 27 ≤ 3 ^ (k + 3) := by
  have := Nat.one_le_pow k 3 (by decide)
  rw [pow_add]; omega

/-- One full round, from a counter whose length is not a multiple of four. -/
theorem round (n z : ℕ) (hn : n % 4 ≠ 0) : ∃ z', Reach machine (shape n z) (shape (next n) z') := by
  obtain ⟨j, hj, h⟩ := outer_loop (n / 4) 1 (zeros (n % 4) (true :: zeros z []))
  have e : zeros (4 * (n / 4)) (zeros (n % 4) (true :: zeros z [])) =
      zeros n (true :: zeros z []) := by
    rw [zeros, zeros, ← List.append_assoc, List.replicate_append_replicate, Nat.div_add_mod]
  rw [e] at h
  have value : 3 ^ (n / 4 + 3) = 6 * j + 21 := by rw [pow_add]; omega
  have hlt := Nat.mod_lt n (show 4 > 0 by decide)
  rw [next, value]
  generalize n % 4 = r at *
  obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · rw [ite_eq_right (by decide), show (6 * j + 21 - 11) / 2 = 3 * j + 5 by omega]
    exact ⟨z, h.trans (exit_one j z)⟩
  · rw [ite_eq_right (by decide), show (6 * j + 21 - 11) / 2 = 3 * j + 5 by omega]
    exact ⟨z + 1, h.trans (exit_two j z)⟩
  · rw [ite_eq_left rfl, show (6 * j + 21 + 1) / 2 = 3 * j + 11 by omega]
    exact ⟨z - 4, h.trans (exit_three j z)⟩

/-- A counter whose length is a multiple of four leads to the halt, with a long block of ones. -/
theorem last_round (n z : ℕ) (hn : n % 4 = 0) :
    ∃ c, Reach machine (shape n z) c ∧ c.state = none ∧ 3 ^ (n / 4 + 3) ≤ 2 * ones c + 13 := by
  obtain ⟨j, hj, h⟩ := outer_loop (n / 4) 1 (true :: zeros z [])
  rw [show 4 * (n / 4) = n by omega] at h
  refine ⟨_, h.trans (exit_halt j _), rfl, ?_⟩
  have value : 3 ^ (n / 4 + 3) = 6 * j + 21 := by rw [pow_add]; omega
  simp [ones, value]
  omega

/-! ### Remainders

The remainder of `next n` modulo `2 ^ s` depends only on `n` modulo `2 ^ (s + 1)`, because the
powers of three are periodic modulo powers of two. Knowing a counter modulo `2 ^ (i + 2)` is thus
enough to decide the exits of the next `i` rounds, and no large power is ever evaluated. -/

theorem three_pow_period (i : ℕ) : 3 ^ 2 ^ (i + 1) ≡ 1 [MOD 2 ^ (i + 3)] := by
  induction i with
  | zero => decide
  | succ i ih =>
    have low : 1 ≤ 3 ^ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by decide)
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' low).mp ih.symm
    have value : 3 ^ 2 ^ (i + 1) = 2 ^ (i + 3) * q + 1 := by omega
    rw [show 2 ^ (i + 1 + 1) = 2 ^ (i + 1) * 2 from pow_succ .., pow_mul, value]
    refine ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr
      ⟨q * (2 ^ (i + 2) * q + 1), ?_⟩).symm
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]
    ring

theorem three_pow_congr {i u v : ℕ} (h : u ≡ v [MOD 2 ^ (i + 1)]) :
    3 ^ u ≡ 3 ^ v [MOD 2 ^ (i + 3)] := by
  have reduce (w : ℕ) : 3 ^ w ≡ 3 ^ (w % 2 ^ (i + 1)) [MOD 2 ^ (i + 3)] := by
    conv_lhs => rw [← Nat.div_add_mod w (2 ^ (i + 1)), pow_add, pow_mul]
    simpa using ((three_pow_period i).pow (w / 2 ^ (i + 1))).mul_right (3 ^ (w % 2 ^ (i + 1)))
  exact (reduce u).trans ((congrArg (3 ^ ·) h ▸ Nat.ModEq.refl _ :
    3 ^ (u % 2 ^ (i + 1)) ≡ 3 ^ (v % 2 ^ (i + 1)) [MOD 2 ^ (i + 3)]).trans (reduce v).symm)

theorem next_congr {i a b : ℕ} (h : a ≡ b [MOD 2 ^ (i + 3)]) :
    next a ≡ next b [MOD 2 ^ (i + 2)] := by
  have low : a % 4 = b % 4 := h.of_dvd ⟨2 ^ (i + 1), by ring⟩
  have quarter : a / 4 ≡ b / 4 [MOD 2 ^ (i + 1)] := by
    rw [show 2 ^ (i + 3) = 4 * 2 ^ (i + 1) by ring] at h
    rw [Nat.ModEq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
  have powers := three_pow_congr (quarter.add_right 3)
  have ha := twenty_seven_le (a / 4)
  have hb := twenty_seven_le (b / 4)
  have oa := three_pow_odd (a / 4 + 3)
  have ob := three_pow_odd (b / 4 + 3)
  rw [show 2 ^ (i + 3) = 2 * 2 ^ (i + 2) by ring] at powers
  apply Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
  rw [next, next, low]
  split
  · convert powers.add_right 1 using 1 <;> omega
  · apply Nat.ModEq.add_right_cancel' 11
    convert powers using 1 <;> omega

/-- Whether a counter of length `a`, known modulo `2 ^ (i + 2)`, halts after exactly `i` rounds. -/
def haltsAfter : ℕ → ℕ → Bool
  | 0, a => a % 4 == 0
  | i + 1, a => a % 4 != 0 && haltsAfter i (next a % 2 ^ (i + 2))

/-- One round lifts `12 * 10↑↑w` to `12 * 10↑↑(w + 1)`, as `27 ^ (10↑↑w) ≥ 10 ^ (10↑↑w)`. -/
theorem growth {w n : ℕ} (h : 12 * arrow 10 2 w ≤ n) :
    24 * arrow 10 2 (w + 1) + 13 ≤ 3 ^ (n / 4 + 3) := by
  have pos : 1 ≤ arrow 10 2 w := one_le_arrow_ten 1 w
  rw [arrow_ten_two_succ]
  generalize arrow 10 2 w = T at *
  have ten : 10 ≤ 10 ^ T := by simpa using Nat.pow_le_pow_right (show 0 < 10 by decide) pos
  have base : 10 ^ T ≤ 27 ^ T := Nat.pow_le_pow_left (by decide) T
  have cube : 27 ^ T * 27 = 3 ^ (3 * T + 3) := by rw [pow_add, pow_mul]; norm_num
  have mono : 3 ^ (3 * T + 3) ≤ 3 ^ (n / 4 + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The run from a counter with known remainder, down to the halt. -/
theorem trajectory (i : ℕ) : ∀ a n z w, n ≡ a [MOD 2 ^ (i + 2)] → haltsAfter i a = true →
    12 * arrow 10 2 w ≤ n → ∃ c, Reach machine (shape n z) c ∧ c.state = none ∧
      12 * arrow 10 2 (w + i + 1) ≤ ones c := by
  induction i with
  | zero =>
    intro a n z w cong halts size
    have rem : n % 4 = 0 := by
      have := beq_iff_eq.mp halts
      exact Eq.trans cong this
    obtain ⟨c, h, stop, large⟩ := last_round n z rem
    have := growth size
    exact ⟨c, h, stop, by rw [Nat.add_zero]; omega⟩
  | succ i ih =>
    intro a n z w cong halts size
    rw [haltsAfter, Bool.and_eq_true, bne_iff_ne] at halts
    have rem : n % 4 = a % 4 := cong.of_dvd ⟨2 ^ (i + 1), by ring⟩
    obtain ⟨z', h⟩ := round n z (rem ▸ halts.1)
    have large : 12 * arrow 10 2 (w + 1) ≤ next n := by
      have := growth size
      rw [next]; split <;> omega
    obtain ⟨c, h', stop, final⟩ := ih _ _ z' _
      ((next_congr cong).trans (Nat.mod_modEq _ _).symm) halts.2 large
    exact ⟨c, h.trans h', stop, by rwa [show w + (i + 1) + 1 = w + 1 + i + 1 by omega]⟩

/-- The machine halts on the blank tape with at least `12 * 10↑↑15` ones. -/
theorem score_large : 12 * arrow 10 2 15 ≤ score machine 0 := by
  have start : Reach machine ⟨some 0, [], false, []⟩ (shape 5 0) :=
    ⟨45, by simp [step, machine, zeros, List.replicate_succ]⟩
  obtain ⟨z, first⟩ := round 5 0 (by decide)
  obtain ⟨c, h, stop, large⟩ := trajectory 14 35 (next 5) z 0 (by decide) (by decide +kernel)
    (by rw [arrow_succ_zero]; decide)
  rw [score_eq_of_reach (start.trans (first.trans h)) stop]
  exact large

end Googology.Beaver.Kropitz
