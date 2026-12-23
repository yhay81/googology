import Googology.Notation.BeaverReach
import Googology.Notation.BinaryArrow
import Mathlib.Tactic.Ring

/-!
# The six-state champion of June 2025

The machine is `1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE`, found by mxdys. The rules below
follow the analysis at https://wiki.bbchallenge.org/wiki/1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE .

The tape holds two nested binary counters whose digits are the blocks `111` for zero and `100` for
one. `counter w p c` is the tape

    111011  w  100 10 1ᵖ | 0 111 00 1³ᶜ⁺³

with the head at the bar, facing left, and the least significant digit of the outer counter `w`
nearest to the head.

* Lowering `w` by one lays down an inner counter of `c` digits, all of them one. Counting it down
  to zero takes `2 ^ c - 1` turns and leaves `c' = 2 ^ c - 1` and `p' = p + 5 + 3 * c`.
  Emptying `w` thus iterates `c ↦ 2 ^ c - 1` as many times as the value of `w`: a tetration.
* When `w` is empty, `p % 3` decides. Remainder one writes a new outer counter with more than
  `p / 3` digits, so the next tetration has a height exponential in `p`. Remainder zero halts,
  with more than `3 * c` ones on the tape.

The run has three such epochs, two resets and then the halt. That is enough for `2↑↑↑5`, which is
`2↑↑(2↑↑65536)`. The remainders only need `p` modulo six, since `c` stays odd.
-/

namespace Googology.Beaver.Champion

open Macro

/-- The transition table, with the states A to F numbered 0 to 5. -/
def machine : Machine 6
  | 0, false => (true, true, some 1)
  | 0, true => (true, true, some 0)
  | 1, false => (true, true, some 2)
  | 1, true => (true, true, none)
  | 2, false => (true, false, some 3)
  | 2, true => (false, true, some 5)
  | 3, false => (true, true, some 0)
  | 3, true => (false, false, some 4)
  | 4, false => (false, false, some 3)
  | 4, true => (true, true, some 2)
  | 5, false => (true, true, some 0)
  | 5, true => (false, true, some 4)

/-! ### Blocks of the tape -/

/-- A block of `n` ones followed by `L`. -/
def marks : ℕ → List Bool → List Bool
  | 0, L => L
  | n + 1, L => true :: marks n L

/-- The digits `w`, nearest first, followed by `L`. -/
def tape : List Bool → List Bool → List Bool
  | [], L => L
  | false :: w, L => true :: true :: true :: tape w L
  | true :: w, L => false :: false :: true :: tape w L

/-- What a rightward sweep leaves behind: `k` copies of `001`, nearest square first. -/
def gaps : ℕ → List Bool → List Bool
  | 0, L => L
  | k + 1, L => true :: false :: false :: gaps k L

theorem marks_marks (m n : ℕ) (L : List Bool) : marks m (marks n L) = marks (m + n) L := by
  induction m with
  | zero => rw [marks, Nat.zero_add]
  | succ m ih => rw [marks, ih, Nat.add_right_comm, marks]

theorem marks_cons (n : ℕ) (L : List Bool) : marks n (true :: L) = true :: marks n L :=
  marks_marks n 1 L

theorem count_marks (n : ℕ) : (marks n []).count true = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [marks, List.count_cons_self, ih]

theorem gaps_cons (k : ℕ) (L : List Bool) :
    gaps k (true :: L) = true :: tape (List.replicate k true) L := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gaps, ih, List.replicate_succ, tape]

theorem tape_append (u w L : List Bool) : tape (u ++ w) L = tape u (tape w L) := by
  induction u with
  | nil => rfl
  | cons d u ih => cases d <;> simp [tape, ih]

theorem tape_zeros (k : ℕ) (L : List Bool) :
    tape (List.replicate k false) L = marks (3 * k) L := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, tape, ih]; rfl

/-! ### Sweeps -/

/-- State E, about to read the nearest symbol of `L`, with `R` behind it. -/
abbrev facing (L R : List Bool) : Config 6 := ⟨some 4, L.tail, L.headD false, R⟩

/-- A blank is carried to the left across a block of ones. -/
theorem climb (n : ℕ) (L R : List Bool) :
    Reach machine (facing (marks n L) (false :: R)) (facing L (false :: marks n R)) := by
  induction n generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    have first : Reach machine (facing (marks (n + 1) L) (false :: R))
        (facing (marks n L) (false :: true :: R)) := ⟨3, by simp [step, machine, marks]⟩
    have h := first.trans (ih (true :: R))
    rwa [marks_cons] at h

/-- States C, F, E in turn cut a block of ones into copies of `001`. -/
theorem cut (k : ℕ) (L R : List Bool) :
    Reach machine ⟨some 2, L, true, marks (3 * k) R⟩ ⟨some 2, gaps k L, true, R⟩ := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have last : Reach machine ⟨some 2, gaps k L, true, marks 3 R⟩
        ⟨some 2, gaps (k + 1) L, true, R⟩ := ⟨3, by simp [step, machine, marks, gaps]⟩
    have h := ih (marks 3 R)
    rw [marks_marks] at h
    exact h.trans last

/-- State A runs to the right over a block of ones. -/
theorem slide (n : ℕ) (L R : List Bool) :
    Reach machine ⟨some 0, L, true, marks n R⟩
      ⟨some 0, marks (n + 1) L, R.headD false, R.tail⟩ := by
  induction n generalizing L with
  | zero => exact ⟨1, by simp [step, machine, marks]⟩
  | succ n ih =>
    have first : Reach machine ⟨some 0, L, true, marks (n + 1) R⟩
        ⟨some 0, true :: L, true, marks n R⟩ := ⟨1, by simp [step, machine, marks]⟩
    have h := first.trans (ih (true :: L))
    rwa [marks_cons] at h

/-- The turn at the digit `100`, which becomes `111`. -/
theorem turn (L R : List Bool) :
    Reach machine (facing (false :: false :: true :: L) (false :: true :: R))
      ⟨some 2, true :: true :: true :: true :: L, true, R⟩ :=
  ⟨4, by simp [step, machine]⟩

theorem finish (L R : List Bool) :
    Reach machine (facing (false :: true :: true :: true :: true :: L) (false :: R))
      (facing L (false :: true :: true :: true :: false :: false :: R)) :=
  ⟨11, by simp [step, machine]⟩

/-- The symbols behind the head: `0 111 00` and a block of `3 * c + 3` ones. -/
abbrev tail (c : ℕ) : List Bool :=
  false :: true :: true :: true :: false :: false :: marks (3 * c + 3) []

/-- At the right end of the visited tape the last `001` is folded back into a fresh `tail`. -/
theorem fold (L : List Bool) :
    Reach machine ⟨some 2, true :: L, true, [true, true]⟩ (facing L (tail 0)) :=
  ⟨32, by simp [step, machine, marks]⟩

/-! ### Counting down -/

/-- The value of a list of binary digits, least significant first. -/
def value : List Bool → ℕ
  | [] => 0
  | d :: w => d.toNat + 2 * value w

theorem value_ones (k : ℕ) (w : List Bool) :
    value (List.replicate k true ++ w) + 1 = 2 ^ k * (value w + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, value, pow_succ, Bool.toNat_true]
    linarith

theorem eq_zeros (w : List Bool) (h : value w = 0) : w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d with
    | true => simp [value] at h
    | false =>
      rw [List.length_cons, List.replicate_succ, ← ih (by simpa [value] using h)]

/-- A positive number ends in a one and some zeros, and lowering it by one flips those digits. -/
theorem borrow (w : List Bool) (v : ℕ) (h : value w = v + 1) :
    ∃ k u, w = List.replicate k false ++ true :: u ∧
      value (List.replicate k true ++ false :: u) = v := by
  induction w generalizing v with
  | nil => simp [value] at h
  | cons d w ih =>
    cases d with
    | true =>
      refine ⟨0, w, rfl, ?_⟩
      simp [value] at h ⊢
      omega
    | false =>
      simp only [value, Bool.toNat_false] at h
      obtain ⟨k, u, rfl, hv⟩ := ih (value w - 1) (by omega)
      refine ⟨k + 1, u, rfl, ?_⟩
      rw [List.replicate_succ, List.cons_append, value, hv, Bool.toNat_true]
      omega

/-- Lowering the inner counter by one adds three ones behind the head. -/
theorem decrement (k c : ℕ) (u L : List Bool) :
    Reach machine (facing (tape (List.replicate k false ++ true :: u) L) (tail c))
      (facing (tape (List.replicate k true ++ false :: u) L) (tail (c + 1))) := by
  rw [tape_append, tape_append, tape_zeros, tape, tape]
  generalize tape u L = U
  have start := climb (3 * k) (false :: false :: true :: U)
    (true :: true :: true :: false :: false :: marks (3 * c + 3) [])
  rw [marks_cons] at start
  have back : Reach machine
      ⟨some 2, gaps k (true :: true :: true :: true :: U), true,
        true :: true :: false :: false :: marks (3 * c + 3) []⟩
      ⟨some 0, true :: false :: true :: true :: true :: gaps k (true :: true :: true :: true :: U),
        true, marks (3 * c + 2) []⟩ := ⟨11, by simp [step, machine, marks]⟩
  have edge (V : List Bool) : Reach machine ⟨some 0, marks (3 * c + 2 + 1) (true :: V), false, []⟩
      (facing (marks (3 * c + 5) V) [false, true]) :=
    ⟨4, by simp [step, machine, marks, marks_cons]⟩
  have last := finish (tape (List.replicate k true) (true :: true :: true :: U))
    (marks (3 * c + 5) [true])
  rw [← gaps_cons] at last
  exact start.trans ((turn _ _).trans ((cut k _ _).trans (back.trans ((slide _ _ _).trans
    ((edge _).trans ((climb _ _ _).trans (by simpa [tail, marks, marks_cons, Nat.mul_add] using last)))))))

/-- Counting the inner counter down to zero adds its value to `c`. -/
theorem countdown (w L : List Bool) (c : ℕ) :
    Reach machine (facing (tape w L) (tail c))
      (facing (marks (3 * w.length) L) (tail (c + value w))) := by
  obtain ⟨v, hv⟩ : ∃ v, value w = v := ⟨_, rfl⟩
  induction v generalizing w c with
  | zero =>
    rw [hv, eq_zeros w hv, tape_zeros, List.length_replicate]
    exact ⟨0, rfl⟩
  | succ v ih =>
    obtain ⟨k, u, rfl, lower⟩ := borrow w v hv
    have h := (decrement k c u L).trans (ih _ (c + 1) lower)
    simpa [hv, lower, Nat.add_assoc, Nat.add_comm 1] using h

/-! ### The outer counter -/

/-- The leftmost block `111011` of the tape. -/
abbrev stop : List Bool := [true, true, false, true, true, true]

/-- The tape described at the top of the file. -/
def counter (w : List Bool) (p c : ℕ) : Config 6 :=
  facing (marks p (false :: true :: false :: false :: true :: tape w stop)) (tail c)

/-- The blocks behind the head once it has passed the separator `100 10 1ᵖ`. -/
abbrev passed (p c : ℕ) : List Bool :=
  true :: true :: true :: true :: false :: marks (p + 3) (false :: false :: marks (3 * c + 3) [])

/-- The head passes the separator and reaches the outer counter. -/
theorem pass (p c : ℕ) (w : List Bool) :
    Reach machine (counter w p c) (facing (tape w stop) (false :: passed p c)) := by
  have first := climb p (false :: true :: false :: false :: true :: tape w stop)
    (true :: true :: true :: false :: false :: marks (3 * c + 3) [])
  simp only [marks_cons] at first
  exact first.trans ⟨17, by simp [step, machine, marks]⟩

/-- A block of ones becomes an inner counter of `c` ones, which is then counted down. -/
theorem rebuild (c : ℕ) (L : List Bool) :
    Reach machine ⟨some 2, true :: L, true, marks (3 * c + 2) []⟩
      (facing (marks (3 * c) L) (tail (2 ^ c - 1))) := by
  have start := cut c (true :: L) [true, true]
  rw [gaps_cons, marks_cons, marks_cons] at start
  have full := value_ones c []
  rw [List.append_nil, value, Nat.zero_add, Nat.mul_one] at full
  have down := countdown (List.replicate c true) L 0
  rw [List.length_replicate, Nat.zero_add, Nat.eq_sub_of_add_eq full] at down
  exact start.trans ((fold _).trans down)

/-- Lowering the outer counter by one applies `c ↦ 2 ^ c - 1`. -/
theorem outer_decrement (k p c : ℕ) (u : List Bool) :
    Reach machine (counter (List.replicate k false ++ true :: u) p c)
      (counter (List.replicate k true ++ false :: u) (3 * c + (p + 5)) (2 ^ c - 1)) := by
  have start := pass p c (List.replicate k false ++ true :: u)
  rw [tape_append, tape_zeros, tape] at start
  have cross := climb (3 * k) (false :: false :: true :: tape u stop) (passed p c)
  simp only [marks_cons] at cross
  have back (L : List Bool) : Reach machine
      ⟨some 2, L, true, false :: marks (p + 3) (false :: false :: marks (3 * c + 3) [])⟩
      ⟨some 0, true :: false :: L, true, marks (p + 2) (false :: false :: marks (3 * c + 3) [])⟩ :=
    ⟨2, by simp [step, machine, marks]⟩
  have edge (L : List Bool) : Reach machine
      ⟨some 0, marks (p + 2 + 1) (true :: L), false, false :: marks (3 * c + 3) []⟩
      ⟨some 2, true :: marks (p + 5) L, true, marks (3 * c + 2) []⟩ :=
    ⟨2, by simp [step, machine, marks, marks_cons]⟩
  have h := start.trans (cross.trans ((turn _ _).trans ((cut (k + 1) _ _).trans
    ((back _).trans ((slide _ _ _).trans ((edge _).trans (rebuild c _)))))))
  rwa [marks_marks, gaps_cons, List.replicate_succ, tape,
    show tape (List.replicate k true) (true :: true :: true :: tape u stop) =
      tape (List.replicate k true ++ false :: u) stop by rw [tape_append, tape]] at h

/-- With the outer counter empty, the head passes the block `111011` and turns back. -/
theorem outer_empty (n p c : ℕ) :
    Reach machine (counter (List.replicate n false) p c)
      ⟨some 2, true :: true :: true :: true :: tape (List.replicate (n + 1) true) stop, true,
        marks (p + 3) (false :: false :: marks (3 * c + 3) [])⟩ := by
  have start := pass p c (List.replicate n false)
  rw [tape_zeros] at start
  have cross : Reach machine (facing (marks (3 * n) stop) (false :: passed p c)) (facing stop
      (false :: true :: true :: true :: true :: marks (3 * n) (false :: marks (p + 3)
        (false :: false :: marks (3 * c + 3) [])))) := by
    simpa only [marks_cons] using climb (3 * n) stop (passed p c)
  have around (Q : List Bool) : Reach machine
      (facing stop (false :: true :: true :: true :: true :: marks (3 * n) (false :: Q)))
      ⟨some 2, true :: true :: true :: false :: true :: true :: true :: [], true,
        marks (3 * (n + 1)) (true :: true :: false :: Q)⟩ :=
    ⟨24, by simp [step, machine, marks, marks_cons, Nat.mul_add]⟩
  have back (L Q : List Bool) : Reach machine
      ⟨some 2, gaps (n + 1) (true :: L), true, true :: true :: false :: Q⟩
      ⟨some 2, true :: true :: true :: true :: tape (List.replicate (n + 1) true) L, true, Q⟩ :=
    ⟨9, by simp [step, machine, gaps_cons]⟩
  exact start.trans (cross.trans ((around _).trans ((cut (n + 1) _ _).trans (back _ _))))

/-- Remainder one: the block of `p` ones becomes a new outer counter. -/
theorem reset (n a c : ℕ) :
    Reach machine (counter (List.replicate n false) (3 * a + 1) c)
      (counter (List.replicate a true ++ false :: List.replicate (n + 1) true)
        (3 * c + 2) (2 ^ c - 1)) := by
  have start := outer_empty n (3 * a + 1) c
  rw [show 3 * a + 1 + 3 = 3 * (a + 1) + 1 by ring, ← marks_marks] at start
  have back (L : List Bool) : Reach machine
      ⟨some 2, L, true, marks 1 (false :: false :: marks (3 * c + 3) [])⟩
      ⟨some 2, true :: true :: true :: false :: L, true, marks (3 * c + 2) []⟩ :=
    ⟨6, by simp [step, machine, marks]⟩
  have h := start.trans ((cut (a + 1) _ _).trans ((back _).trans (rebuild c _)))
  rw [gaps_cons, List.replicate_succ, tape] at h
  show Reach machine _ (facing _ _)
  rw [tape_append, tape, ← marks_marks]
  exact h

/-- Remainder zero: the machine halts with a long block of ones. -/
theorem halts (n a c : ℕ) : ∃ d, Reach machine (counter (List.replicate n false) (3 * a) c) d ∧
    d.state = none ∧ c ≤ ones d := by
  have start := outer_empty n (3 * a) c
  rw [show 3 * a + 3 = 3 * (a + 1) by ring] at start
  have stopping (L : List Bool) : Reach machine
      ⟨some 2, L, true, false :: false :: marks (3 * c + 3) []⟩
      ⟨none, true :: true :: true :: false :: L, true, marks (3 * c + 1) []⟩ :=
    ⟨4, by simp [step, machine, marks]⟩
  refine ⟨_, start.trans ((cut (a + 1) _ _).trans (stopping _)), rfl, ?_⟩
  rw [ones, count_marks]
  omega

/-! ### Three epochs -/

theorem tower_succ (h : ℕ) : arrow 2 2 (h + 1) = 2 ^ arrow 2 2 h := by rw [arrow, arrow_one]

theorem tower_pos (h : ℕ) : 0 < arrow 2 2 h := by
  cases h with
  | zero => simp [arrow]
  | succ h => rw [tower_succ]; exact Nat.two_pow_pos _

/-- One application of `c ↦ 2 ^ c - 1` adds a level to a tower below `c`. -/
theorem tower_step {h c : ℕ} (large : arrow 2 2 h + 1 ≤ c) :
    (2 ^ c - 1) % 2 = 1 ∧ arrow 2 2 (h + 1) + 1 ≤ 2 ^ c - 1 := by
  rw [tower_succ]
  have power : 2 ^ (arrow 2 2 h + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) large
  have two : 2 ≤ 2 ^ arrow 2 2 h := Nat.le_self_pow (Nat.ne_of_gt (tower_pos h)) 2
  have even : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [pow_succ] at power
  omega

/-- Counting the outer counter down to zero makes `c` a tower as high as its value. -/
theorem epoch (v : ℕ) : ∀ w p c h, value w = v + 1 → c % 2 = 1 → arrow 2 2 h + 1 ≤ c →
    ∃ p' c', Reach machine (counter w p c) (counter (List.replicate w.length false) p' c') ∧
      p' % 6 = (p + 2 * (v + 1)) % 6 ∧ c' % 2 = 1 ∧
      arrow 2 2 (h + v + 1) + 1 ≤ c' ∧ 3 * arrow 2 2 (h + v) + 4 ≤ p' := by
  induction v with
  | zero =>
    intro w p c h hw odd large
    obtain ⟨k, u, rfl, lower⟩ := borrow w _ hw
    have length : (List.replicate k false ++ true :: u).length =
      (List.replicate k true ++ false :: u).length := by simp
    rw [length, ← eq_zeros _ lower]
    obtain ⟨odd', large'⟩ := tower_step large
    exact ⟨_, _, outer_decrement k p c u, by omega, odd', large', by
      show 3 * arrow 2 2 h + 4 ≤ _; omega⟩
  | succ v ih =>
    intro w p c h hw odd large
    obtain ⟨k, u, rfl, lower⟩ := borrow w _ hw
    have length : (List.replicate k false ++ true :: u).length =
      (List.replicate k true ++ false :: u).length := by simp
    rw [length]
    obtain ⟨odd', large'⟩ := tower_step large
    obtain ⟨p', c', reach, rem, rest⟩ := ih _ (3 * c + (p + 5)) _ (h + 1) lower odd' large'
    rw [show h + 1 + v = h + (v + 1) by omega] at rest
    exact ⟨p', c', (outer_decrement k p c u).trans reach, by omega, rest⟩

/-- The value of the outer counter that a reset writes. -/
theorem value_reset (n a : ℕ) :
    value (List.replicate a true ++ false :: List.replicate (n + 1) true) + 1 =
      2 ^ a * (2 ^ (n + 2) - 1) := by
  have full := value_ones (n + 1) []
  rw [List.append_nil, value, Nat.zero_add, Nat.mul_one] at full
  rw [value_ones, value, Bool.toNat_false, pow_succ 2 (n + 1), ← full]
  congr 1
  omega

theorem two_pow_mod_three (e : ℕ) : 2 ^ e % 3 = e % 2 + 1 := by
  rw [← Nat.div_add_mod e 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h, Nat.add_mod]

theorem config_eq {c d : Config n} (h : c.state = d.state ∧ c.left = d.left ∧ c.scan = d.scan ∧
    c.right = d.right) : c = d := by
  cases c; cases d; simp_all

/-- After 821 steps the outer counter is `100 100 100` and the inner one consists of six ones. -/
theorem launch : Reach machine ⟨some 0, [], false, []⟩ (counter [true, true, true] 20 63) := by
  have first : Reach machine ⟨some 0, [], false, []⟩
      (facing (tape (List.replicate 6 true) (marks 2 (false :: true :: false :: false :: true ::
        tape [true, true, true] stop))) (tail 0)) :=
    ⟨821, by rw [← run_eq_iterate]; exact config_eq (by decide +kernel)⟩
  exact first.trans (countdown _ _ 0)

/-- The machine halts on the blank tape with more than `2↑↑↑5 = 2↑↑(2↑↑65536)` ones. -/
theorem score_large : arrow 2 3 5 < score machine 0 := by
  have mono := (binaryArrow_strict 2).monotone
  have low {h c : ℕ} (large : arrow 2 2 h + 1 ≤ c) : arrow 2 2 0 + 1 ≤ 2 ^ c - 1 := by
    have : 2 ^ 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by have := tower_pos h; omega)
    simp only [arrow]
    omega
  have four : arrow 2 2 4 = 65536 := by simp [arrow]
  -- First epoch: the outer counter starts at seven.
  obtain ⟨p₁, c₁, reach₁, rem₁, odd₁, large₁, long₁⟩ := epoch 6 [true, true, true] 20 63 3 rfl
    (by decide) (by simp [arrow])
  obtain ⟨a₁, rfl⟩ : ∃ a, p₁ = 3 * a + 1 := ⟨p₁ / 3, by omega⟩
  have high₁ : 65537 ≤ a₁ := by
    have := mono (show 4 ≤ 3 + 6 by decide)
    omega
  have next₁ := reset 3 a₁ c₁
  -- Second epoch: `a₁` is odd, so the counter starts at a number that is `1` modulo three.
  have value₂ := value_reset 3 a₁
  have length₂ : (List.replicate a₁ true ++ false :: List.replicate (3 + 1) true).length =
    a₁ + 5 := by simp
  generalize List.replicate a₁ true ++ false :: List.replicate (3 + 1) true = w₂ at *
  rw [show 2 ^ (3 + 2) - 1 = 31 by decide] at value₂
  have big₂ : a₁ < 2 ^ a₁ := Nat.lt_two_pow_self
  have mod₂ := two_pow_mod_three a₁
  obtain ⟨v₂, hv₂⟩ : ∃ v, value w₂ = v + 1 := ⟨value w₂ - 1, by omega⟩
  obtain ⟨p₂, c₂, reach₂, rem₂, odd₂, large₂, long₂⟩ :=
    epoch v₂ w₂ (3 * c₁ + 2) _ 0 hv₂ (tower_step large₁).1 (low large₁)
  obtain ⟨a₂, rfl⟩ : ∃ a, p₂ = 3 * a + 1 := ⟨p₂ / 3, by omega⟩
  have high₂ : arrow 2 2 65536 + 1 ≤ a₂ := by
    have := mono (show 65536 ≤ 0 + v₂ by omega)
    omega
  rw [length₂] at reach₂
  have next₂ := reset (a₁ + 5) a₂ c₂
  -- Third epoch: `2 ^ (a₁ + 7) - 1` is a multiple of three, so the counter starts at `2` modulo three.
  have value₃ := value_reset (a₁ + 5) a₂
  generalize List.replicate a₂ true ++ false :: List.replicate (a₁ + 5 + 1) true = w₃ at *
  have big₃ : a₂ < 2 ^ a₂ := Nat.lt_two_pow_self
  have mod₃ : (2 ^ (a₁ + 5 + 2) - 1) % 3 = 0 := by
    have := two_pow_mod_three (a₁ + 5 + 2)
    omega
  have some₃ : 1 ≤ 2 ^ (a₁ + 5 + 2) - 1 := by
    have : 2 ^ 1 ≤ 2 ^ (a₁ + 5 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have rem₃ : (value w₃ + 1) % 3 = 0 := by rw [value₃, Nat.mul_mod, mod₃, Nat.mul_zero, Nat.zero_mod]
  have tall₃ : 2 ^ a₂ ≤ value w₃ + 1 := value₃ ▸ Nat.le_mul_of_pos_right _ some₃
  obtain ⟨v₃, hv₃⟩ : ∃ v, value w₃ = v + 1 := ⟨value w₃ - 1, by omega⟩
  obtain ⟨p₃, c₃, reach₃, rem₃', -, large₃, -⟩ :=
    epoch v₃ w₃ (3 * c₂ + 2) _ 0 hv₃ (tower_step large₂).1 (low large₂)
  obtain ⟨a₃, rfl⟩ : ∃ a, p₃ = 3 * a := ⟨p₃ / 3, by omega⟩
  obtain ⟨d, reach, stopped, count⟩ := halts w₃.length a₃ c₃
  rw [score_eq_of_reach (launch.trans (reach₁.trans (next₁.trans (reach₂.trans (next₂.trans
    (reach₃.trans reach)))))) stopped]
  have height : arrow 2 3 5 = arrow 2 2 (arrow 2 2 65536) := by
    rw [arrow, arrow, show arrow 2 3 3 = arrow 2 2 4 by simp [arrow], four]
  have := mono (show arrow 2 2 65536 ≤ 0 + v₃ + 1 by omega)
  rw [height]
  omega

end Googology.Beaver.Champion
