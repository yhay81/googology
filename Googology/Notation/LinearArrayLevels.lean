import Googology.Notation.ArrowBases
import Googology.Notation.Goodstein
import Googology.Notation.LinearArrayOrder

/-!
# Four-entry arrays above the levels below ω²

Both notations iterate. Raising the third entry of an array iterates the row before it, and one
more level of the hierarchy iterates the level before it. Raising the fourth entry puts the value
into the third entry, as a limit level puts its argument into the level. So the row with third
entry c + 1 and fourth entry q + 1 belongs to level ω·q + c. The array starts each iteration at its
base and the hierarchy at the argument. A prime that is twice as large makes up for that.
-/

namespace Googology.LinearArrayLevels

open ArrowBases LinearArray.Order

private theorem run_mono (cs : List ℕ) {b d : ℕ} (hb : 1 ≤ b) (h : b ≤ d) :
    run 10 cs b ≤ run 10 cs d :=
  run_controls_le (by decide) hb h (controls_le_refl cs)

private theorem run_first_mono {c d : ℕ} (h : c ≤ d) (q : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    run 10 [c, q] b ≤ run 10 [d, q] b :=
  run_controls_le (by decide) hb le_rfl (.cons h (controls_le_refl [q]))

private theorem ten_pow_le_run (cs : List ℕ) {b : ℕ} (hb : 1 ≤ b) : 10 ^ b ≤ run 10 cs b := by
  rw [← run_zeros 10 cs.length b]
  exact run_controls_le (by decide) hb le_rfl (zeros_le cs)

/-- The first control alone is the number of arrows between two tens. -/
private theorem add_ten_le_run (c q : ℕ) : c + 10 ≤ run 10 [c, q] 10 := by
  have h1 := add_nine_le_threes (c + 1)
  have h2 : arrow3 (c + 1) 3 ≤ arrow 10 (c + 1) 10 :=
    (arrow_base_mono (by decide) (by decide) _ _).trans
      ((arrow_strict (by decide) _).monotone (by decide))
  have h3 : run 10 [c, 0] 10 = arrow 10 (c + 1) 10 := by
    rw [show [c, 0] = [c] ++ List.replicate 1 0 from rfl, run_append_zeros]
    exact LinearArray.three_entries 10 10 c
  have h4 : run 10 [c, 0] 10 ≤ run 10 [c, q] 10 :=
    run_controls_le (by decide) (by decide) le_rfl (.cons le_rfl (.cons (Nat.zero_le q) .nil))
  change c + 1 + 9 ≤ arrow3 (c + 1) 3 at h1
  omega

/-- The array stays ahead of `f`, also when both the argument and the value are doubled. -/
private def Ahead (cs : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ y, 1 ≤ y → 2 * f y + 1 ≤ run 10 cs (2 * y + 1)

/-- The prime 2y + 1 stands for 2y iterations. The first half of them passes the start 2y + 1. -/
private theorem Ahead.iterate {c q : ℕ} {f : ℕ → ℕ} (h : Ahead [c, q] f) (hf : ∀ y, y ≤ f y) :
    Ahead [c + 1, q] (fun y => f^[y] y) := by
  intro y hy
  have unfold_run (m : ℕ) : run 10 [c + 1, q] (m + 1) = (run 10 [c, q])^[m] 10 :=
    run_pivot 10 0 c m [q]
  have start : 2 * y + 1 ≤ (run 10 [c, q])^[y] 10 := by
    have h1 := ten_pow_le_run [c + 1, q] (Nat.succ_pos y)
    have h2 := Nat.lt_two_pow_self (n := y)
    have h3 : 2 ^ y ≤ 10 ^ y := Nat.pow_le_pow_left (by decide) y
    rw [Nat.succ_eq_add_one, unfold_run, pow_succ] at h1
    omega
  have lead (m : ℕ) : 2 * f^[m] y + 1 ≤ (run 10 [c, q])^[m + y] 10 := by
    induction m with
    | zero => simpa using start
    | succ m ih =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (h _ (hy.trans (Function.id_le_iterate_of_id_le hf m y))).trans
        (run_mono _ (by omega) ih)
  rw [two_mul y, unfold_run]
  exact lead y

private theorem Ahead.rise {q : ℕ} {f : ℕ → ℕ} (h : Ahead [0, q] f) (hf : ∀ y, y ≤ f y) :
    ∀ c, Ahead [c, q] (Wainer.rise f c)
  | 0 => h
  | c + 1 => (Ahead.rise h hf c).iterate (Wainer.le_rise hf c)

private theorem ahead_block : ∀ q, Ahead [0, q] (Wainer.block q)
  | 0 => by
    intro y _
    have h1 := ten_pow_le_run [0, 0] (Nat.succ_pos (2 * y))
    have h2 := Nat.lt_two_pow_self (n := 2 * y)
    have h3 : 2 ^ (2 * y) ≤ 10 ^ (2 * y) := Nat.pow_le_pow_left (by decide) _
    rw [Nat.succ_eq_add_one, pow_succ] at h1
    change 2 * (y + 1) + 1 ≤ _
    omega
  | q + 1 => by
    intro y hy
    -- The value for the prime 2y is above 2y + 1 and goes into the third entry.
    have h1 := ten_pow_le_run [0, q + 1] (by omega : 1 ≤ 2 * y)
    have h2 : 2 * y + 2 ≤ 10 ^ (2 * y) := by
      have := Nat.lt_two_pow_self (n := 2 * y)
      have : 5 ^ 1 ≤ 5 ^ (2 * y) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 10 = 2 * 5 from rfl, mul_pow]
      nlinarith
    have next : run 10 [0, q + 1] (2 * y + 1) = run 10 [run 10 [0, q + 1] (2 * y) - 1, q] 10 :=
      run_pivot_succ 10 1 q [] (by omega)
    -- One level is enough to change the prime from ten to 2y + 1.
    have prime : 2 * y + 1 ≤ run 10 [2 * y, q] 10 := by
      have := add_ten_le_run (2 * y) q
      omega
    have big : run 10 [2 * y, q] (2 * y + 1) ≤ run 10 [2 * y + 1, q] 10 := by
      have h : run 10 [2 * y + 1, q] (1 + 1 + 1) = run 10 [2 * y, q] (run 10 [2 * y, q] 10) :=
        run_pivot 10 0 (2 * y) 2 [q]
      exact (run_mono _ (by omega) prime).trans
        (h.symm.le.trans (run_mono _ (by decide) (by decide)))
    calc 2 * Wainer.block (q + 1) y + 1
        ≤ run 10 [y, q] (2 * y + 1) := (ahead_block q).rise (Wainer.le_block q) y y hy
      _ ≤ run 10 [2 * y, q] (2 * y + 1) := run_first_mono (by omega) q (by omega)
      _ ≤ run 10 [2 * y + 1, q] 10 := big
      _ ≤ run 10 [run 10 [0, q + 1] (2 * y) - 1, q] 10 :=
        run_first_mono (by omega) q (by decide)
      _ = run 10 [0, q + 1] (2 * y + 1) := next.symm

/-- Level ω·q + c at y, against the array with third entry c + 1 and fourth entry q + 1. -/
theorem rise_block_lt_array (q c : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    Wainer.rise (Wainer.block q) c y < LinearArray.value 10 (2 * y + 1) [c + 1, q + 1] := by
  have h : 2 * Wainer.rise (Wainer.block q) c y + 1 ≤ run 10 [c, q] (2 * y + 1) :=
    (ahead_block q).rise (Wainer.le_block q) c y hy
  change _ < run 10 [c, q] (2 * y + 1)
  omega

end Googology.LinearArrayLevels
