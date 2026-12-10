import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Iterate

/-! # Hereditary base change and the finite blocks of the Löb–Wainer hierarchy -/

namespace Googology.Goodstein

/-- Change the base in a hereditary normal form. If n = d·b^k + r with k maximal,
the digit d stays constant, while both k and r undergo hereditary base change. -/
def rebase (b c n : ℕ) (hb : 2 ≤ b) : ℕ :=
  if _hn : n = 0 then 0 else
    let k := Nat.log b n
    let power := b ^ k
    n / power * c ^ rebase b c k hb + rebase b c (n % power) hb
termination_by n
decreasing_by
  · exact Nat.log_lt_self _ _hn
  · exact (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ _hn)

/-- At step t the base is t + 2. Natural subtraction keeps zero fixed. -/
def term (start : ℕ) : ℕ → ℕ
  | 0 => start
  | t + 1 => rebase (t + 2) (t + 3) (term start t) (by omega) - 1

end Googology.Goodstein

namespace Googology.Wainer

/-- r successor levels above a given function, with n iterations at argument n. -/
def rise (base : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => base
  | r + 1 => fun n => (rise base r)^[n] n

/-- Level ω·q. The fundamental sequence for ω·(q+1) has nth term ω·q+n. -/
def block : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | q + 1 => fun n => rise (block q) n n

private theorem le_iterate {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) (k n : ℕ) : n ≤ f^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

theorem le_rise {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) (r n : ℕ) : n ≤ rise f r n := by
  induction r generalizing n with
  | zero => exact hf n
  | succ r ih => exact le_iterate ih n n

theorem le_block (q n : ℕ) : n ≤ block q n := by
  induction q generalizing n with
  | zero => exact Nat.le_succ n
  | succ q ih => exact le_rise ih n n

theorem le_first_successor (n : ℕ) (hn : 1 ≤ n) : block 1 n ≤ rise (block 1) 1 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change block 1 (k + 1) ≤ (block 1)^[k + 1] (k + 1)
  rw [Function.iterate_succ_apply]
  exact le_iterate (le_block 1) _ _

theorem block_one (n : ℕ) : block 1 n = rise Nat.succ n n := by
  simp only [block]

/-- One successor level is n iterations of the previous level, evaluated at n. -/
theorem rise_succ_apply (f : ℕ → ℕ) (r n : ℕ) : rise f (r + 1) n = (rise f r)^[n] n := rfl

theorem rise_one (n : ℕ) : rise Nat.succ 1 n = 2 * n := by
  have iterate_succ_add : ∀ k m : ℕ, Nat.succ^[k] m = m + k := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', ih]
      omega
  have h0 : rise Nat.succ 0 = Nat.succ := by
    funext x
    simp [rise]
  simp only [rise, iterate_succ_add, Nat.two_mul]

theorem iterate_double (k m : ℕ) : (fun x : ℕ => 2 * x)^[k] m = 2 ^ k * m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]

theorem rise_two (n : ℕ) : rise Nat.succ 2 n = n * 2 ^ n := by
  have hfun : rise Nat.succ 1 = fun x => 2 * x := funext rise_one
  change (rise Nat.succ 1)^[n] n = n * 2 ^ n
  rw [hfun, iterate_double, Nat.mul_comm]

theorem rise_two_ge (n : ℕ) : n ≤ rise Nat.succ 2 n :=
  le_rise (fun x => Nat.le_succ x) 2 n

theorem rise_two_succ_le (n : ℕ) (hn : 1 ≤ n) : n + 1 ≤ rise Nat.succ 2 n := by
  rw [rise_two]
  have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have htwo : (2 : ℕ) ≤ 2 ^ n := by simpa using hpow
  calc
    n + 1 ≤ n + n := by omega
    _ = 2 * n := by rw [Nat.two_mul]
    _ ≤ 2 ^ n * n := Nat.mul_le_mul_right n htwo
    _ = n * 2 ^ n := by ac_rfl

theorem iterate_one (f : ℕ → ℕ) (n : ℕ) : f^[1] n = f n := by
  simp

theorem rise_iter_step (k n : ℕ) :
    (rise Nat.succ 2)^[k] n ≤ (rise Nat.succ 2)^[k + 1] n := by
  rw [show k + 1 = k.succ from rfl, Function.iterate_succ_apply']
  exact le_trans (Nat.le_of_eq rfl) (by
    have hbase : (rise Nat.succ 2)^[k] n ≤ rise Nat.succ 2 ((rise Nat.succ 2)^[k] n) :=
      rise_two_ge _
    exact hbase)

theorem rise_iter_ge (k n : ℕ) : n ≤ (rise Nat.succ 2)^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact le_trans ih (by
      simpa [Function.iterate_succ_apply'] using rise_two_ge ((rise Nat.succ 2)^[k] n))

theorem four_le_f2_cube : (4 : ℕ) ≤ (rise Nat.succ 2)^[3] 3 := by
  have h4 : 4 ≤ rise Nat.succ 2 3 := by rw [rise_two]; decide
  have hstep1 := rise_iter_step 1 3
  have hstep2 := rise_iter_step 2 3
  have hone : rise Nat.succ 2 3 = (rise Nat.succ 2)^[1] 3 := (iterate_one (rise Nat.succ 2) 3).symm
  exact h4.trans <| (le_of_eq hone).trans <| hstep1.trans hstep2

theorem rise_nat_succ_three :
    rise Nat.succ (2 + 1) 3 = (rise Nat.succ 2)^[3] 3 :=
  rise_succ_apply Nat.succ 2 3

theorem block_one_three : block 1 3 = (rise Nat.succ 2)^[3] 3 :=
  (block_one 3).trans <|
    (congrArg (fun n => rise Nat.succ n 3) (by decide : (3 : ℕ) = 2 + 1)).trans
      rise_nat_succ_three

end Googology.Wainer
