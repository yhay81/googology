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

private theorem lt_iterate_succ {f : ℕ → ℕ} (hf : ∀ x, 1 ≤ x → x < f x) :
    ∀ k n, 1 ≤ n → n < f^[k + 1] n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simpa using hf n hn
  | succ k ih =>
    intro n hn
    have h1 : n < f^[k + 1] n := ih n hn
    rw [Function.iterate_succ_apply']
    exact h1.trans (hf _ (hn.trans h1.le))

/-- A function that strictly increases every argument has strictly increasing iterates. -/
theorem iterate_lt_iterate_succ {f : ℕ → ℕ} (hf : ∀ x, x < f x) (k n : ℕ) :
    f^[k] n < f^[k.succ] n := by
  induction k with
  | zero =>
    show n < f n
    exact hf n
  | succ k _ =>
    have h : f^[k.succ.succ] n = f (f^[k.succ] n) := Function.iterate_succ_apply' f k.succ n
    rw [h]
    exact hf _

/-- The iterates of a strictly expanding function strictly increase with the exponent. -/
theorem iterate_lt_iterate_of_lt {f : ℕ → ℕ} (hf : ∀ x, x < f x) :
    ∀ {k l : ℕ}, k < l → ∀ n, f^[k] n < f^[l] n := by
  intro k l
  induction l generalizing k with
  | zero =>
    intro hkl n
    omega
  | succ l ih =>
    intro hkl n
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkl) with h | h
    · rw [h]
      exact iterate_lt_iterate_succ hf l n
    · exact (ih h n).trans (iterate_lt_iterate_succ hf l n)

/-- One `rise` step is exactly the corresponding iterate of the base function. -/
theorem rise_one (f : ℕ → ℕ) (n : ℕ) : rise f 1 n = f^[n] n := rfl

/-- A function that strictly increases every positive argument stays strictly increasing after
any number of `rise` steps, as long as the argument is positive. -/
theorem lt_rise {f : ℕ → ℕ} (hf : ∀ x, 1 ≤ x → x < f x) : ∀ r n, 1 ≤ n → n < rise f r n := by
  intro r
  induction r with
  | zero =>
    intro n hn
    exact hf n hn
  | succ r ih =>
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact lt_iterate_succ ih k (k + 1) (by omega)

theorem le_block (q n : ℕ) : n ≤ block q n := by
  induction q generalizing n with
  | zero => exact Nat.le_succ n
  | succ q ih => exact le_rise ih n n

/-- The first block strictly increases every argument, including zero. -/
theorem lt_block_one (n : ℕ) : n < block 1 n := by
  cases n with
  | zero => decide
  | succ k =>
    exact lt_rise (f := block 0) (fun x _ => Nat.lt_succ_self x) (k + 1) (k + 1) (by omega)

theorem le_first_successor (n : ℕ) (hn : 1 ≤ n) : block 1 n ≤ rise (block 1) 1 n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change block 1 (k + 1) ≤ (block 1)^[k + 1] (k + 1)
  rw [Function.iterate_succ_apply]
  exact le_iterate (le_block 1) _ _

end Googology.Wainer
