import Googology.Notation.GoodsteinLevels

/-!
# Goodstein sequences outlast controlled descents

Let an expression be built from natural numbers, sums and powers of a variable `N`, such as
`N ^ (N ^ 2 + 1) + 5`. Read it in base `b` and change the base of the number to `c`. The result is
at least the value of the expression at `N = c` (`Grows`). They are equal if the expression is in
normal form. If not, the sum has carries at `N = b`, and a carry turns `b` copies of a power into
the next power, which only helps the larger base.

So the expressions need no normal form. If one of them is above a second one at `N = b + 1`, then a
Goodstein step from base `b` leads from the first to a number that is still at least the second one
(`lasts_descend`). A Goodstein sequence therefore lasts at least as long as any descent of such
expressions in which the variable grows by one at each step.
-/

namespace Googology.GoodsteinRun

open Goodstein GoodsteinLevels

/-- A power added to a number adds at least its own base change, even if there are carries. -/
theorem pow_add_le_rebase {b c : ℕ} (hb : 2 ≤ b) (hc : b ≤ c) (k m : ℕ) :
    c ^ rebase b c k hb + rebase b c m hb ≤ rebase b c (b ^ k + m) hb := by
  -- One more copy of the leading power, which can be the last one before a carry.
  have lead {l d r : ℕ} (hd : d < b) (hr : r < b ^ l) :
      (d + 1) * c ^ rebase b c l hb + rebase b c r hb ≤
        rebase b c ((d + 1) * b ^ l + r) hb := by
    rcases Nat.lt_or_ge (d + 1) b with small | full
    · exact (rebase_lead hb small hr).ge
    · obtain rfl : d + 1 = b := by omega
      have next : rebase (d + 1) c l hb + 1 ≤ rebase (d + 1) c (l + 1) hb :=
        rebase_strict hb hc (Nat.lt_succ_self l)
      have carry := rebase_lead (c := c) (k := l + 1) (d := 1) hb (by omega)
        (hr.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self l)))
      rw [Nat.one_mul, Nat.one_mul, pow_succ'] at carry
      rw [carry]
      refine Nat.add_le_add_right ((Nat.mul_le_mul_right _ hc).trans ?_) _
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) next
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m (b ^ k) with low | high
  · simpa using (rebase_lead (c := c) (d := 1) hb (by omega) low).ge
  have pos (j : ℕ) : 0 < b ^ j := Nat.pow_pos (by omega)
  obtain ⟨l, hl, hl'⟩ : ∃ l, b ^ l ≤ m ∧ m < b ^ (l + 1) :=
    ⟨Nat.log b m, Nat.pow_log_le_self b (by have := pos k; omega),
      Nat.lt_pow_succ_log_self (by omega) m⟩
  have hkl : k ≤ l := by
    by_contra! h
    exact absurd (hl'.trans_le (Nat.pow_le_pow_right (by omega) h)) (by omega)
  obtain ⟨d, r, hd, hr, rfl⟩ : ∃ d r, d < b ∧ r < b ^ l ∧ m = d * b ^ l + r :=
    ⟨m / b ^ l, m % b ^ l, (Nat.div_lt_iff_lt_mul (pos l)).mpr (by rwa [← pow_succ']),
      Nat.mod_lt _ (pos l), (Nat.div_add_mod' _ _).symm⟩
  rw [rebase_lead hb hd hr]
  rcases hkl.eq_or_lt with rfl | hkl
  · have := lead hd hr
    rw [Nat.succ_mul, Nat.succ_mul] at this
    rw [show b ^ k + (d * b ^ k + r) = d * b ^ k + b ^ k + r by omega]
    omega
  have rest := ih r (by omega)
  rw [show b ^ k + (d * b ^ l + r) = d * b ^ l + (b ^ k + r) by omega]
  rcases Nat.lt_or_ge (b ^ k + r) (b ^ l) with low | high
  · rw [rebase_lead hb hd low]
    omega
  · obtain ⟨r', h'⟩ := Nat.exists_eq_add_of_le high
    have := Nat.pow_lt_pow_right (by omega : 1 < b) hkl
    have one := rebase_lead (c := c) (k := l) (d := 1) (r := r') hb (by omega) (by omega)
    have := lead (l := l) hd (by omega : r' < b ^ l)
    rw [Nat.succ_mul, Nat.succ_mul] at this
    rw [Nat.one_mul, Nat.one_mul] at one
    rw [h', one] at rest
    rw [h', show d * b ^ l + (b ^ l + r') = d * b ^ l + b ^ l + r' by omega]
    omega

/-- The value of `f` in a larger base is at most the base change of its value in the smaller one. -/
def Grows (f : ℕ → ℕ) : Prop := ∀ b c (hb : 2 ≤ b), b ≤ c → f c ≤ rebase b c (f b) hb

theorem Grows.const (n : ℕ) : Grows fun _ => n :=
  fun _ _ hb hc => (rebase_strict hb hc).le_apply

theorem Grows.pow_add {e f : ℕ → ℕ} (he : Grows e) (hf : Grows f) :
    Grows fun N => N ^ e N + f N := fun b c hb hc =>
  (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (he b c hb hc)) (hf b c hb hc)).trans
    (pow_add_le_rebase hb hc _ _)

/-- One step of a descent, paid for by one Goodstein step. -/
theorem lasts_descend {f : ℕ → ℕ} (hf : Grows f) {b v B : ℕ} (hb : 2 ≤ b) (h : v < f (b + 1))
    (next : Lasts (b + 1) v B) : Lasts b (f b) B := by
  have le := hf b (b + 1) hb (Nat.le_add_right _ 1)
  refine .step hb (Nat.pos_of_ne_zero fun zero => ?_) (next.mono (by omega) le_rfl)
  rw [zero, rebase_zero] at le
  omega

end Googology.GoodsteinRun
