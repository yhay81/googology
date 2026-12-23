import Googology.Notation.CounterBounds
import Googology.Notation.DiagonalScale

/-!
# The Ackermann–Péter diagonal between its neighbours

A(n, n) + 3 is 2 ↑ⁿ⁻² (n + 3). One more unit of n is one more arrow, and that is more than level ω
gains over A(n, n) by its larger starting point.
-/

namespace Googology.AckermannLevels

open ArrowBases DiagonalScale

private theorem four_mul_rise_le {r c n : ℕ} (hn : 1 ≤ n) (h : 4 * n ≤ arrow 2 (r + 3) c) :
    4 * Wainer.rise Nat.succ (r + 4) n ≤ arrow 2 (r + 3) (n + c) := by
  have iter (m : ℕ) : 4 * (Wainer.rise Nat.succ (r + 3))^[m] n ≤ arrow 2 (r + 3) (m + c) := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [Function.iterate_succ_apply', Nat.add_right_comm, arrow_succ_succ]
      have pos : n ≤ (Wainer.rise Nat.succ (r + 3))^[m] n :=
        Function.id_le_iterate_of_id_le (Wainer.le_rise Nat.le_succ (r + 3)) m n
      generalize (Wainer.rise Nat.succ (r + 3))^[m] n = x at *
      have h1 : 2 * Wainer.rise Nat.succ (r + 3) x ≤ arrow3 (r + 2) (x + x) :=
        two_mul_rise_le (r + 2) x
      have h2 := two_mul_arrow3_succ_le r (x + x)
      have h3 := (binaryArrow_strict (r + 2)).monotone
        (by omega : x + x + 2 ≤ arrow 2 (r + 3) (m + c))
      change _ ≤ arrow 2 (r + 2) (arrow 2 (r + 3) (m + c))
      omega
  exact iter n

private theorem four_mul_add_le (r : ℕ) : 4 * (r + 4) ≤ arrow 2 (r + 3) 4 := by
  have h1 := CounterBounds.add_eight_le_arrow_four (r + 2)
  have h2 : 2 * arrow 2 (r + 2) 4 ≤ arrow 2 (r + 2) (arrow 2 (r + 2) 4) := by
    have h := binaryArrow_rank_mono (arrow 2 (r + 2) 4) (Nat.zero_le (r + 2))
    dsimp only at h
    rwa [arrow.eq_1] at h
  rw [arrow_succ_succ 2 (r + 2) 3, CounterBounds.arrow_succ_three]
  omega

/-- Level ω at n costs at most four units of the right argument of 2 ↑ⁿ⁻¹. -/
theorem block_le_ack {n : ℕ} (hn : 4 ≤ n) : Wainer.block 1 n ≤ ack (n + 1) (n + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 4 * Wainer.block 1 (r + 4) ≤ arrow 2 (r + 3) (r + 4 + 4) :=
    four_mul_rise_le (by omega) (four_mul_add_le r)
  have h2 : ack (r + 5) (r + 5) + 3 = arrow 2 (r + 3) (r + 4 + 4) := ack_add_three (r + 3) (r + 5)
  have h3 := Wainer.le_block 1 (r + 4)
  change _ ≤ ack (r + 5) (r + 5)
  omega

/-- 2 ↑ⁿ 3 is 2 ↑ⁿ⁻² (2 ↑ⁿ⁻² 4), and A(n, n) uses n + 3 in place of the inner arrows. -/
theorem ack_add_four_le {n : ℕ} (hn : 3 ≤ n) : ack n n + 4 ≤ arrow 2 n 3 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : ack (r + 3) (r + 3) + 3 = arrow 2 (r + 1) (r + 6) := ack_add_three (r + 1) (r + 3)
  have h2 := CounterBounds.add_eight_le_arrow_four (r + 1)
  have h3 := binaryArrow_strict (r + 1) (by omega : r + 6 < arrow 2 (r + 1) 4)
  rw [CounterBounds.arrow_succ_three (r + 2), arrow_succ_succ 2 (r + 1) 3,
    CounterBounds.arrow_succ_three]
  omega

end Googology.AckermannLevels
