import Googology.Notation.ArrowIterates
import Googology.Notation.GoodsteinDigits

/-!
# The exact length of the Goodstein sequence of 4

In the bookkeeping of `GoodsteinDigits`, where `s` is the next base, removing one square of the base
turns `s` into `2 ^ s * s`. The sequence of 4 reaches one square at the next base `3 * 2 ^ 27`. It
ends when the last digit is gone, and the step counter is three less than the next base. So the
length is `3 * 2 ^ 402653211 - 3`.
-/

namespace Googology.GoodsteinLength

open ArrowBases GoodsteinDigits Goodstein

/-! ## The last step -/

/-- From the last digit on, the sequence loses one unit at each step. -/
private theorem length_of_units {n : ℕ} : ∀ {d s : ℕ}, Reaches n s 0 0 0 (d + 1) → 5 ≤ s →
    d + 1 < s - 1 → (firstWitness fun t => term n t = 0) = ((s + d + 1 - 3 : ℕ) : ℕ∞)
  | 0, s, h, hs, hd => by
    have h' : Reaches n (s + 1) 0 0 0 0 := h.next hs (by omega) (by omega) (by omega) hd rfl
    refine le_antisymm h'.firstWitness_le ?_
    have := Order.add_one_le_of_lt (h.lt_firstWitness (by omega))
    rw [show s + 0 + 1 - 3 = s - 3 + 1 by omega]
    exact_mod_cast this
  | d + 1, s, h, hs, hd => by
    have h' : Reaches n (s + 1) 0 0 0 (d + 1) :=
      h.next hs (by omega) (by omega) (by omega) hd (by simp only [digits]; omega)
    rw [length_of_units h' (by omega) (by omega), show s + 1 + d + 1 = s + (d + 1) + 1 by omega]

/-- If only one square is left at the next base `s`, the sequence ends at the next base `f₂ s`. -/
private theorem length_of_square {n s : ℕ} (h : Reaches n s 0 1 0 0) (hs : 5 ≤ s) :
    (firstWitness fun t => term n t = 0) = ((Wainer.rise Nat.succ 2 s - 3 : ℕ) : ℕ∞) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have h1 := h.borrow hs (by omega) (by omega)
  rw [show r + 2 - 1 = 1 + r by omega] at h1
  have h2 := h1.doubles (by omega) (by omega) (by omega) (by omega)
  have hx : 5 ≤ 2 * (r + 2) * 2 ^ r :=
    (by omega : 5 ≤ 2 * (r + 2)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))
  have hrise : Wainer.rise Nat.succ 2 (r + 2) = 2 * (2 * (r + 2) * 2 ^ r) := by
    rw [rise_two]
    ring
  rw [hrise]
  generalize 2 * (r + 2) * 2 ^ r = x at h2 hx
  obtain ⟨d, rfl⟩ : ∃ d, x = d + 2 := ⟨x - 2, by omega⟩
  have h3 : Reaches n (d + 2 + 1) 0 0 0 (d + 1) :=
    h2.next hx (by omega) (by omega) (by omega) (by omega) (by simp only [digits, pow_one]; omega)
  rw [length_of_units h3 (by omega) (by omega), show d + 2 + 1 + d + 1 = 2 * (d + 2) by omega]

/-- The sequence of 4 takes `3 * 2 ^ 402653211 - 3` steps. -/
theorem length_four :
    (firstWitness fun t => term 4 t = 0) = ((3 * 2 ^ 402653211 - 3 : ℕ) : ℕ∞) := by
  -- The next base `3 * 2 ^ 27` stays a variable, so that Lean never evaluates a power of it.
  have shape {s e : ℕ} (h : Reaches 4 s 0 1 0 0) (hs : 5 ≤ s) (hs' : s = 3 * 2 ^ 27)
      (he : e = s + 27) : (firstWitness fun t => term 4 t = 0) = ((3 * 2 ^ e - 3 : ℕ) : ℕ∞) := by
    rw [length_of_square h hs, rise_two, he, pow_add, Nat.mul_left_comm, ← hs']
  exact shape four_one_square (by decide) (by decide) (by decide)

end Googology.GoodsteinLength
