import Googology.Catalog.Goodstein
import Googology.Catalog.TreeIterations
import Googology.Notation.GoodsteinLength

/-!
# The Goodstein sequences of 4 and 5 on the scale of numbers

The sequence of 4 takes `3 · 2^402653211 − 3` steps, far fewer than a googolplex. The sequence of 5
is already of the size of a pentation.
-/

namespace Googology

/-- The sequence of 4 takes 3 · 2^402653211 − 3 steps, and the graph sequence has 2^(3·2^95) − 9
members. -/
@[googol_edge] theorem goodstein_four_lt_subcubicSequenceBound :
    goodstein 4 < subcubicSequenceBound := by
  have compare {m n : ℕ} (hm : 1 ≤ m) (h : m + 3 ≤ n) : 3 * 2 ^ m - 3 < 2 ^ n - 9 := by
    have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have h2 : 2 ^ (m + 3) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
    rw [pow_add] at h2
    omega
  exact GoodsteinLength.length_four.trans_lt (Nat.cast_lt.mpr (compare (by decide) (by decide)))

end Googology
