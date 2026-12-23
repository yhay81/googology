import Googology.Notation.GoodsteinLevels
import Googology.Notation.TupleWord
import Googology.Catalog.FriedmanBounds
import Googology.Catalog.Goodstein

/-!
# Lower bounds for the fast functions

Edges that place a combinatorial function above a level of the Löb–Wainer hierarchy, or above
another function that is already on the scale.
-/

namespace Googology

/-- 16 is 2 ^ (2 ^ 2), and the exponent of its leading power is at least the square of the base from
the second term on. So the sequence passes level ω·b for its base b, and by then the base is above
the start. Below 16 the leading exponent stays below twice the base, and the sequence does not pass
level ω·2, so 16 should be the least threshold. That half is not proved here. -/
@[googol_edge] theorem wainerOmegaSquared_le_goodstein :
    Fn.LeFrom 16 wainerOmegaSquared goodstein := fun _ hn =>
  GoodsteinLevels.le_firstWitness fun _ zero =>
    Nat.cast_le.mpr (GoodsteinLevels.block_le_of_term_eq_zero hn zero)

/-- A larger start stays at least as large at every step. -/
@[googol_edge] theorem goodstein_monotone : Monotone goodstein := fun _ _ h =>
  GoodsteinLevels.le_firstWitness fun t zero =>
    firstWitness_le (Nat.le_zero.mp ((GoodsteinLevels.term_mono h t).trans_eq zero))

/-- With two letters, runs of one letter can separate coded tuples. The code for k coordinates
needs a start at position 8k + 9 or later, and m(8k + 9) restricts the word only from there on.
Together with friedmanM ≤ friedmanN this puts both word problems above the Ackermann functions. -/
@[googol_edge] theorem friedmanVector_le_friedmanM :
    Fn.LeAffine 0 8 9 friedmanVector friedmanM := by
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact zero_le
  rw [friedmanVector, ite_eq_right hk.ne', friedmanM, ite_eq_right (by omega)]
  apply supOf_le
  rintro m ⟨u, bound, bad⟩
  obtain ⟨l, hl, word⟩ := TupleWord.exists_word hk u bound bad
  exact (Nat.cast_le.mpr hl).trans (le_supOf word)

end Googology
