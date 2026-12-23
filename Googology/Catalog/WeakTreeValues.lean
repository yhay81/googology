import Googology.Catalog.Arrow
import Googology.Catalog.WeakTree
import Googology.Notation.WeakTreeBound

/-!
# An upper bound for a value of the weak tree function
-/

namespace Googology

open ArrowBases

/-- After at most three trees, the ones that are left have at most three parameters, and the sequence
is over by the time finish 3 8. That is eight iterations of a function, and each of them is worth at
most one more three in the tower. -/
@[googol_edge] theorem weakTree_three_lt : weakTree 3 < tetr3 10 := by
  have le : weakTree 3 ≤ ((arrow3 2 10 - 1 : ℕ) : ℕ∞) := by
    apply supOf_le
    rintro m ⟨T, bound, bad⟩
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt
      (TreeBounds.length_lt T (fun i => (bound i).trans (by omega)) bad))
  exact le.trans_lt (Nat.cast_lt.mpr (Nat.sub_one_lt (Nat.ne_zero_of_lt TreeBounds.limit_lt)))

end Googology
