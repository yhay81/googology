import Googology.Notation.SubcubicForests
import Googology.Catalog.Arrow
import Googology.Catalog.Subcubic

/-!
# Where the small subcubic graph numbers stand
-/

namespace Googology

/-- The first graph is part of a triangle and the second one part of a star or a path. What can
follow are disjoint unions of paths or of stars, with at most four vertices in each, and a sequence
of those with the given sizes has ended by step 2^2^330. The googolplex is about 2^2^334. -/
@[googol_edge] theorem sscg_two_lt_googolplex : sscg 2 < googolplex := by
  have le : sscg 2 ≤ (ForestGame.limit : ℕ) := by
    apply supOf_le
    rintro m ⟨G, bound, bad⟩
    have := SubcubicForests.end_le_limit (m := m + 3)
      (fun t => if h : t - 3 < m then G ⟨t - 3, h⟩ else .edgeless 0)
      (fun t h1 h2 => ?_) fun s t h1 h2 h3 => ?_
    · exact Nat.cast_le.mpr (by omega)
    · rw [dite_eq_left (by omega)]
      exact (bound _).trans (by dsimp only; omega)
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact bad _ _ (Fin.mk_lt_mk.mpr (by omega))
  exact le.trans_lt (Nat.cast_lt.mpr ForestGame.limit_lt)

end Googology
