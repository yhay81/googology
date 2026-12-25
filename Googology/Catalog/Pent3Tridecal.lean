import Googology.Catalog.Bowers

/-!
# Pentation at 258 below the tridecal

`3 ↑↑↑ 258` is below `g₁ = 3 ↑↑↑↑ 3 = 3 ↑↑↑ (3 ↑↑↑ 3)`, because `258 < 3 ↑↑↑ 3`.
The tridecal is above `g₁`, so it also lies above `3 ↑↑↑ 258`.
-/

namespace Googology

@[googol_edge]
theorem pent3_258_lt_tridecal : pent3 258 < tridecal := by
  have hg : pent3 258 < grahamG 1 := by
    apply Nat.cast_lt.mpr
    rw [grahamSeq_one, show arrow3 4 3 = arrow3 3 (arrow3 3 3) from arrow3_succ_three 3]
    apply arrow3_strictMono 2
    calc
      258 < arrow3 2 3 := by rw [arrow3_two_three]; decide
      _ ≤ arrow3 3 3 := arrow3_level_mono (by decide) (by decide)
  exact hg.trans grahamG_one_lt_tridecal

end Googology
