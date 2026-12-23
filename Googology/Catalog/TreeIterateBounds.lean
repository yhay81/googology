import Googology.Notation.TreeIterates

/-!
# TREE and its iterates

Goucher's bound for SSCG(3) iterates TREE, starting at 3.
-/

namespace Googology

/-- The bound applies TREE to 3 at least twice, and n < TREE(n) from n = 2 on. All values are
finite by Kruskal's theorem, so the comparison is strict. -/
@[googol_edge]
theorem tree_three_lt_goucherGraphBound : tree 3 < goucherGraphBound := by
  obtain ⟨g, hg, grow⟩ := TreeIterates.exists_nat
  have large (k : ℕ) : 3 ≤ g^[k] 3 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (grow _ (by omega)).le
  have increasing : StrictMono fun k => g^[k] 3 := strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact grow _ (by have := large k; omega)
  have bound : goucherGraphBound = (g^[g^[2] 3] 3 : ℕ) := by
    have inner := TreeIterates.iterateLength_natCast hg 2 3
    have outer := TreeIterates.iterateLength_natCast hg (g^[2] 3) 3
    rw [← inner] at outer
    exact outer
  rw [bound, hg 3]
  exact Nat.cast_lt.mpr (increasing (show 1 < g^[2] 3 by have := large 2; omega))

end Googology
