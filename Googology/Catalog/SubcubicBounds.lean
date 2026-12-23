import Googology.Catalog.TreeIterateBounds
import Googology.Notation.SubcubicSequence

/-!
# Subcubic graphs outgrow labelled trees

A labelled tree can be coded as a subcubic graph whose size is linear in the size of the tree. A
few dominoes, which cannot be drawn in the codes, allow one to run through many sequences of codes
one after the other.
-/

namespace Googology

/-- After an opening of 95 graphs, use codes of trees with 17 labels until the step number exceeds
TREE(17), and then codes of trees with TREE(17) labels. At this point there is room for
TREE(TREE(17)) − 1 dominoes. Each time a domino is removed, the current step number allows codes of
trees with TREE(k) labels, where k is the previous number of labels. -/
@[googol_edge]
theorem goucherGraphBound_lt_sscg_three : goucherGraphBound < sscg 3 := by
  obtain ⟨g, hg, grow, longest⟩ := SubcubicRun.exists_longest
  have mono : Monotone g := fun m n h =>
    Nat.cast_le.mp ((hg m).symm.trans_le ((tree_monotone h).trans_eq (hg n)))
  have bound : goucherGraphBound = (g^[g^[2] 3] 3 : ℕ) := by
    have inner := TreeIterates.iterateLength_natCast hg 2 3
    have outer := TreeIterates.iterateLength_natCast hg (g^[2] 3) 3
    rw [← inner] at outer
    exact outer
  have start : g (g 3) ≤ g (g 17) := mono (mono (by decide))
  have three : 3 ≤ g (g 17) := by
    have := grow 17 (by decide)
    have := grow (g 17) (by omega)
    omega
  rw [bound]
  refine (Nat.cast_le.mpr ?_).trans_lt (SubcubicRun.iterate_lt_sscg longest grow)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le start
  calc g^[g (g 3)] 3 ≤ g^[g (g 3)] (g^[d] (g (g 17))) :=
        mono.iterate _ (three.trans (SubcubicRun.iterate_ge grow d _ (by omega)))
    _ = g^[g (g 17)] (g (g 17)) := by rw [← Function.iterate_add_apply, ← hd]

/-- The sequence for the iterated bound already passes TREE(3) when the first codes are used up. -/
@[googol_edge]
theorem tree_three_lt_sscg_three : tree 3 < sscg 3 :=
  tree_three_lt_goucherGraphBound.trans goucherGraphBound_lt_sscg_three

/-- Ten more vertices in the budget can only help. -/
@[googol_edge]
theorem tree_three_lt_sscg_thirteen : tree 3 < sscg 13 :=
  tree_three_lt_sscg_three.trans_le (sscg_monotone (by decide))

/-- For n at least 14 start with a domino and as many pairs of adjacent vertices as the budget
allows. Removing the pairs one by one doubles the unused part of the budget each time, and then it
pays for the codes of trees with n labels. The sequence is longer than TREE(n), which is finite. -/
@[googol_edge]
theorem tree_eventually_lt_sscg : Fn.EventuallyLT tree sscg := by
  obtain ⟨g, hg, -, longest⟩ := SubcubicRun.exists_longest
  refine ⟨14, fun n hn => ?_⟩
  rw [hg]
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le
    (SubcubicRun.le_sscg_of_large hn (longest n))

end Googology
