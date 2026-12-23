import Googology.Catalog.Goodstein
import Googology.Catalog.WeakTree
import Googology.Notation.GoodsteinDescent

/-!
# Goodstein sequences against Kruskal's weak tree function

A number in hereditary base notation is a rooted tree, and each Goodstein step makes this tree
smaller in the order of ordinals below ε₀. So a Goodstein sequence is a special descent, while the
weak tree function may choose the longest sequence that fits its size budget.
-/

namespace Googology

/-- Draw each term of the Goodstein sequence of n as the tree of its hereditary base notation.
Changing the base does not change the tree, and subtracting one lowers its value in every larger
base, so no tree embeds in a later one. The trees must also fit the size budget. For this put a
small extra branch next to each of them. While that branch is worked off, the budget grows beyond a
tower of n copies of the base, which bounds the next term. The tree of n itself has only about
(log n)² vertices, so there is room for the first extra branches when n is at least 256. -/
@[googol_edge]
theorem goodstein_eventually_lt_weakTree : Fn.EventuallyLT goodstein weakTree := by
  refine ⟨256, fun n hn => ?_⟩
  have outlast {T : ℕ} (nonzero : ∀ s < T, Goodstein.term n s ≠ 0) : (T : Num) < weakTree n := by
    obtain ⟨e, he, run⟩ := Goodstein.exists_run hn nonzero
    rw [show e = n + 1 + (e - (n + 1)) by omega] at run
    obtain ⟨S, size, bad⟩ := run.toFin
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_supOf (m := e - (n + 1))
      ⟨fun i => (S i).toTree 0, fun i => (size i).trans (by omega),
        fun i j hij emb => bad i j hij (Code.exists_isHom emb)⟩)
  classical
  by_cases h : ∃ t, Goodstein.term n t = 0
  · rw [goodstein, firstWitness_eq (P := fun t => Goodstein.term n t = 0) (Nat.find_spec h)
      fun _ hk => Nat.find_min h hk]
    exact outlast fun _ hs => Nat.find_min h hs
  · obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.mp (weakTree_finite n)
    exact absurd hT (outlast fun s _ hs => h ⟨s, hs⟩).ne

end Googology
