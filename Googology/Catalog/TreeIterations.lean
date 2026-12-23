import Googology.Catalog.WeakTree
import Googology.Catalog.Subcubic
import Googology.Catalog.Arrow
import Googology.Notation.PathForest
import Mathlib.Logic.Function.Iterate

/-!
# Iterated tree and subcubic bounds

Goucher gives explicit witness lengths on both sides of TREE(3).
-/

namespace Googology

/-- Iterate a length function on extended naturals. An unbounded intermediate length or an
infinite requested number of iterations gives ⊤. Finite inputs use ordinary function iteration. -/
noncomputable def iterateLength (f : Fn) (times start : Num) : Num :=
  let step : Num → Num := ENat.recTopCoe (C := fun _ => Num) ⊤ f
  ENat.recTopCoe (C := fun _ => Num) ⊤ (fun k => step^[k] start) times

/-- Set f(n) to the result of applying the weak, one-label tree function n times starting at
7. Theorem 1 of Goucher's Fast-growing functions revisited places f applied five times to 8
below the three-label tree number. The superscripts in the source count iterations. -/
@[googol_node "Goucher’s iterated weak-tree bound"]
noncomputable def goucherTreeBound : Num := (fun n => iterateLength weakTree n 7)^[5] 8

/-- Start at 3 and apply labelled TREE exactly TREE(TREE(3)) times. Goucher's Theorem 4
gives this explicit lower bound for SSCG(3). The inner superscript 2 means two
applications of TREE as well. -/
@[googol_node "Goucher’s iterated TREE bound for SSCG(3)"]
noncomputable def goucherGraphBound : Num := iterateLength tree (iterateLength tree 2 3) 3

/-- The simple subcubic graph sequence cited in the proof of Goucher's Theorem 4 has
2^(3·2^95) − 9 members and fits the budget for SSCG(2). -/
@[googol_node "Goucher’s SSCG(2) witness length"]
def subcubicSequenceBound : Num := ((2 ^ (3 * 2 ^ 95) - 9 : ℕ) : ℕ∞)

@[googol_edge] theorem subcubicSequenceBound_finite : subcubicSequenceBound ≠ ⊤ := ENat.natCast_ne_top _

@[googol_edge] theorem googol_lt_subcubicSequenceBound : googol < subcubicSequenceBound := by
  have compare {a b n : ℕ} (h : a + 9 < 2 ^ b) (hb : b ≤ n) : (a : ℕ∞) < ((2 ^ n - 9 : ℕ) : ℕ∞) := by
    have := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    exact Nat.cast_lt.mpr (by omega)
  exact compare (a := 10 ^ 100) (b := 400) (n := 3 * 2 ^ 95) (by decide) (by decide)

/-- After a triangle and a star, use disjoint unions of paths with at most five vertices. An
embedding never moves a vertex to a shorter path, so the numbers of paths of each length can
decrease lexicographically, longest paths first. Replacing a path with two vertices by as many
isolated vertices as the budget allows doubles the step number. Replacing the last path with
three vertices leaves 3 · 2^95 − 1 paths with two vertices, which gives the tower of exponents.
Goucher's sequence is about three times as long as the stated bound. -/
@[googol_edge]
theorem subcubicSequenceBound_le_sscg_two : subcubicSequenceBound ≤ sscg 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 3 * 2 ^ 95 := ⟨3 * 2 ^ 95 - 1, by decide⟩
  have run := PathForest.goucher_run hn
  have pos := Nat.one_le_two_pow (n := n)
  rw [subcubicSequenceBound, ← hn, Nat.pow_succ]
  generalize 2 ^ n = x at run pos ⊢
  obtain rfl | large : x = 1 ∨ 2 ≤ x := by omega
  · exact zero_le
  rw [show 6 * x - 6 = 3 + (6 * x - 9) by omega] at run
  obtain ⟨G, bound, bad⟩ := run.toFin
  exact (Nat.cast_le.mpr (by omega : x * 2 - 9 ≤ 6 * x - 9)).trans
    (le_supOf ⟨G, fun i => (bound i).trans (by omega), bad⟩)

end Googology
