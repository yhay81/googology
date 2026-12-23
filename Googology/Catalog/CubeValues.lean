import Googology.Catalog.CubeRamsey
import Googology.Notation.CountedColorings
import Googology.Notation.LineFreeColoring

/-!
# Values of the cube Ramsey functions

The bounds here place single values of `ticTacToe` and `halesJewett` between named numbers.
-/

namespace Googology

/-! ## Ramsey numbers for four-letter words -/

/-- A computer search found a coloring of the 1024 words of length five in which no line of
tic-tac-toe has a single color, also with reversed variables. The kernel checks every line. -/
@[googol_edge] theorem five_lt_ticTacToe_one : 5 < ticTacToe 1 := by
  classical
  refine Nat.cast_lt.mpr ((Nat.lt_find_iff (Cube.ttt_exists 1) 5).mpr fun n hn h => ?_)
  obtain ⟨color, free⟩ := LineFreeColoring.exists_line_free hn
  obtain ⟨line, flip, c, mono⟩ := h color
  exact free line flip c mono

/-- A six-dimensional space has 4096 points, and there are at most 16ⁿ such spaces of words of
length n. Counting colorings shows that some coloring has no space of one color for every
n < 1024. -/
@[googol_edge] theorem lt_ticTacToe_six : 199 < ticTacToe 6 := by
  classical
  refine Nat.cast_lt.mpr ((Nat.lt_find_iff (Cube.ttt_exists 6) 199).mpr fun n hn h => ?_)
  obtain ⟨color, free⟩ := CountedColorings.exists_space_free (n := n) (by omega)
  obtain ⟨space, flip, c, mono⟩ := h color
  exact free space flip c mono

end Googology
