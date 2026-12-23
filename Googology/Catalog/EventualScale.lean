import Googology.Notation.DiagonalScale
import Googology.Notation.MarkedWord
import Googology.Catalog.Goodstein
import Googology.Catalog.LongSequences

/-!
# Friedman's n(k) above level ω²

Words on k letters give far more than level ω² of the Löb–Wainer hierarchy, so a few letters can be
spent on markers.
-/

namespace Googology

/-- Four of the n letters write a sequence of words on the other n - 4 letters into one long word.
The sequence uses three letters for counters that reach level ω², and the others delay its start.
Two such letters already make up for the four that were spent, so ten letters are enough. The
least threshold is not known. -/
@[googol_edge] theorem wainerOmegaSquared_le_friedmanN :
    Fn.LeFrom 10 wainerOmegaSquared friedmanN := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ n)
  obtain ⟨m, hm, w, bound, bad⟩ := MarkedWord.exists_longer_words (by omega : 6 ≤ k)
  obtain ⟨l, hl, word⟩ := MarkedWord.exists_word w bound bad
  exact (Nat.cast_le.mpr ((DiagonalScale.block_diagonal_strict.monotone
    (Nat.le_succ (k + 4))).trans (hm.trans hl))).trans (le_supOf word)

end Googology
