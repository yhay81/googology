import Googology.Catalog.Graham
import Googology.Catalog.LongSequences
import Googology.Notation.ThreeLetterBound

/-!
# Three-letter words stay below Graham's number
-/

namespace Googology

/-- The first block x₁ x₂ of a three-letter word does not embed in a later block. If the two letters
differ, the word splits into at most twenty stretches on two letters. If they agree, each later
block has at most one letter x₁, and after a block without it the words around it are made of a
bounded number of runs. Either way the number of blocks stays below g₄₀. -/
@[googol_edge]
theorem friedmanN_three_lt_graham : friedmanN 3 < graham := by
  have bound : friedmanN 3 ≤ ((2 * grahamSeq 40 : ℕ) : ℕ∞) := by
    apply supOf_le
    rintro m ⟨w, rfl, bad⟩
    have good : ThreeLetterBound.Good (fun q => w.getD (q - 1) 0) (w.length / 2) := by
      intro i j hi hij hj
      rw [WordBox.block_getD w 0 (by omega) (by omega),
        WordBox.block_getD w 0 (by omega) (by omega)]
      exact bad i j (by omega) hij (by omega)
    have := good.lt_grahamSeq
    exact Nat.cast_le.mpr (by omega)
  refine bound.trans_lt (Nat.cast_lt.mpr ?_)
  have := ThreeLetterBound.two_mul_grahamSeq_le 40
  exact (by omega : 2 * grahamSeq 40 < grahamSeq (40 + 1)).trans_le
    (grahamSeq_strictMono.monotone (by decide))

end Googology
