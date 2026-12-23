import Googology.Catalog.Ackermann
import Googology.Catalog.CubeRamsey
import Googology.Catalog.Graham
import Googology.Notation.CubeDimensionBound

/-!
# An upper bound for Graham's cube dimension

`CubeRamsey` bounds Graham(2) and shows that every Graham(d) is finite. This file bounds the whole
function by the Ackermann–Péter diagonal, and the value at seven by the first Graham term.
-/

namespace Googology

/-- `CubeDimensionBound.exists_mono_cube` as a bound for the least dimension. -/
private theorem grahamDimension_le_size (d : ℕ) :
    grahamDimension d ≤
      (CubeDimensionBound.prefixSize (ShelahCube.size (2 * d) 2) 2 : ℕ) := by
  refine firstWitness_le (P := Cube.Graham d) fun color => ?_
  obtain ⟨f, ⟨space, flip, hf⟩, c, hc⟩ := CubeDimensionBound.exists_mono_cube d rfl color
  obtain rfl : f = Cube.signed space flip := funext fun x => funext (hf x)
  exact ⟨space, flip, c, hc⟩

/-- The proof that Graham(d) is finite, with explicit word lengths, gives a dimension of at most
2↑↑↑(2↑↑(8d + 8)). Shelah's cube lemma makes the color of an edge depend only on the first
coordinate where its ends differ and on the common part before it, at a cost of three nested towers
of twos for each coordinate that is kept. A tower of twos bounds the number of coordinates to keep.
From d = 6 on, A(d, d) = 2 ↑ᵈ⁻² (d + 3) − 3 has at least four arrows and is larger.
Whether six is the least threshold is not known. -/
@[googol_edge] theorem grahamDimension_le_ackermann : Fn.LeFrom 6 grahamDimension ackermann :=
  fun d hd => (grahamDimension_le_size d).trans
    (Nat.cast_le.mpr (CubeDimensionBound.dimension_le_ack hd))

/-- The seven-dimensional case is at least TTT(4,2,6). The same proof bounds it by
2↑↑↑(2↑↑64), and g₁ = 3↑↑↑↑3 is 3↑↑↑(3↑↑(3↑↑3)) with 3↑↑3 = 7625597484987. -/
@[googol_edge] theorem grahamDimension_seven_lt_grahamG_one :
    grahamDimension 7 < grahamG 1 := by
  refine (grahamDimension_le_size 7).trans_lt (Nat.cast_lt.mpr ?_)
  have height : arrow 2 2 64 < arrow3 3 3 := by
    rw [arrow3_succ_three 2, arrow3_two_three]
    exact (ArrowBases.arrow_base_mono le_rfl (by decide) 2 64).trans_lt
      (arrow3_strictMono 1 (by decide : 64 < 7625597484987))
  rw [grahamSeq_one, arrow3_succ_three 3]
  exact (Nat.le_of_add_right_le (CubeDimensionBound.dimension_le 7)).trans_lt
    ((ArrowBases.arrow_base_mono le_rfl (by decide) 3 _).trans_lt (arrow3_strictMono 2 height))

end Googology
