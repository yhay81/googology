import Googology.Catalog.Arrow
import Googology.Catalog.CubeRamsey
import Googology.Notation.CubeDifference

/-!
# Graham's cube dimension on the scale of pentation

`GrahamDimensionBound` places Graham(d) below four arrows. Here three arrows are enough, with a
right argument that grows linearly in d.
-/

namespace Googology

/-- Shelah's cube lemma first gives a cube where the color of an edge depends only on how its two
ends differ. After that, each of the 2d coordinates needed for the pigeonhole principle costs at
most four steps of 2↑↑↑. So Graham(d) is less than 2↑↑↑(8d + 4), which is 2↑↑↑60 for d = 7. -/
@[googol_edge] theorem grahamDimension_seven_lt_pent3 :
    grahamDimension 7 < pent3 100 := by
  refine (firstWitness_le (P := Cube.Graham 7) fun color => ?_).trans_lt
    (Nat.cast_lt.mpr ((CubeDifference.dimension_lt 7).trans
      ((binaryArrow_strict 3 (by decide : 8 * 7 + 4 < 100)).trans_le
        (ArrowBases.arrow_base_mono le_rfl (by decide) 3 100))))
  obtain ⟨f, ⟨space, flip, hf⟩, c, hc⟩ := CubeDifference.exists_mono_cube 7 rfl color
  obtain rfl : f = Cube.signed space flip := funext fun x => funext (hf x)
  exact ⟨space, flip, c, hc⟩

end Googology
