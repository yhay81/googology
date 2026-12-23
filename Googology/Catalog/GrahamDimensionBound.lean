import Googology.Catalog.Ackermann
import Googology.Catalog.CubeRamsey
import Googology.Notation.CubeDimensionBound

/-!
# An upper bound for Graham's cube dimension

`CubeRamsey` bounds Graham(2) and shows that every Graham(d) is finite. This file bounds the whole
function by the Ackermann–Péter diagonal.
-/

namespace Googology

/-- The proof that Graham(d) is finite, with explicit word lengths, gives a dimension of at most
2↑↑↑(2↑↑(8d + 8)). Shelah's cube lemma makes the color of an edge depend only on the first
coordinate where its ends differ and on the common part before it, at a cost of three nested towers
of twos for each coordinate that is kept. A tower of twos bounds the number of coordinates to keep.
From d = 6 on, A(d, d) = 2 ↑ᵈ⁻² (d + 3) − 3 has at least four arrows and is larger. It is
not known whether six is the least threshold. -/
@[googol_edge] theorem grahamDimension_le_ackermann : Fn.LeFrom 6 grahamDimension ackermann := by
  intro d hd
  refine (firstWitness_le (P := Cube.Graham d) fun color => ?_).trans
    (Nat.cast_le.mpr (CubeDimensionBound.dimension_le_ack hd))
  obtain ⟨f, ⟨space, flip, hf⟩, c, hc⟩ := CubeDimensionBound.exists_mono_cube d rfl color
  obtain rfl : f = Cube.signed space flip := funext fun x => funext (hf x)
  exact ⟨space, flip, c, hc⟩

end Googology
