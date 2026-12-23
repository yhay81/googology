import Googology.Catalog.CubeRamsey
import Googology.Catalog.OracleBeaver
import Googology.Notation.SubspaceSearch

/-!
# A Ramsey number below Busy Beaver

A program can try every coloring in every dimension, so the running time of ordinary Busy Beaver
eventually exceeds the least dimension with a monochromatic subcube.
-/

namespace Googology

/-- Suppose that a computable test of d and n succeeds for some n at every d. Then the time function
eventually exceeds the least such n. -/
private theorem firstWitness_eventuallyLT_busyBeaverSteps {P : ℕ → ℕ → Prop} (hP : PrimrecRel P)
    (total : ∀ d, ∃ n, P d n) : Fn.EventuallyLT (fun d => firstWitness (P d)) busyBeaverSteps := by
  classical
  obtain ⟨N, hN⟩ :=
    eventuallyLT_busyBeaverSteps_of_computable (Computable.find hP.computablePred total)
  exact ⟨N, fun d hd => (firstWitness_le (Nat.find_spec (total d))).trans_lt (hN d hd)⟩

/-- There are finitely many colorings of the edges of an n-dimensional cube and finitely many
subcubes, so a program can try every dimension until each coloring has a monochromatic subcube. -/
@[googol_edge]
theorem grahamDimension_eventuallyLT_busyBeaverSteps :
    Fn.EventuallyLT grahamDimension busyBeaverSteps := by
  have same (d n : ℕ) : SubspaceSearch.FoundCube d n ↔ Cube.Graham d n :=
    SubspaceSearch.foundCube_iff
  have : grahamDimension = fun d => firstWitness (SubspaceSearch.FoundCube d) :=
    funext fun d => congrArg firstWitness (funext fun n => propext (same d n).symm)
  rw [this]
  exact firstWitness_eventuallyLT_busyBeaverSteps SubspaceSearch.primrecRel_foundCube
    fun d => (Cube.graham_exists d).imp fun n => (same d n).mpr

end Googology
