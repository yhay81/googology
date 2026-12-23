import Googology.Catalog.ArrowScale
import Googology.Catalog.FunctionScale

/-!
# Where the small values stand

Fast growing functions have small arguments too. The edges here place such values among the numbers
that are already in the register, by a search where the value is small and by a bound from above
where it is not.
-/

namespace Googology

/-! ## Words on one and two letters -/

/-- A word on one letter is its length, so the lengths decrease from at most two. -/
@[googol_edge] theorem friedmanF_one : friedmanF 1 = 3 := by
  rw [friedmanF, ite_eq_right one_ne_zero]
  change supOf _ = ((3 : ℕ) : ℕ∞)
  apply supOf_eq
  · exact ⟨![[0, 0], [0], []], by decide, by decide⟩
  · rintro m ⟨w, bound, bad⟩
    by_contra! hm
    have shorter (i j : Fin m) (h : i < j) : (w j).length < (w i).length := by
      by_contra! le
      have eq (i : Fin m) : w i = List.replicate (w i).length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => Subsingleton.elim ..⟩
      apply bad i j h
      rw [eq i, eq j]
      exact (List.replicate_sublist_replicate 0).mpr le
    have h0 := bound ⟨0, by omega⟩
    have h1 := shorter ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by decide))
    have h2 := shorter ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by decide))
    have h3 := shorter ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by decide))
    dsimp only at h0
    omega

end Googology
