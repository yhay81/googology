import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Subspaces of words without the first letter

Delete the first coordinate of a combinatorial subspace. At most one variable can be lost, so all
but one of the variables still occur. Therefore the least dimension in a Ramsey problem about
subspaces goes up with the number of variables.
-/

namespace Googology.ShorterSubspace

open Combinatorics

/-- Without its first coordinate, a subspace with d + 1 variables contains one with d variables.
The map g fills in a letter for the variable that is given up. -/
theorem exists_tail {a d n : ℕ} (space : Subspace (Fin (d + 1)) (Fin (a + 1)) (Fin (n + 1))) :
    ∃ (small : Subspace (Fin d) (Fin (a + 1)) (Fin n))
      (g : (Fin d → Fin (a + 1)) → Fin (d + 1) → Fin (a + 1)),
      Function.Injective g ∧ ∀ x i, small x i = space (g x) i.succ := by
  classical
  -- The variable at the first coordinate, if there is one.
  obtain ⟨e, he⟩ : ∃ e : Fin (d + 1), ∀ j, space.idxFun 0 = .inr j → j = e := by
    cases space.idxFun 0 with
    | inl c => exact ⟨0, fun _ h => nomatch h⟩
    | inr j => exact ⟨j, fun _ h => (Sum.inr.inj h).symm⟩
  let word (i : Fin n) : Fin (a + 1) ⊕ Fin d := match space.idxFun i.succ with
    | .inl c => .inl c
    | .inr j => if h : j = e then .inl 0 else .inr (Fin.exists_succAbove_eq h).choose
  refine ⟨⟨word, fun j => ?_⟩, fun x => e.insertNth (0 : Fin (a + 1)) x, fun x y h => ?_,
    fun x i => ?_⟩
  · obtain ⟨i, hi⟩ := space.proper (e.succAbove j)
    have ne := Fin.succAbove_ne e j
    have pos : i ≠ 0 := by
      rintro rfl
      exact ne (he _ hi)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr pos
    refine ⟨i, ?_⟩
    simp only [word, hi, ne, dite_false]
    rw [Fin.succAbove_right_injective (Fin.exists_succAbove_eq ne).choose_spec]
  · funext j
    have := congrFun h (e.succAbove j)
    simpa only [Fin.insertNth_apply_succAbove] using this
  · rcases hi : space.idxFun i.succ with c | j
    · simp [Subspace.coe_apply, word, hi]
    · by_cases h : j = e
      · simp [Subspace.coe_apply, word, hi, h]
      · have spec := (Fin.exists_succAbove_eq h).choose_spec
        simp only [Subspace.coe_apply, word, hi, h, dite_false, Sum.elim_inr]
        generalize (Fin.exists_succAbove_eq h).choose = j' at spec
        subst spec
        simp

/-- A subspace with a variable needs a coordinate. -/
theorem exists_succ {a d n : ℕ} (space : Subspace (Fin (d + 1)) (Fin a) (Fin n)) :
    ∃ m, n = m + 1 := by
  obtain ⟨i, -⟩ := space.proper 0
  exact ⟨n - 1, by have := i.isLt; omega⟩

end Googology.ShorterSubspace
