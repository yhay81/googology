import Googology.Catalog.Ackermann
import Googology.Catalog.Conway

/-!
# Ackermann's diagonal below the lower Conway chain

`conwayRow 3 3 1 64` starts at `27` and applies `n ↦ 3 ↑ⁿ 3` sixty-three times.
The very first application already exceeds `A(3,3) = 61`, so the lower Conway chain
bracketing Graham's number lies above `ackermann 3`.
-/

namespace Googology

private theorem conway_chainLower_iterate :
    (conwayRow 3 3 1 64 : ℕ) = (fun n => arrow3 n 3)^[63] 27 := by
  simp only [conwayRow, Nat.add_one_sub_one]
  rfl

private theorem le_iterate_of_le_step {f : ℕ → ℕ} (hf : Monotone f)
    (h : ∀ x, x ≤ f x) : ∀ (n : ℕ) (x : ℕ), x ≤ f^[n] x
  | 0, x => le_rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (h x).trans (hf (le_iterate_of_le_step hf h n x))

@[googol_edge]
theorem ackermann_three_lt_chainLower : ackermann 3 < chainLower := by
  rw [ackermann_three]
  change (61 : ℕ∞) < ((conwayRow 3 3 1 64 : ℕ) : ℕ∞)
  apply Nat.cast_lt.mpr
  rw [conway_chainLower_iterate]
  let f : ℕ → ℕ := fun n => arrow3 n 3
  have hf : Monotone f := fun _ _ h => arrow3_level_mono h (by decide)
  have hle : ∀ x, x ≤ f x := fun x => by
    have h := add_nine_le_arrow3_three x
    change x ≤ arrow3 x 3
    omega
  have hstep : 61 < f 27 := by
    have hlarge : 61 < arrow3 2 3 := by
      rw [arrow3_two_three]
      norm_num
    exact hlarge.trans_le (arrow3_level_mono (by decide) (by decide))
  have hiter : 27 ≤ f^[62] 27 := le_iterate_of_le_step hf hle 62 27
  exact hstep.trans_le (by
    calc f 27 ≤ f (f^[62] 27) := hf hiter
      _ = f^[63] 27 :=
        (Function.iterate_succ_apply' (f := f) (n := 62) (x := 27)).symm)

end Googology
