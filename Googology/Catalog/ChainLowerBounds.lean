import Googology.Catalog.Conway
import Googology.Catalog.Arrow

/-!
# Lower bounds for the lower Conway chain

The first four-term Conway chain already lies above the five-state busy beaver time.
-/

namespace Googology

private theorem iterate_ge_of_le (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
    ∀ (m n : ℕ), n ≤ f^[m] n := by
  intro m
  induction m with
  | zero => intro n; simp
  | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply]
      exact (hf n).trans (ih (f n))

private theorem conway_chainLower_eq :
    (conwayRow 3 3 1 64 : ℕ) = (fun c => arrow3 c 3)^[63] 27 := by
  simp only [conwayRow, Nat.add_one_sub_one]
  rfl

private theorem arrow3_27_le_chainLower_nat :
    arrow3 27 3 ≤ (conwayRow 3 3 1 64 : ℕ) := by
  rw [conway_chainLower_eq]
  rw [show (63 : ℕ) = 62 + 1 from rfl, Function.iterate_succ_apply]
  exact iterate_ge_of_le (fun c => arrow3 c 3)
    (fun n => (Nat.le_add_right n 9).trans (add_nine_le_arrow3_three n)) 62 (arrow3 27 3)

private theorem tritri_le_chainLower_nat : arrow3 3 3 ≤ (conwayRow 3 3 1 64 : ℕ) := by
  exact (arrow3_level_mono (by decide : 3 ≤ 27) (by decide : 1 ≤ 3)).trans
    arrow3_27_le_chainLower_nat

private theorem c47176870_lt_tritri : (47176870 : ℕ) < arrow3 3 3 := by
  calc 47176870 < 3 ^ 17 := by norm_num
    _ ≤ 3 ^ arrow3 2 3 := Nat.pow_le_pow_right (by decide) (by
        rw [arrow3_two_three]; norm_num)
    _ = arrow3 2 4 := (arrow3_two_succ 3).symm
    _ ≤ arrow3 3 3 := by
        rw [arrow3_succ_three 2]
        exact arrow3_mono 2 (by rw [arrow3_two_three]; norm_num)

/-- The five-state busy beaver time 47,176,870 is below the lower Conway chain `3→3→64→2`. -/
@[googol_edge]
theorem c47176870_lt_chainLower : (47176870 : ℕ∞) < chainLower := by
  change (47176870 : ℕ∞) < ((conwayRow 3 3 1 64 : ℕ) : ℕ∞)
  exact Nat.cast_lt.mpr (c47176870_lt_tritri.trans_le tritri_le_chainLower_nat)

end Googology
