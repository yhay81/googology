import Googology.Catalog.ArrowScale
import Googology.Catalog.FunctionScale
import Googology.Notation.CounterBounds
import Googology.Notation.ShortWords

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

/-- The first word leaves words with at most two blocks, which are pairs of numbers. The longest
sequence has 27 words. -/
@[googol_edge] theorem friedmanF_two_lt : friedmanF 2 < 31 := by
  have le : friedmanF 2 ≤ (27 : ℕ) := by
    rw [friedmanF, ite_eq_right two_ne_zero]
    apply supOf_le
    rintro m ⟨w, bound, bad⟩
    exact Nat.cast_le.mpr (ShortWords.length_le w bound bad)
  exact le.trans_lt (Nat.cast_lt.mpr (by decide : 27 < 31))

/-- Twelve words with one zero and then the words without a zero from length 14 down. -/
@[googol_edge] theorem lt_friedmanF_two : 21 < friedmanF 2 := by
  refine lt_of_lt_of_le (Nat.cast_lt.mpr (by decide : 21 < 27)) ?_
  rw [friedmanF, ite_eq_right two_ne_zero]
  exact le_supOf ShortWords.exists_words

/-! ## Tuples -/

open ArrowBases

private theorem friedmanVector_le {k N : ℕ} (hN : CounterBounds.finish k 2 ≤ N + 1) :
    friedmanVector (k + 1) ≤ (N : ℕ) := by
  rw [friedmanVector, ite_eq_right (Nat.succ_ne_zero k)]
  apply supOf_le
  rintro m ⟨u, bound, bad⟩
  have := CounterBounds.length_lt_finish u bound bad
  exact Nat.cast_le.mpr (by omega)

private theorem le_friedmanVector {r N : ℕ} (hN : N + 4 ≤ arrow 2 r 3) :
    (N : ℕ) ≤ friedmanVector (r + 1) := by
  rw [friedmanVector, ite_eq_right (Nat.succ_ne_zero r)]
  obtain ⟨m, hm, u, hu, bad⟩ := CounterRuns.exists_tuple_run r 1
  rw [show 1 + 2 = 3 from rfl] at hm
  exact (Nat.cast_le.mpr (by omega : N ≤ m - 1)).trans (le_supOf ⟨fun i => u (i + 1),
    fun i => (hu _ (by omega) (by omega)).2,
    fun i j h => bad _ _ (by omega) (Nat.succ_lt_succ h) (by omega)⟩)

/-- Runs of tuples from below. The right argument has room for four more steps. -/
private theorem lt_friedmanVector {r x N : ℕ} (hN : N < arrow 2 r x) (hx : x + 4 ≤ arrow 2 r 4) :
    (N : ℕ) < friedmanVector (r + 3) := by
  refine (Nat.cast_lt.mpr N.lt_succ_self).trans_le (le_friedmanVector (r := r + 2) ?_)
  have h1 : arrow 2 r x + 4 ≤ arrow 2 r (x + 4) := by
    have := (binaryArrow_strict r).add_le_nat 4 x
    rwa [Nat.add_comm 4 x, Nat.add_comm 4] at this
  have h2 := (binaryArrow_strict r).monotone hx
  rw [CounterBounds.arrow_succ_three, arrow_succ_succ 2 r 3, CounterBounds.arrow_succ_three]
  omega

private theorem friedmanVector_lt {r N : ℕ} (hN : arrow 2 (r + 2) 5 ≤ N) :
    friedmanVector (r + 4) < (N : ℕ) := by
  have h := CounterBounds.two_mul_finish_two_le r
  exact (friedmanVector_le (N := CounterBounds.finish (r + 3) 2) (Nat.le_succ _)).trans_lt
    (Nat.cast_lt.mpr (by omega))

private theorem le_arrow_two_four {r : ℕ} (hr : 2 ≤ r) : 65536 ≤ arrow 2 r 4 := by
  have h : arrow 2 2 4 ≤ arrow 2 r 4 := binaryArrow_rank_mono 4 hr
  rwa [arrow_succ_succ 2 1 3, arrow_succ_succ 2 1 2, arrow_two_two, arrow_one, arrow_one] at h

/-- Six coordinates are worth four arrows with base two. The bound is 2 ↑⁴ 5, and base four makes up
for one step of the right argument. -/
@[googol_edge] theorem friedmanVector_six_lt_tritet : friedmanVector 6 < tritet := by
  have h : ∀ k w, arrow 2 k (w + 2) ≤ arrow 4 k (w + 1) := by
    intro k
    induction k with
    | zero => intro w; simp only [arrow]; omega
    | succ k ih =>
      intro w
      induction w with
      | zero => rw [arrow_two_two, arrow_one_arg]
      | succ w iw =>
        rw [arrow_succ_succ 2 k (w + 2), arrow_succ_succ 4 k (w + 1)]
        exact ((binaryArrow_strict k).monotone iw).trans
          (arrow_base_mono le_rfl (by decide) k _)
  exact friedmanVector_lt (h 4 3)

/-- The bound for seven coordinates is 2 ↑⁵ 5. -/
@[googol_edge] theorem friedmanVector_seven_lt_tripent : friedmanVector 7 < tripent :=
  friedmanVector_lt (arrow_base_mono le_rfl (by decide) 5 5)

/-- The bound for eight coordinates is 2 ↑⁶ 5, and the goggol is 10 ↑⁶ 100. -/
@[googol_edge] theorem friedmanVector_eight_lt_goggol : friedmanVector 8 < goggol :=
  friedmanVector_lt ((arrow_base_mono le_rfl (by decide) 6 5).trans
    ((arrow_strict (by decide) 6).monotone (by decide : 5 ≤ 100)))

/-- The bound for ten coordinates has eight arrows, two fewer than the tridecal. -/
@[googol_edge] theorem friedmanVector_ten_lt_tridecal : friedmanVector 10 < tridecal :=
  friedmanVector_lt ((arrow_base_mono le_rfl (by decide) 8 5).trans
    (((arrow_strict (by decide) 8).monotone (by decide : 5 ≤ 10)).trans
      (arrow_rank_mono (by decide) (by decide : 1 ≤ 10) (by decide : 8 ≤ 10))))

/-- The bound for thirteen coordinates has eleven arrows, and the boogol has a hundred. -/
@[googol_edge] theorem friedmanVector_thirteen_lt_boogol : friedmanVector 13 < boogol :=
  friedmanVector_lt ((arrow_base_mono le_rfl (by decide) 11 5).trans
    (((arrow_strict (by decide) 11).monotone (by decide : 5 ≤ 10)).trans
      (arrow_rank_mono (by decide) (by decide : 1 ≤ 10) (by decide : 11 ≤ 100))))

/-- Six coordinates last for 2↑↑↑(2↑↑↑4) − 4 steps, and 2↑↑↑4 is a tower of 65536 twos. -/
@[googol_edge] theorem pent3_lt_friedmanVector_six : pent3 7625597484987 < friedmanVector 6 := by
  have h1 : 2 * arrow3 3 7625597484987 + 1 ≤ arrow 2 3 7625597484989 :=
    two_mul_arrow3_succ_le 1 7625597484987
  refine lt_friedmanVector (r := 3) (x := 7625597484989) (by omega) ?_
  have step (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow_succ_succ, arrow_one]
  have h2 : arrow 2 2 5 ≤ arrow 2 3 4 := by
    rw [arrow_succ_succ 2 2 3, CounterBounds.arrow_succ_three]
    exact (binaryArrow_strict 2).monotone ((by decide : 5 ≤ 65536).trans (le_arrow_two_four le_rfl))
  have h3 : 2 ^ 43 ≤ 2 ^ arrow 2 2 4 :=
    Nat.pow_le_pow_right (by decide) ((by decide : 43 ≤ 65536).trans (le_arrow_two_four le_rfl))
  rw [step 4] at h2
  omega

/-- Seven coordinates last for 2 ↑⁴ (2 ↑⁴ 4) − 4 steps, against 2 ↑⁴ 118. -/
@[googol_edge] theorem friedmanBinary_lt_friedmanVector_seven :
    friedmanBinaryBound < friedmanVector 7 := by
  have := le_arrow_two_four (r := 4) (by decide)
  exact lt_friedmanVector (binaryArrow_strict 4 (by decide : 118 < 119)) (by omega)

/-- Eight coordinates last for 2 ↑⁵ (2 ↑⁵ 4) − 4 steps, and the gigol is below 2 ↑⁵ 103. -/
@[googol_edge] theorem gigol_lt_friedmanVector_eight : gigol < friedmanVector 8 := by
  have := le_arrow_two_four (r := 5) (by decide)
  exact lt_friedmanVector (arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 3 100) (by omega)

/-- Ten coordinates last for 2 ↑⁷ (2 ↑⁷ 4) − 4 steps, and the gagol is below 2 ↑⁷ 103. -/
@[googol_edge] theorem gagol_lt_friedmanVector_ten : gagol < friedmanVector 10 := by
  have := le_arrow_two_four (r := 7) (by decide)
  exact lt_friedmanVector (arrow_lt_arrow_add_three (by decide) le_rfl le_rfl 5 100) (by omega)

end Googology
