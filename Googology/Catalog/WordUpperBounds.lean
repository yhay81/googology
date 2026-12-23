import Googology.Catalog.Ackermann
import Googology.Catalog.FriedmanBounds
import Googology.Catalog.Goodstein
import Googology.Catalog.Graham
import Googology.Notation.TupleBox
import Googology.Notation.WordBox

/-!
# Upper bounds for Friedman's word and tuple problems

The well-quasi-orders behind these problems give finite answers. Counting how fast the residuals
shrink also gives upper bounds on the scale of the Ackermann function.
-/

namespace Googology

/-- After each tuple, the later ones have a coordinate below one of its coordinates. That leaves
finitely many problems with one coordinate less, and k coordinates cost at most as much as row k - 1
of the Ackermann function, applied a few times. A(k, k) applies this row k + 1 times. -/
@[googol_edge] theorem friedmanVector_le_ackermann :
    Fn.LeFrom 0 friedmanVector ackermann := by
  intro k _
  rw [friedmanVector]
  split_ifs
  · exact zero_le
  apply supOf_le
  rintro m ⟨u, bound, bad⟩
  let v (i : ℕ) : Fin k → ℕ := if h : i < m then u ⟨i, h⟩ else 0
  have old {i : ℕ} (h : i < m) : v i = u ⟨i, h⟩ := dite_eq_left h
  refine Nat.cast_le.mpr (TupleBox.length_le_ack v (fun i hi => ?_) fun i j hij hj h => ?_)
  · rw [old hi]
    exact bound ⟨i, hi⟩
  · rw [old (hij.trans hj), old hj] at h
    exact bad ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij h

/-- The block at position k has k + 1 letters, and no later block contains it. Matching these
letters one after the other cuts a later block into at most k + 1 runs. A bad sequence of such run
lengths ends within three iterations of level k + 1 at k + 2, and level ω iterates this level k + 2
times. -/
@[googol_edge] theorem friedmanM_le_wainerOmega :
    Fn.LeAffine 0 1 2 friedmanM wainerOmega := by
  intro k _
  rw [friedmanM, Nat.one_mul]
  split_ifs with hk
  · exact zero_le
  apply supOf_le
  rintro m ⟨w, rfl, bad⟩
  refine Nat.cast_le.mpr (WordBox.two_letters_le (x := fun q => w.getD (q - 1) 0) (b := 0)
    (c := 1) (by omega) (fun q _ _ => by omega) fun i j hi hij hj => ?_)
  rw [WordBox.block_getD w 0 (by omega) (by omega), WordBox.block_getD w 0 (by omega) hj]
  exact bad i j hi hij hj

/-- Level ω at k + 2 has at most as many arrows as Graham's sequence at k, from k = 2 on. The value
m(1) = 11 is below g₁ = 3↑↑↑↑3. The threshold leaves out only the convention m(0) = 0. -/
@[googol_edge] theorem friedmanM_le_grahamG : Fn.LeFrom 1 friedmanM grahamG := by
  intro k hk
  match k, hk with
  | 1, _ =>
    rw [friedmanM_one_eq_n_two, friedmanN_two]
    exact Nat.cast_le.mpr ((by decide : 11 ≤ 4 + 9).trans (ArrowBases.add_nine_le_threes 4))
  | k + 2, _ =>
    refine (friedmanM_le_wainerOmega (k + 2) (Nat.zero_le _)).trans (Nat.cast_le.mpr ?_)
    rw [Nat.one_mul]
    refine (ArrowBases.block_le_threes (by omega)).trans (ArrowBases.threes_strict.monotone ?_)
    have room := DiagonalScale.add_four_le_grahamSeq k
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ grahamSeq k)
    change _ ≤ ArrowBases.threes (grahamSeq k)
    rw [hn]
    have := ArrowBases.two_mul_threes_le n
    have := ArrowBases.add_nine_le_threes n
    omega

end Googology
