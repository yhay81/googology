import Googology.Catalog.Ackermann
import Googology.Catalog.FriedmanBounds
import Googology.Notation.TupleBox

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

end Googology
