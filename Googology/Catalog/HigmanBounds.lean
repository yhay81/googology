import Googology.Catalog.FriedmanBounds
import Googology.Catalog.Goodstein
import Googology.Notation.HigmanDescent

/-!
# Friedman's words against Goodstein sequences

A bad sequence of words on k letters descends from the ordinal ω^(ω^(k-1)). The Goodstein sequence
of k starts at the ordinal of its hereditary base two notation, which is above ω^(ω^ω) for k ≥ 32.
-/

namespace Googology

/-- After each word, the later words lie in finitely many products of sets with one letter less. The
sizes of these products form a descent of ordinals below ω^(ω^k), and a Goodstein sequence can pay
for one word with each step, since its base stays above the length of the next word. From 32 on, the
sequence of k is still above ω^(ω^ω) when its base has passed k, and that is more than any descent
for k letters needs. -/
@[googol_edge] theorem friedmanF_eventually_lt_goodstein :
    Fn.EventuallyLT friedmanF goodstein := by
  refine ⟨32, fun k hk => (ENat.add_one_le_iff (friedmanF_finite k)).mp ?_⟩
  refine GoodsteinLevels.le_firstWitness fun s zero => ?_
  have length {m : ℕ} (w : Fin m → List (Fin k)) (bound : ∀ i, (w i).length ≤ i.val + 2)
      (bad : ∀ i j, i < j → ¬ (w i).Sublist (w j)) : m < s := by
    let v (i : ℕ) : List (Fin k) := if h : i < m then w ⟨i, h⟩ else []
    have old {i : ℕ} (h : i < m) : v i = w ⟨i, h⟩ := dite_eq_left h
    refine HigmanDescent.length_lt_of_term_eq_zero hk v (fun i hi => ?_) (fun i j hij hj => ?_) zero
    · rw [old hi]
      exact bound ⟨i, hi⟩
    · rw [old (hij.trans hj), old hj]
      exact bad _ _ hij
  have pos : 0 < s := length (m := 0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  have le : friedmanF k ≤ ((s - 1 : ℕ) : ℕ∞) := by
    rw [friedmanF, ite_eq_right (by omega : k ≠ 0)]
    apply supOf_le
    rintro m ⟨w, bound, bad⟩
    have := length w bound bad
    exact Nat.cast_le.mpr (by omega)
  calc friedmanF k + 1 ≤ ((s - 1 : ℕ) : ℕ∞) + 1 := add_le_add_left le 1
    _ = (s : ℕ) := by rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]

end Googology
