import Googology.Catalog.FriedmanBounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Friedman's functions are strictly increasing

In each case one new object is put in front of a longest sequence, and the old sequence follows it
one step later.
-/

namespace Googology

/-- If every length for one supremum has its successor below another one, then the first supremum is
smaller, provided that the second one is finite. -/
theorem supOf_lt_of_succ_le {P : ℕ → Prop} {b : ℕ∞} (hb : b ≠ ⊤) (h0 : P 0)
    (h : ∀ m, P m → ((m + 1 : ℕ) : ℕ∞) ≤ b) : supOf P < b := by
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
  have pos := Nat.cast_le.mp (h 0 h0)
  refine (supOf_le (b := ((n - 1 : ℕ) : ℕ∞)) fun m hm => ?_).trans_lt
    (Nat.cast_lt.mpr (by omega))
  have := Nat.cast_le.mp (h m hm)
  exact Nat.cast_le.mpr (by omega)

/-- The tuple (1, 0, …, 0) comes first, and the old tuples follow with a new first entry 0. -/
@[googol_edge] theorem friedmanVector_strictMono : StrictMono friedmanVector := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have key : ∀ m, (∃ u : Fin m → Fin k → ℕ, (∀ i, ∑ j, u i j ≤ i.val + 1) ∧
      ∀ i j, i < j → ¬ (∀ s, u i s ≤ u j s)) →
        ((m + 1 : ℕ) : ℕ∞) ≤ friedmanVector (k + 1) := by
    rintro m ⟨u, bound, bad⟩
    refine le_supOf ⟨Fin.cons (Fin.cons 1 fun _ => 0) fun i => Fin.cons 0 (u i), ?_, ?_⟩
    · refine Fin.cases ?_ fun i => ?_
      · rw [Fin.cons_zero, Fin.sum_cons]
        simp
      · have := bound i
        rw [Fin.cons_succ, Fin.sum_cons, Fin.val_succ]
        omega
    · refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ h => by simpa using h 0
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h h' => bad i j (Fin.succ_lt_succ_iff.mp h) fun s => by simpa using h' s.succ
  have h0 : ∃ u : Fin 0 → Fin k → ℕ, (∀ i, ∑ j, u i j ≤ i.val + 1) ∧
      ∀ i j, i < j → ¬ (∀ s, u i s ≤ u j s) := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have lt := supOf_lt_of_succ_le (friedmanVector_finite (k + 1)) h0 key
  by_cases hk : k = 0
  · rw [show friedmanVector k = 0 from ite_eq_left hk]
    exact zero_le.trans_lt lt
  · rw [show friedmanVector k = _ from ite_eq_right hk]
    exact lt

/-- The word that consists of the new letter comes first. It is not part of a word on the old
letters. -/
@[googol_edge] theorem friedmanF_strictMono : StrictMono friedmanF := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have key : ∀ m, (∃ w : Fin m → List (Fin k), (∀ i, (w i).length ≤ i.val + 2) ∧
      ∀ i j, i < j → ¬ (w i).Sublist (w j)) → ((m + 1 : ℕ) : ℕ∞) ≤ friedmanF (k + 1) := by
    rintro m ⟨w, bound, bad⟩
    refine le_supOf ⟨Fin.cons [0] fun i => (w i).map Fin.succ, ?_, ?_⟩
    · refine Fin.cases (by simp) fun i => ?_
      have := bound i
      simp only [Fin.cons_succ, List.length_map, Fin.val_succ]
      omega
    · refine Fin.cases ?_ fun i => ?_ <;> refine Fin.cases ?_ fun j => ?_
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ h => by simp [Fin.succ_ne_zero] at h
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · intro h h'
        simp only [Fin.cons_succ] at h'
        obtain ⟨v, hv, e⟩ := List.sublist_map_iff.mp h'
        rw [← (Fin.succ_injective _).list_map e] at hv
        exact bad i j (Fin.succ_lt_succ_iff.mp h) hv
  have h0 : ∃ w : Fin 0 → List (Fin k), (∀ i, (w i).length ≤ i.val + 2) ∧
      ∀ i j, i < j → ¬ (w i).Sublist (w j) := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have lt := supOf_lt_of_succ_le (friedmanF_finite (k + 1)) h0 key
  by_cases hk : k = 0
  · rw [show friedmanF k = 0 from ite_eq_left hk]
    exact zero_le.trans_lt lt
  · rw [show friedmanF k = _ from ite_eq_right hk]
    exact lt

/-- With one more letter in front, block i is the old block i - 1 and one more letter behind it. If
one new block is part of another, then so are they without their last letters. -/
@[googol_edge] theorem friedmanM_strictMono : StrictMono friedmanM := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  by_cases hk : k = 0
  · subst hk
    refine lt_of_lt_of_le (b := ((1 : ℕ) : ℕ∞)) (by simp [friedmanM]) ?_
    exact le_supOf ⟨[0], rfl, fun i j _ _ _ => by omega⟩
  rw [show friedmanM k = _ from ite_eq_right hk]
  refine supOf_lt_of_succ_le (friedmanM_finite (k + 1)) ⟨[], rfl, fun i j _ _ _ => by omega⟩ ?_
  rintro m ⟨w, rfl, good⟩
  refine le_supOf ⟨0 :: w, by simp, fun i j hi hij hj sub => ?_⟩
  have block {i : ℕ} (hi : 2 ≤ i) (h : 2 * i ≤ w.length + 1) :
      (((0 :: w).drop (i - 1)).take (i + 1)).dropLast =
        (w.drop (i - 1 - 1)).take (i - 1 + 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show i + 2 - 1 = i + 1 from rfl, List.drop_succ_cons, List.dropLast_eq_take, List.take_take,
      List.length_take, List.length_drop]
    congr 1
    omega
  have := sub.reverse.tail.reverse
  rw [List.tail_reverse, List.tail_reverse, List.reverse_reverse, List.reverse_reverse] at this
  rw [block (by omega) (by omega), block (by omega) hj] at this
  exact good (i - 1) (j - 1) (by omega) (by omega) (by omega) this

end Googology
