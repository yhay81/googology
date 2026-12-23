import Googology.Notation.RunWord
import Mathlib.Algebra.BigOperators.Fin

/-!
# Any sequence of tuples as a two-letter word

`Googology.RunWord` writes k-tuples between runs of a letter. The run has to be longer than 3k
letters, and we take 3k + 1. Then the period for a tuple with sum s has at least 4k + 3 + s letters.
Two periods together fill the positions from f to 2f. Tuple p has a sum of at most p + 1, and the
starting position 8k + 9 leaves just enough room for that.
-/

namespace Googology.TupleWord

open BlockWord WordStages RunWord

/-- A bad sequence of k-tuples in which tuple i has a sum of at most i (counted from one) gives a
two-letter word that is at least as long. Its blocks are good from position 8k + 9 on. -/
theorem exists_word {k m : ℕ} (hk : 0 < k) (u : Fin m → Fin k → ℕ)
    (bound : ∀ i, ∑ j, u i j ≤ i.val + 1) (bad : ∀ i j, i < j → ¬ ∀ s, u i s ≤ u j s) :
    ∃ l, m ≤ l ∧ ∃ w : List (Fin 2), w.length = l ∧ ∀ i j : ℕ, 8 * k + 9 ≤ i → i < j → 2 * j ≤ l →
      ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, le_rfl, [], rfl, fun i j _ _ hj => by omega⟩
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' hm
  -- After the last tuple we fill up with zeros.
  let z : ℕ → List ℕ := fun p =>
    if h : p < P + 1 then List.ofFn (u ⟨p, h⟩) else List.replicate k 0
  have len : ∀ p, (z p).length = k := fun p => by
    simp only [z]
    split_ifs <;> simp
  have sum : ∀ p, (z p).sum ≤ p + 1 := fun p => by
    simp only [z]
    split_ifs with h
    · rw [List.sum_ofFn]
      exact bound ⟨p, h⟩
    · simp
  have room := add_le_start (f₀ := 8 * k + 9) (f₁ := 12 * k + 14) (d := 4 * k + 5) (by omega)
    (by omega) (by omega)
  have mono : StrictMono (start (8 * k + 9) (12 * k + 14)) := strictMono_nat_of_lt_succ fun p => by
    have := room p
    omega
  obtain ⟨C, H, lenP, hC⟩ := exists_parts (b := 3 * k + 1) (f₀ := 8 * k + 9)
      (f₁ := 12 * k + 14) hk z len fun p => by
    have := room p
    have := sum p
    omega
  obtain ⟨x, -, hx, good⟩ := RunWord.exists_word H (by omega) (P := P) lenP (fun r s hrs hs h => by
    have h := forall₂_of_parts hC len h
    simp only [z, show r < P + 1 by omega, show s < P + 1 by omega, dite_true,
      List.forall₂_iff_get, List.length_ofFn, List.get_ofFn] at h
    exact bad ⟨r, by omega⟩ ⟨s, by omega⟩ hrs fun c => h.2 c c.isLt c.isLt) fun _ => 1
  have letters := letters_of_parts hC mono lenP hx
  have long : P + (8 * k + 9) ≤ start (8 * k + 9) (12 * k + 14) P := mono.add_le_nat P 0
  generalize start (8 * k + 9) (12 * k + 14) P = l at *
  -- Rename the letters one and two to zero and one.
  let g : Fin 4 → Fin 2 := fun c => if c = 2 then 1 else 0
  let g' : Fin 2 → Fin 4 := fun c => if c = 0 then 1 else 2
  have back : ∀ i, 8 * k + 9 ≤ i → ((block x i).map g).map g' = block x i := fun i hi => by
    rw [block, List.map_map, List.map_map]
    refine List.map_congr_left fun n hn => ?_
    rw [List.mem_range'_1] at hn
    rcases letters n (by omega) with h | h <;> simp [g, g', h]
  have cut : ∀ i, 0 < i → 2 * i ≤ l →
      ((((List.range' 1 l).map x).map g).drop (i - 1)).take (i + 1) = (block x i).map g :=
    fun i h₁ h₂ => by rw [← List.map_drop, ← List.map_take, take_drop_word x h₁ h₂]
  refine ⟨l, by omega, ((List.range' 1 l).map x).map g, by simp,
    fun i j hi hij hj h => good i j hi hij (by omega) ?_⟩
  rw [cut i (by omega) (by omega), cut j (by omega) hj] at h
  simpa only [back i hi, back j (by omega)] using h.map g'

end Googology.TupleWord
