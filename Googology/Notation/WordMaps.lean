import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Multiset.Count

/-!
# Maps between Friedman's word and tuple problems

Each map turns a bad sequence for one problem into a bad sequence for another, without making it
shorter. A tuple is written as a word that repeats letter j as often as coordinate j says. The
blocks from i through 2i of one word are themselves a sequence of words. A word that is only
restricted from position k on gets new letters at the positions before k.
-/

namespace Googology.WordMaps

/-- A tuple of natural numbers as a word, which contains the letter j exactly `u j` times. -/
noncomputable def spell {k : ℕ} (u : Fin k → ℕ) : List (Fin k) :=
  (∑ j, Multiset.replicate (u j) j).toList

theorem length_spell {k : ℕ} (u : Fin k → ℕ) : (spell u).length = ∑ j, u j := by
  simp [spell]

theorem le_of_spell_sublist {k : ℕ} {u v : Fin k → ℕ} (h : (spell u).Sublist (spell v))
    (j : Fin k) :
    u j ≤ v j := by
  have count (u : Fin k → ℕ) : (spell u).count j = u j := by
    simp [spell, ← Multiset.coe_count, Multiset.count_sum', Multiset.count_replicate]
  have := h.count_le j
  rwa [count, count] at this

/-- Regarding the letters as letters of a larger alphabet creates no new subsequences. -/
theorem sublist_of_map_castLE {k l : ℕ} (h : k ≤ l) {u v : List (Fin k)}
    (e : (u.map (Fin.castLE h)).Sublist (v.map (Fin.castLE h))) : u.Sublist v := by
  obtain ⟨u', hu, same⟩ := List.sublist_map_iff.mp e
  rwa [List.map_injective_iff.mpr (fun _ _ h => Fin.castLE_inj.mp h) same]

/-- The blocks of a word, followed by the beginnings of the last block, longest first. There are
m / 2 blocks and the last one has m / 2 + 1 letters, so the sequence is as long as the word. -/
theorem exists_words_of_blocks {k m : ℕ} (w : List (Fin k)) (hw : w.length = m)
    (bad : ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
      ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))) :
    ∃ v : Fin m → List (Fin k), (∀ i, (v i).length ≤ i.val + 2) ∧
      ∀ i j, i < j → ¬ (v i).Sublist (v j) := by
  let block (i : ℕ) := (w.drop (i - 1)).take (i + 1)
  have length {i : ℕ} (h : 0 < i) (h' : 2 * i ≤ m) : (block i).length = i + 1 := by
    simp only [block, List.length_take, List.length_drop]
    omega
  refine ⟨fun i => if i < m / 2 then block (i + 1) else (block (m / 2)).take (2 * (m / 2) - i),
    fun i => ?_, fun i j hij h => ?_⟩
  · dsimp only
    split_ifs with h
    · exact List.length_take_le _ _
    · exact (List.length_take_le _ _).trans (by omega)
  · dsimp only at h
    have hij : i.val < j.val := hij
    split_ifs at h with hi hj hj
    · exact bad _ _ (Nat.succ_pos _) (Nat.succ_lt_succ hij) (by omega) h
    · rcases Nat.lt_or_ge (i.val + 1) (m / 2) with hi' | hi'
      · exact bad _ _ (Nat.succ_pos _) hi' (by omega) (h.trans (List.take_sublist _ _))
      · have := h.length_le.trans (List.length_take_le _ _)
        rw [length (Nat.succ_pos _) (by omega)] at this
        omega
    · omega
    · have := h.length_le
      rcases Nat.eq_zero_or_pos (m / 2) with h0 | h0
      · omega
      · rw [List.length_take, List.length_take (l := block (m / 2)), length h0 (by omega)] at this
        omega

/-- Give the positions before k the letters 1, 2, …, k - 1 in this order. A block that starts at
such a position i ≥ 2 contains the letter i, and no later block does. The first block is the pair
1, 2, and the second block has nothing in front of its letter 2. -/
theorem exists_word_of_late {k m : ℕ} (hk : 3 ≤ k) (w : List (Fin 2)) (hw : w.length = m)
    (bad : ∀ i j : ℕ, k ≤ i → i < j → 2 * j ≤ m →
      ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))) :
    ∃ v : List (Fin k), v.length = m ∧ ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
      ¬ ((v.drop (i - 1)).take (i + 1)).Sublist ((v.drop (j - 1)).take (j + 1)) := by
  let letter (q : ℕ) : Fin k :=
    if h : q + 1 < k then ⟨q + 1, h⟩ else (w.getD q 0).castLE (by omega)
  have block {i : ℕ} (hi : 0 < i) (h : 2 * i ≤ m) :
      (((List.range m).map letter).drop (i - 1)).take (i + 1) =
        (List.range' (i - 1) (i + 1)).map letter := by
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      simp
  refine ⟨(List.range m).map letter, by simp, fun i j hi hij hj h => ?_⟩
  rw [block hi (by omega), block (by omega) hj] at h
  rcases Nat.lt_or_ge i k with small | large
  · -- The letter p + 1 at position p occurs nowhere after that, for 1 ≤ p.
    have once {p q : ℕ} (hp : 1 ≤ p) (hp' : p + 1 < k) (hpq : p < q) : letter q ≠ letter p := by
      intro e
      have e := congrArg Fin.val e
      simp only [letter, hp', dite_true] at e
      split_ifs at e
      · simp only at e; omega
      · simp only [Fin.val_castLE] at e
        have := (w.getD q 0).isLt
        omega
    have absent {p n : ℕ} {s : ℕ} (hp : 1 ≤ p) (hp' : p + 1 < k) (hs : p < s) :
        letter p ∉ (List.range' s n).map letter := by
      intro mem
      obtain ⟨q, hq, e⟩ := List.mem_map.mp mem
      exact once hp hp' (hs.trans_le (List.mem_range'_1.mp hq).1) e
    rcases Nat.lt_or_ge i 2 with one | two
    · obtain rfl : i = 1 := by omega
      have h : [letter 0, letter 1].Sublist ((List.range' (j - 1) (j + 1)).map letter) := h
      rcases Nat.lt_or_ge j 3 with two | three
      · obtain rfl : j = 2 := by omega
        rcases List.sublist_cons_iff.mp (show [letter 0, letter 1].Sublist
          (letter 1 :: (List.range' 2 2).map letter) from h) with h | ⟨r, hr, h⟩
        · exact absent le_rfl (by omega) (by decide) (h.subset (by simp))
        · rw [List.cons.injEq] at hr
          have := congrArg Fin.val hr.1
          simp [letter, show 1 < k by omega, show 2 < k by omega] at this
      · exact absent le_rfl (by omega) (by omega : 1 < j - 1) (h.subset (by simp))
    · exact absent (p := i - 1) (by omega) (by omega) (by omega : i - 1 < j - 1)
        (h.subset (List.mem_map_of_mem (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)))
  · -- From position k on the letters are the old ones.
    refine bad i j large hij hj ?_
    have old {i : ℕ} (hi : k ≤ i) (h : 2 * i ≤ m) : ((List.range' (i - 1) (i + 1)).map letter) =
        ((w.drop (i - 1)).take (i + 1)).map (Fin.castLE (by omega)) := by
      apply List.ext_getElem
      · simp; omega
      · intro n h1 h2
        simp only [List.length_map, List.length_range'] at h1
        have far : ¬ i - 1 + n + 1 < k := by omega
        have inside : i - 1 + n < w.length := by omega
        simp [letter, far, inside]
    rw [old large (by omega), old (by omega) hj] at h
    exact sublist_of_map_castLE _ h

end Googology.WordMaps
