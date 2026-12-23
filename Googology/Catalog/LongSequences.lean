import Googology.Graph.Attr
import Googology.Notation.WordSearch
import Mathlib.Data.List.Basic

/-!
# Friedman's long finite sequences

The objects here are words in a finite alphabet. At each position i, compare the block from i
through 2i to blocks starting later. Allowing a fourth letter takes the answer past Graham's number.
-/

namespace Googology

/-- The maximum length of a word on k letters in which no block from i through 2i occurs as a
subsequence of a block from j through 2j for i < j. Positions are one-based and both complete
blocks must fit inside the word. A subsequence may skip letters. Friedman calls this n(k) in
*Long Finite Sequences*, Journal of Combinatorial Theory A 95 (2001), pp. 102–144. -/
@[googol_node "Friedman's n({})"]
noncomputable def friedmanN : Fn := fun k => supOf fun m =>
  ∃ w : List (Fin k), w.length = m ∧ ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
    ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))

/-- Three copies of one letter fit. With four letters in the word the first two blocks nest. -/
@[googol_edge]
theorem friedmanN_one : friedmanN 1 = 3 := by
  change supOf _ = ((3 : ℕ) : ℕ∞)
  apply supOf_eq
  · exact ⟨[0, 0, 0], rfl, fun i j hi hij hj => by omega⟩
  · rintro m ⟨w, hw, bad⟩
    by_contra! h
    have eq : w = List.replicate m 0 :=
      List.eq_replicate_iff.mpr ⟨hw, fun _ _ => Subsingleton.elim ..⟩
    have no := bad 1 2 (by decide) (by decide) (by omega)
    rw [eq] at no
    simp [List.drop_replicate, List.take_replicate, Nat.min_eq_left (show 2 ≤ m by omega),
      Nat.min_eq_left (show 3 ≤ m - 1 by omega)] at no

/-- Friedman's word 12221111111 has eleven letters. A search through all words on two letters, which
stops at the first nested pair of blocks, closes before length twelve. -/
@[googol_edge]
theorem friedmanN_two : friedmanN 2 = 11 := by
  change supOf _ = ((11 : ℕ) : ℕ∞)
  apply supOf_eq
  · have good : WordSearch.Good 1 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] :=
      WordSearch.good_of_bounded (by decide +kernel)
    exact ⟨_, rfl, good⟩
  · rintro m ⟨w, rfl, good⟩
    exact WordSearch.length_le_of_closed (k := 1) le_rfl (by decide +kernel) good

end Googology
