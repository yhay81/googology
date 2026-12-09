import Googology.Graph.Attr
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases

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

/-- A block of a prefix is a block of the whole word, as long as the block ends inside the prefix. -/
theorem friedmanN_block_take {l : List (Fin 2)} {i n : ℕ} (hi : 0 < i) (h : 2 * i ≤ n) :
    ((l.take n).drop (i - 1)).take (i + 1) = (l.drop (i - 1)).take (i + 1) := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Twelve letters always contain a block that occurs as a subsequence of a later block. -/
theorem friedmanN_no_twelve : ∀ v : Fin 12 → Fin 2, ∃ i j : Fin 12,
    0 < (i : ℕ) ∧ (i : ℕ) < (j : ℕ) ∧ 2 * (j : ℕ) ≤ 12 ∧
      List.Sublist (((List.ofFn v).drop ((i : ℕ) - 1)).take ((i : ℕ) + 1))
        (((List.ofFn v).drop ((j : ℕ) - 1)).take ((j : ℕ) + 1)) := by
  -- The statement is decidable; its 4096 words make the evaluation deep but not long.
  decide

/-- `01110000000` is legal and every word of length twelve is not, so the maximum is eleven. -/
@[googol_edge "Friedman, Long Finite Sequences, Theorem 1.6. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanN_two : friedmanN 2 = 11 := by
  change supOf _ = ((11 : ℕ) : ℕ∞)
  apply supOf_eq
  · refine ⟨[0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], rfl, ?_⟩
    intro i j hi hij hj
    have hj5 : j ≤ 5 := by omega
    interval_cases j <;> interval_cases i <;> decide
  · rintro m ⟨w, hw, bad⟩
    by_contra! h
    have h12 : 12 ≤ m := by omega
    have hlen : 12 ≤ w.length := by omega
    -- The first twelve letters of a legal word are legal as well: their blocks are blocks of `w`.
    set v : Fin 12 → Fin 2 := fun i => w.get ⟨(i : ℕ), by have := i.isLt; omega⟩ with hv
    have hofn : List.ofFn v = w.take 12 := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hlen]
      · intro n h1 h2
        rw [List.getElem_ofFn]
        simp only [hv, List.getElem_take]
        simp
    obtain ⟨i, j, hi, hij, hj2, hsub⟩ := friedmanN_no_twelve v
    rw [hofn] at hsub
    have hbi : ((w.take 12).drop ((i : ℕ) - 1)).take ((i : ℕ) + 1) =
        (w.drop ((i : ℕ) - 1)).take ((i : ℕ) + 1) := friedmanN_block_take (by omega) (by omega)
    have hbj : ((w.take 12).drop ((j : ℕ) - 1)).take ((j : ℕ) + 1) =
        (w.drop ((j : ℕ) - 1)).take ((j : ℕ) + 1) := friedmanN_block_take (by omega) (by omega)
    rw [hbi, hbj] at hsub
    exact absurd hsub (bad (i : ℕ) (j : ℕ) hi hij (by omega))

end Googology
