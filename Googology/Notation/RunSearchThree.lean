import Googology.Notation.RunSearch

/-!
# The longest word without nested blocks from position 3 on

Friedman's m(3) is 199. The search of `RunSearch` shows that no good word has 200 letters. It is
divided by the first letters of the word, so that the kernel does not have to keep the whole search
in memory at once. A part is written as the lengths of the runs of these letters, which are counted
from position 3. The names of the two letters do not matter, so the first of them is always `true`.
-/

namespace Googology.RunSearch

/-- The word with the run lengths `l` that starts with `true`. -/
def word (l : List ℕ) : List Bool := spell true (l.foldr .cons .nil)

/-- The search finds no word of 200 letters that has one of the words `l` from position 3 on. -/
abbrev AllEnd (l : List (List ℕ)) : Prop := (l.all fun p => search 3 100 (word p)) = true

private def part1 : List (List ℕ) :=
  [[4], [3, 1], [2, 1, 3], [2, 1, 2, 1]]

private def part2 : List (List ℕ) :=
  [[2, 1, 1, 2, 2], [2, 1, 1, 2, 1, 1]]

private def part3 : List (List ℕ) :=
  [[2, 1, 1, 3, 1]]

private def part4 : List (List ℕ) :=
  [[2, 1, 1, 4]]

private def part5 : List (List ℕ) :=
  [[2, 2]]

private def part6 : List (List ℕ) :=
  [[1, 1, 4], [1, 1, 3, 1]]

private def part7 : List (List ℕ) :=
  [[1, 1, 2, 1, 1], [1, 1, 2, 2], [1, 1, 1, 1, 2]]

private def part8 : List (List ℕ) :=
  [[1, 1, 1, 2, 5]]

private def part9 : List (List ℕ) :=
  [[1, 1, 1, 2, 4, 1]]

private def part10 : List (List ℕ) :=
  [[1, 1, 1, 2, 3, 1, 1], [1, 1, 1, 2, 3, 4, 2], [1, 1, 1, 2, 3, 5, 1], [1, 1, 1, 2, 3, 6, 2],
    [1, 1, 1, 2, 3, 7, 1], [1, 1, 1, 2, 3, 8, 2], [1, 1, 1, 2, 3, 9, 3],
    [1, 1, 1, 2, 3, 9, 2, 1], [1, 1, 1, 2, 3, 9, 1, 1, 1]]

private def part11 : List (List ℕ) :=
  [[1, 1, 1, 2, 3, 9, 1, 20, 2], [1, 1, 1, 2, 3, 9, 1, 20, 1, 1]]

private def part12 : List (List ℕ) :=
  [[1, 1, 1, 2, 3, 9, 1, 21, 1]]

private def part13 : List (List ℕ) :=
  [[1, 1, 1, 2, 3, 9, 1, 22]]

private def part14 : List (List ℕ) :=
  [[1, 1, 1, 2, 3, 10]]

private def part15 : List (List ℕ) :=
  [[1, 1, 1, 3, 4]]

private def part16 : List (List ℕ) :=
  [[1, 1, 1, 3, 3, 1], [1, 1, 1, 3, 2, 1, 1]]

private def part17 : List (List ℕ) :=
  [[1, 1, 1, 3, 2, 2, 10], [1, 1, 1, 3, 2, 2, 9, 1]]

private def part18 : List (List ℕ) :=
  [[1, 1, 1, 3, 2, 2, 8, 1, 1], [1, 1, 1, 3, 2, 2, 8, 2], [1, 1, 1, 4, 3]]

private def part19 : List (List ℕ) :=
  [[1, 1, 1, 4, 2, 1], [1, 1, 1, 4, 1, 1, 1]]

private def part20 : List (List ℕ) :=
  [[1, 1, 1, 4, 1, 2]]

private def part21 : List (List ℕ) :=
  [[1, 1, 1, 5]]

private def part22 : List (List ℕ) :=
  [[1, 2, 3], [1, 2, 2, 1]]

private def part23 : List (List ℕ) :=
  [[1, 2, 1, 1, 5], [1, 2, 1, 1, 4, 1, 12]]

private def part24 : List (List ℕ) :=
  [[1, 2, 1, 1, 4, 1, 11, 1]]

private def part25 : List (List ℕ) :=
  [[1, 2, 1, 1, 4, 1, 10, 1, 1]]

private def part26 : List (List ℕ) :=
  [[1, 2, 1, 1, 4, 1, 10, 2], [1, 2, 1, 1, 4, 1, 3, 1], [1, 2, 1, 1, 4, 1, 2, 2],
    [1, 2, 1, 1, 4, 1, 1, 1], [1, 2, 1, 1, 4, 3], [1, 2, 1, 1, 3, 2], [1, 2, 1, 1, 2, 1]]

private def part27 : List (List ℕ) :=
  [[1, 2, 1, 1, 1, 2], [1, 2, 1, 2], [1, 3, 2], [1, 3, 1, 1]]

private def part28 : List (List ℕ) :=
  [[1, 4, 1]]

private def part29 : List (List ℕ) :=
  [[1, 5]]

private theorem part1_ends : AllEnd part1 := by decide +kernel

private theorem part2_ends : AllEnd part2 := by decide +kernel

private theorem part3_ends : AllEnd part3 := by decide +kernel

private theorem part4_ends : AllEnd part4 := by decide +kernel

private theorem part5_ends : AllEnd part5 := by decide +kernel

private theorem part6_ends : AllEnd part6 := by decide +kernel

private theorem part7_ends : AllEnd part7 := by decide +kernel

private theorem part8_ends : AllEnd part8 := by decide +kernel

private theorem part9_ends : AllEnd part9 := by decide +kernel

private theorem part10_ends : AllEnd part10 := by decide +kernel

private theorem part11_ends : AllEnd part11 := by decide +kernel

private theorem part12_ends : AllEnd part12 := by decide +kernel

private theorem part13_ends : AllEnd part13 := by decide +kernel

private theorem part14_ends : AllEnd part14 := by decide +kernel

private theorem part15_ends : AllEnd part15 := by decide +kernel

private theorem part16_ends : AllEnd part16 := by decide +kernel

private theorem part17_ends : AllEnd part17 := by decide +kernel

private theorem part18_ends : AllEnd part18 := by decide +kernel

private theorem part19_ends : AllEnd part19 := by decide +kernel

private theorem part20_ends : AllEnd part20 := by decide +kernel

private theorem part21_ends : AllEnd part21 := by decide +kernel

private theorem part22_ends : AllEnd part22 := by decide +kernel

private theorem part23_ends : AllEnd part23 := by decide +kernel

private theorem part24_ends : AllEnd part24 := by decide +kernel

private theorem part25_ends : AllEnd part25 := by decide +kernel

private theorem part26_ends : AllEnd part26 := by decide +kernel

private theorem part27_ends : AllEnd part27 := by decide +kernel

private theorem part28_ends : AllEnd part28 := by decide +kernel

private theorem part29_ends : AllEnd part29 := by decide +kernel

/-- The first letters that divide the search. They were chosen by running the search outside Lean
and dividing a part again while it was too large. -/
private def parts : List (List ℕ) :=
  [part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12,
    part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23,
    part24, part25, part26, part27, part28, part29].flatten

/-- Every way to choose the first letters gives a nested pair of blocks or a word in `parts`. -/
private theorem parts_cover : covered 3 100 (parts.map word) 40 [true] = true := by decide +kernel

private theorem parts_end : ∀ p ∈ parts.map word, Ends 3 100 p := by
  have ends {l : List (List ℕ)} (h : AllEnd l) : ∀ p ∈ l, Ends 3 100 (word p) :=
    fun p hp => ends_of_search (by decide) (List.all_eq_true.mp h p hp)
  simp only [parts, List.forall_mem_map, List.forall_mem_flatten, List.forall_mem_cons]
  exact ⟨ends part1_ends, ends part2_ends, ends part3_ends, ends part4_ends, ends part5_ends,
    ends part6_ends, ends part7_ends, ends part8_ends, ends part9_ends, ends part10_ends,
    ends part11_ends, ends part12_ends, ends part13_ends, ends part14_ends, ends part15_ends,
    ends part16_ends, ends part17_ends, ends part18_ends, ends part19_ends, ends part20_ends,
    ends part21_ends, ends part22_ends, ends part23_ends, ends part24_ends, ends part25_ends,
    ends part26_ends, ends part27_ends, ends part28_ends, ends part29_ends, by simp⟩

/-- A good word on two letters has at most 199 letters. -/
theorem length_le_of_good {w : List (Fin 2)} (hw : Good 3 w) : w.length ≤ 199 := by
  by_contra hl
  -- Rename the letters so that the letter at position 3 is `true`.
  let a := w[2]'(by omega)
  have hg : Good 3 (w.map fun x => decide (x = a)) :=
    hw.map _ (fun b => bif b then a else 1 - a) (by generalize a = a; revert a; decide)
  have := ends_of_covered (by decide) parts_end parts_cover _ hg
    ⟨(w.drop 3).map fun x => decide (x = a), by
      change _ = (w.map _).drop 2
      rw [← List.map_drop, List.drop_eq_getElem_cons (by omega : 2 < w.length), List.map_cons,
        decide_eq_true rfl]
      rfl⟩
  rw [List.length_map] at this
  omega

/-- A good word with 199 letters. -/
theorem exists_good : ∃ w : List (Fin 2), w.length = 199 ∧ Good 3 w := by
  have hg : Good 3 (word [3, 1, 1, 3, 3, 2, 10, 1, 23, 49, 97, 2, 4]) :=
    good_of_allApart (by decide +kernel)
  exact ⟨_, by rw [List.length_map]; decide +kernel,
    hg.map (fun b => bif b then 0 else 1) (· = 0) (by decide)⟩

end Googology.RunSearch
