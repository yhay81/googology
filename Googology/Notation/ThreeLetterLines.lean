import Googology.Notation.HalesJewettBound
import Mathlib.Tactic.FinCases

/-!
# Monochromatic lines for four letters from a search with three letters

Two colors on the 81 words of length four over three letters always give a combinatorial line of
one color. This is checked by a backtracking search: color the words in a fixed order, and give up
as soon as a line has one color. With the order below 55 lines are enough, and no branch gets
through all 41 words. The order was found by a computer search.

Shelah's cube lemma, used once, gives a four-dimensional space on which the color does not notice
the change of the letter 3 into 2. There the fourth letter does not matter, so the line for three
letters is a line for four letters. The word length is a tower of twos of height below eleven.
-/

namespace Googology.ThreeLetterLines

open Combinatorics ShelahCube HalesJewettBound

/-! ## The search -/

/-- The words in the order of the search, as numbers in base three. Each one comes with the pairs of
earlier words that complete a line with it. -/
def steps : List (ℕ × List (ℕ × ℕ)) :=
  [(4, []), (40, []), (76, [(4, 40)]), (58, []), (31, [(4, 58)]), (67, [(58, 76)]), (55, []),
  (61, [(55, 58)]), (1, [(31, 61)]), (79, [(55, 67), (1, 40)]), (49, [(31, 40)]), (73, [(76,
  79)]), (28, [(1, 55)]), (52, [(28, 40)]), (37, [(1, 73)]), (46, [(28, 37), (49, 52)]), (19,
  [(46, 73), (49, 79)]), (7, [(1, 4)]), (43, [(7, 79), (37, 40)]), (13, [(40, 67)]), (25, [(52,
  79), (1, 13)]), (70, [(61, 79)]), (16, [(43, 70), (7, 25)]), (10, [(1, 19), (13, 16), (40,
  70)]), (72, []), (74, [(72, 73)]), (80, [(72, 76)]), (0, [(37, 74), (40, 80)]), (18, [(46,
  74), (49, 80)]), (20, [(18, 19), (0, 10)]), (77, [(74, 80)]), (50, [(20, 80)]), (23, [(50,
  77)]), (26, [(20, 23), (0, 13)]), (3, [(13, 23), (40, 77)]), (6, [(0, 3), (16, 26), (43,
  80)]), (8, [(6, 7), (0, 4)]), (24, [(25, 26), (52, 80)]), (62, [(0, 31)]), (21, [(18, 24),
  (49, 77)]), (12, [(3, 21), (0, 24)])]

/-- Does some coloring with two colors get through the list? The binary digits of P and N mark the
words that have the first and the second color. -/
def survives : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (x, ps) :: rest, P, N =>
    (ps.all fun q => !(P.testBit q.1 && P.testBit q.2)) && survives rest (P ||| 2 ^ x) N ||
    (ps.all fun q => !(N.testBit q.1 && N.testBit q.2)) && survives rest P (N ||| 2 ^ x)

private theorem mark {c : ℕ → Bool} {b : Bool} {P x : ℕ} (hP : ∀ y, P.testBit y = true → c y = b)
    (hx : c x = b) : ∀ y, (P ||| 2 ^ x).testBit y = true → c y = b := by
  intro y hy
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hy
  rcases hy with hy | hy
  · exact hP y hy
  · rw [← of_decide_eq_true hy]
    exact hx

theorem survives_of_coloring (c : ℕ → Bool) : ∀ {l P N},
    (∀ s ∈ l, ∀ q ∈ s.2, ¬(c q.1 = c s.1 ∧ c q.2 = c s.1)) →
    (∀ y, P.testBit y = true → c y = true) → (∀ y, N.testBit y = true → c y = false) →
    survives l P N = true
  | [], _, _, _, _, _ => rfl
  | (x, ps) :: rest, P, N, h, hP, hN => by
    have here : ∀ q ∈ ps, ¬(c q.1 = c x ∧ c q.2 = c x) := h (x, ps) List.mem_cons_self
    have later := fun s hs => h s (List.mem_cons_of_mem _ hs)
    have fits {b : Bool} {M : ℕ} (hM : ∀ y, M.testBit y = true → c y = b) (hx : c x = b) :
        (ps.all fun q => !(M.testBit q.1 && M.testBit q.2)) = true := by
      refine List.all_eq_true.mpr fun q hq => ?_
      rw [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_contra both
      simp only [not_or, Bool.not_eq_false] at both
      exact here q hq ⟨(hM _ both.1).trans hx.symm, (hM _ both.2).trans hx.symm⟩
    rw [survives, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    cases hx : c x with
    | true => exact .inl ⟨fits hP hx, survives_of_coloring c later (mark hP hx) hN⟩
    | false => exact .inr ⟨fits hN hx, survives_of_coloring c later hP (mark hN hx)⟩

/-- The three words, in this order, are the points of a line for the letters 0, 1 and 2. -/
def IsLine (a b d : ℕ) : Prop :=
  (∃ i : Fin 4, a / 3 ^ i.val % 3 ≠ b / 3 ^ i.val % 3) ∧
  ∀ i : Fin 4, (a / 3 ^ i.val % 3 = b / 3 ^ i.val % 3 ∧ b / 3 ^ i.val % 3 = d / 3 ^ i.val % 3) ∨
    (a / 3 ^ i.val % 3 = 0 ∧ b / 3 ^ i.val % 3 = 1 ∧ d / 3 ^ i.val % 3 = 2)

instance (a b d : ℕ) : Decidable (IsLine a b d) := by
  unfold IsLine
  infer_instance

theorem exists_line_of_coloring (c : ℕ → Bool) : ∃ a b d, IsLine a b d ∧ c a = c b ∧ c b = c d := by
  have lines : ∀ s ∈ steps, ∀ q ∈ s.2,
      IsLine s.1 q.1 q.2 ∨ IsLine q.1 s.1 q.2 ∨ IsLine q.1 q.2 s.1 := by decide +kernel
  have dead : survives steps 0 0 = false := by decide +kernel
  by_contra none
  have alive : survives steps 0 0 = true := by
    refine survives_of_coloring c (fun s hs q hq same => none ?_) (by simp) (by simp)
    rcases lines s hs q hq with h | h | h
    · exact ⟨_, _, _, h, same.1.symm, same.1.trans same.2.symm⟩
    · exact ⟨_, _, _, h, same.1, same.2.symm⟩
    · exact ⟨_, _, _, h, same.1.trans same.2.symm, same.2⟩
  exact Bool.false_ne_true (dead.symm.trans alive)

/-! ## Four letters -/

/-- A number in base three as a word of four letters. -/
def word (a : ℕ) (i : Fin 4) : Fin 4 := ⟨a / 3 ^ i.val % 3, by omega⟩

/-- A coloring of words of length four that does not notice the change of 3 into 2 has a line of
one color. -/
theorem exists_mono_of_insensitive (color : (Fin 4 → Fin 4) → Bool)
    (h : ∀ x, color (merge 2 3 ∘ x) = color x) :
    ∃ line : Subspace (Fin 1) (Fin 4) (Fin 4), line.IsMono color := by
  obtain ⟨a, b, d, ⟨⟨k, hk⟩, digits⟩, hab, hbd⟩ := exists_line_of_coloring fun a => color (word a)
  let line : Subspace (Fin 1) (Fin 4) (Fin 4) :=
    ⟨fun i => if a / 3 ^ i.val % 3 = b / 3 ^ i.val % 3 then .inl (word a i) else .inr 0,
      fun e => ⟨k, by rw [ite_eq_right hk, Subsingleton.elim e 0]⟩⟩
  have points : (line fun _ => 0) = word a ∧ (line fun _ => 1) = word b ∧
      (line fun _ => 2) = word d := by
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
      rcases digits i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      simp [line, Subspace.coe_apply, word, *]
  have last : color (line fun _ => 3) = color (line fun _ => 2) :=
    (insensitive_comp (by decide) h line fun _ => 3).symm
  refine ⟨line, color (word d), fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = fun _ => y := ⟨x 0, funext fun e => by rw [Subsingleton.elim e 0]⟩
  obtain ⟨p0, p1, p2⟩ := points
  fin_cases y
  · exact (congrArg color p0).trans (hab.trans hbd)
  · exact (congrArg color p1).trans hbd
  · exact congrArg color p2
  · exact last.trans (congrArg color p2)

/-- Words of this length have a line of one color. -/
theorem exists_mono_line {N : ℕ} (hN : size 4 2 = N) (color : (Fin N → Fin 4) → Bool) :
    ∃ line : Subspace (Fin 1) (Fin 4) (Fin N), line.IsMono color := by
  obtain ⟨outer, same⟩ := exists_insensitive 2 3 4 Bool N (by simpa using hN) color
  obtain ⟨inner, c, mono⟩ := exists_mono_of_insensitive (fun x => color (outer x)) same
  obtain ⟨line, value⟩ := exists_comp outer inner
  exact ⟨line, c, fun x => (congrArg color (value x)).trans (mono x)⟩

/-- Eleven twos make a smaller tower than ten threes. -/
theorem size_lt : size 4 2 < arrow3 2 10 := by
  have sixteen : arrow 2 2 3 = 16 := by
    norm_num [tower_succ, show arrow 2 2 0 = 1 by rw [arrow]]
  have h : 2 * size 4 2 + 8 + 1 ≤ arrow 2 2 11 := by
    simpa using size_le_tower (B := 8) (h := 3) (by rw [sixteen]; decide) (by rw [sixteen]; decide)
      4 0 (by decide)
  have towers : ∀ n, arrow 2 2 (n + 3) ≤ arrow3 2 (n + 2) := by
    intro n
    induction n with
    | zero => rw [sixteen, arrow3_two_succ, arrow3_one_arg]; decide
    | succ n ih =>
      rw [show n + 1 + 3 = n + 3 + 1 from rfl, tower_succ, arrow3_two_succ]
      exact (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) ih)
  have := towers 8
  simp only [Nat.reduceAdd] at this
  omega

end Googology.ThreeLetterLines
