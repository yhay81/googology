import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Searching for the longest word without nested blocks

Friedman's n(2) and m(k) ask for the longest word on two letters in which no block from `i` through
`2i` is a subsequence of a later block from `j` through `2j`. A prefix of such a word is again such a
word, so a search that adds one letter at a time and stops at the first nested pair of blocks finds
all of them.

The search keeps the word reversed. Then a new letter goes to the front, and the newest block is an
initial segment.
-/

namespace Googology.WordSearch

/-- No block from `i` through `2i` with `k ≤ i` is a subsequence of a later block of `w`. -/
def Good (k : ℕ) (w : List (Fin 2)) : Prop :=
  ∀ i j : ℕ, k ≤ i → i < j → 2 * j ≤ w.length →
    ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))

/-- `starts x n y` tests whether the first `n` letters of `x` are a subsequence of `y`, matching each
letter at its first possible place. -/
def starts : List (Fin 2) → ℕ → List (Fin 2) → Bool
  | _, 0, _ => true
  | [], _ + 1, _ => true
  | _ :: _, _ + 1, [] => false
  | a :: x, n + 1, b :: y =>
    match Nat.beq a.val b.val with
    | true => starts x n y
    | false => starts (a :: x) (n + 1) y

theorem sublist_of_starts : ∀ {y x : List (Fin 2)} {n : ℕ}, starts x n y = true →
    (x.take n).Sublist y
  | _, _, 0, _ => by simp
  | _, [], _ + 1, _ => by simp
  | [], _ :: _, _ + 1, h => by simp [starts] at h
  | b :: y, a :: x, n + 1, h => by
    rw [starts] at h
    split at h
    · next hab =>
      rw [Fin.ext (Nat.eq_of_beq_eq_true hab), List.take_succ_cons]
      exact (sublist_of_starts h).cons_cons b
    · exact (sublist_of_starts h).cons b

/-- In the reversed word `r` of length `2j`, one of the blocks that start at `j - n, …, j - 1` is a
subsequence of the block that starts at `j`. The earliest block is the shortest and comes first. -/
def nested (r : List (Fin 2)) (j : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => starts (r.drop (2 * (n + 1))) (j - n) (r.take (j + 1)) || nested r j n

/-- The reversed word `r` of length `m` ends in a block that contains an earlier one. -/
def bad (k : ℕ) (r : List (Fin 2)) (m : ℕ) : Bool :=
  m % 2 == 0 && nested r (m / 2) (m / 2 - k)

/-- Every way to add letters to the reversed word `r` of length `N - fuel` runs into a nested pair
of blocks before the length exceeds `N`. -/
def closed (k N : ℕ) : ℕ → List (Fin 2) → Bool
  | 0, _ => false
  | fuel + 1, r =>
    (bad k (0 :: r) (N - fuel) || closed k N fuel (0 :: r)) &&
    (bad k (1 :: r) (N - fuel) || closed k N fuel (1 :: r))

theorem exists_of_nested {r : List (Fin 2)} {j : ℕ} : ∀ {n : ℕ}, n ≤ j → nested r j n = true →
    ∃ i, j - n ≤ i ∧ i < j ∧ ((r.drop (2 * (j - i))).take (i + 1)).Sublist (r.take (j + 1))
  | 0, _, h => by simp [nested] at h
  | n + 1, hn, h => by
    rw [nested, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨j - (n + 1), le_rfl, by omega, ?_⟩
      rw [show j - (j - (n + 1)) = n + 1 by omega, show j - (n + 1) + 1 = j - n by omega]
      exact sublist_of_starts h
    · obtain ⟨i, h1, h2, h3⟩ := exists_of_nested (by omega) h
      exact ⟨i, by omega, h2, h3⟩

/-- A block of `u ++ s` that ends inside `u`, read backwards. -/
private theorem reverse_block {r s : List (Fin 2)} {i : ℕ} (hi : 1 ≤ i) (h : 2 * i ≤ r.length) :
    (((r.reverse ++ s).drop (i - 1)).take (i + 1)).reverse =
      (r.drop (r.length - 2 * i)).take (i + 1) := by
  rw [List.drop_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (by simp; omega)]
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_reverse, List.getElem_take, List.getElem_drop, List.length_take,
      List.length_drop, List.length_reverse]
    congr 1
    simp at h1 h2
    omega

/-- A good word has no prefix that the search rejects. -/
theorem not_bad_of_good {k : ℕ} (hk : 1 ≤ k) {r s : List (Fin 2)}
    (h : Good k (r.reverse ++ s)) : bad k r r.length = false := by
  by_contra hb
  rw [Bool.not_eq_false, bad, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨heven, hn⟩ := hb
  obtain ⟨i, hki, hij, hsub⟩ := exists_of_nested (Nat.sub_le _ _) hn
  have hj : 2 * (r.length / 2) = r.length := by omega
  refine h i (r.length / 2) (by omega) hij (by simp; omega) (List.reverse_sublist.mp ?_)
  rw [reverse_block (by omega) (by omega), reverse_block (by omega) (by omega), hj, Nat.sub_self,
    List.drop_zero]
  rwa [show r.length - 2 * i = 2 * (r.length / 2 - i) by omega]

/-- When the search closes, it bounds the length of every good word that starts with `r`. -/
theorem length_lt_of_closed {k N : ℕ} (hk : 1 ≤ k) : ∀ {fuel : ℕ} {r s : List (Fin 2)},
    r.length + fuel = N → closed k N fuel r = true → Good k (r.reverse ++ s) → s.length < fuel
  | 0, _, _, _, h, _ => by simp [closed] at h
  | fuel + 1, _, [], _, _, _ => by simp
  | fuel + 1, r, a :: s, hN, h, hg => by
    have hg' : Good k ((a :: r).reverse ++ s) := by simpa using hg
    have hlen : (a :: r).length = N - fuel := by rw [List.length_cons]; omega
    have hb := not_bad_of_good hk hg'
    rw [hlen] at hb
    rw [closed, Bool.and_eq_true] at h
    have both : ∀ c : Fin 2,
        (bad k (c :: r) (N - fuel) || closed k N fuel (c :: r)) = true := by
      rw [Fin.forall_fin_two]
      exact h
    have hc := both a
    rw [hb, Bool.false_or] at hc
    simpa using length_lt_of_closed hk (by rw [List.length_cons]; omega) hc hg'

/-- The search from the empty word bounds the length of all good words. -/
theorem length_le_of_closed {k n : ℕ} (hk : 1 ≤ k) (h : closed k (n + 1) (n + 1) [] = true)
    {w : List (Fin 2)} (hw : Good k w) : w.length ≤ n :=
  Nat.le_of_lt_succ (length_lt_of_closed hk (r := []) (by simp) h hw)

/-- To check that a word is good, only finitely many pairs of blocks matter. -/
theorem good_of_bounded {k : ℕ} {w : List (Fin 2)}
    (h : ∀ j < w.length / 2 + 1, ∀ i < j, k ≤ i →
      ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))) : Good k w :=
  fun i j hi hij hj => h j (by omega) i hij hi

end Googology.WordSearch
