import Googology.Catalog.LongSequences
import Googology.Catalog.Trees
import Googology.Notation.BadSequence
import Googology.Notation.BinaryArrow
import Googology.Notation.CombTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Friedman’s finite word and tuple problems

The length of a sequence depends on which earlier objects can embed in later ones.
-/

namespace Googology

/-- In Friedman's m(k), compare complete blocks from i through 2i only at starting
positions i ≥ k. Both blocks belong to one word on two letters. The answer is the
maximum word length. We extend the positive arguments by m(0) = 0. -/
@[googol_node "Friedman’s m({})"]
noncomputable def friedmanM : Fn := fun k => if k = 0 then 0 else supOf fun m =>
  ∃ w : List (Fin 2), w.length = m ∧ ∀ i j : ℕ, k ≤ i → i < j → 2 * j ≤ m →
    ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))

/-- Friedman's F(k) measures a sequence of whole words on k letters. Word i has
length at most i + 1, starting at i = 1. No earlier word may be a subsequence of
a later word. The paper treats positive k. We set F(0) = 0. -/
@[googol_node "Friedman’s F({})"]
noncomputable def friedmanF : Fn := fun k => if k = 0 then 0 else supOf fun m =>
  ∃ w : Fin m → List (Fin k), (∀ i, (w i).length ≤ i.val + 2) ∧
    ∀ i j, i < j → ¬ (w i).Sublist (w j)

/-- The longest bad sequence of k-tuples of natural numbers with the sum of tuple i
at most i (first index 1). Bad means that no earlier tuple is coordinatewise at most
a later tuple. This is fₖ(1) in §2 of Long Finite Sequences, extended by zero at k = 0. -/
@[googol_node "Friedman’s fₖ(1), k = {}"]
noncomputable def friedmanVector : Fn := fun k => if k = 0 then 0 else supOf fun m =>
  ∃ u : Fin m → Fin k → ℕ, (∀ i, ∑ j, u i j ≤ i.val + 1) ∧
    ∀ i j, i < j → ¬ (∀ s, u i s ≤ u j s)

/-- Friedman's first lower bound for the three-letter word problem, A₇(184), from
Theorem 4.7. The paper starts with A₁(n) = 2n, so the arrow rank here is six. -/
@[googol_node "Friedman’s A₇(184) bound"]
def friedmanAnalyticBound : Num := (arrow 2 6 184 : ℕ)

/-- The improved lower bound A₇₁₉₈(158386) for n(3) in Theorem 6.8. Dougherty's computed
binary words give Friedman the long special sequence used to obtain this bound. -/
@[googol_node "Friedman–Dougherty A₇₁₉₈(158386) bound"]
def doughertyBound : Num := (arrow 2 7197 158386 : ℕ)

/-- The explicit lower bound A₅(118) for the binary block problem m(83), Theorem 6.7. -/
@[googol_node "Friedman’s A₅(118) bound"]
def friedmanBinaryBound : Num := (arrow 2 4 118 : ℕ)

@[googol_edge] theorem friedmanM_one_eq_n_two : friedmanM 1 = friedmanN 2 := rfl

@[googol_edge] theorem friedmanM_mono : Monotone friedmanM := by
  intro k l h
  by_cases hk : k = 0
  · simp [hk, friedmanM]
  have hl : l ≠ 0 := by omega
  simp only [friedmanM, ite_eq_right hk, ite_eq_right hl]
  apply supOf_le
  rintro m ⟨w, hw, bad⟩
  exact le_supOf ⟨w, hw, fun i j hi => bad i j (h.trans hi)⟩

@[googol_edge] theorem friedmanBinary_lt_analytic : friedmanBinaryBound < friedmanAnalyticBound :=
  Nat.cast_lt.mpr (((binaryArrow_strict 4) (by decide : 118 < 184)).trans_le
    ((binaryArrow_rank_mono 184) (by decide : 4 ≤ 6)))

@[googol_edge] theorem friedmanAnalytic_lt_dougherty : friedmanAnalyticBound < doughertyBound :=
  Nat.cast_lt.mpr (((binaryArrow_strict 6) (by decide : 184 < 158386)).trans_le
    ((binaryArrow_rank_mono 158386) (by decide : 6 ≤ 7197)))

@[googol_edge] theorem friedmanAnalytic_finite : friedmanAnalyticBound ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem doughertyBound_finite : doughertyBound ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem friedmanBinary_finite : friedmanBinaryBound ≠ ⊤ := ENat.natCast_ne_top _

/-- Friedman's four-letter estimate uses his diagonal A(n) = Aₙ(n). Iterate A from 1
exactly A(187196) times. This chooses the explicit witness 187196 in his 2006 account. -/
@[googol_node "Friedman’s iterated bound for n(4)"]
def friedmanFourBound : Num :=
  let A := fun n => arrow 2 (n - 1) n
  ((A^[A 187196] 1 : ℕ) : ℕ∞)

@[googol_edge] theorem friedmanFour_finite : friedmanFourBound ≠ ⊤ := ENat.natCast_ne_top _

/-- Every fₖ(1) is finite, because Dickson's lemma rules out an infinite bad sequence of tuples
and the bound on the sums leaves finitely many candidates at each position. -/
@[googol_edge]
theorem friedmanVector_finite : Fn.AllFinite friedmanVector := by
  intro k
  by_cases hk : k = 0
  · simp [hk, friedmanVector]
  simp only [friedmanVector, ite_eq_right hk]
  refine BadSequence.supOf_ne_top (S := fun i => {v : Fin k → ℕ | ∑ s, v s ≤ i + 1})
    wellQuasiOrdered_le fun i =>
      (Set.Finite.pi' fun _ => Set.finite_Iic (i + 1)).subset fun v hv s => ?_
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hv

/-- Every F(k) is finite, because Higman's lemma rules out an infinite bad sequence of words and
the length bound leaves finitely many candidates at each position. -/
@[googol_edge]
theorem friedmanF_finite : Fn.AllFinite friedmanF := by
  intro k
  by_cases hk : k = 0
  · simp [hk, friedmanF]
  simp only [friedmanF, ite_eq_right hk]
  exact BadSequence.supOf_ne_top (S := fun i => {w : List (Fin k) | w.length ≤ i + 2})
    BadSequence.wellQuasiOrdered_sublist fun i => List.finite_length_le _ _

/-- Every m(k) is finite, because the blocks of one long word, taken from position k onwards, form a
bad sequence of words whose length Higman's lemma and Kőnig's lemma bound. -/
@[googol_edge]
theorem friedmanM_finite : Fn.AllFinite friedmanM := by
  intro k
  by_cases hk : k = 0
  · simp [hk, friedmanM]
  simp only [friedmanM, ite_eq_right hk]
  obtain ⟨N, hN⟩ := BadSequence.exists_length_bound
    (S := fun t => {w : List (Fin 2) | w.length ≤ k + t + 1})
    BadSequence.wellQuasiOrdered_sublist fun t => List.finite_length_le _ _
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * (k + N) + 1)) (supOf_le ?_)
  rintro m ⟨w, -, bad⟩
  have := hN (m / 2 + 1 - k) (fun t => (w.drop (k + t - 1)).take (k + t + 1))
    ⟨fun t => List.length_take_le _ _, fun i j hij =>
      bad (k + i) (k + j) (by omega) (by omega) (by omega)⟩
  exact Nat.cast_le.mpr (by omega)

/-- TREE(3) exceeds n(4), because each block of a longest word on four letters can be spelled by
four successive trees with three colours, which gives more trees than the word has letters. -/
@[googol_edge]
theorem friedmanN_four_lt_tree_three : friedmanN 4 < tree 3 := by
  obtain ⟨N, hN⟩ := CombTree.exists_word_bound 4
  have finite : friedmanN 4 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top N) (supOf_le ?_)
    rintro m ⟨w, -, bad⟩
    exact Nat.cast_le.mpr (hN m w fun i j hij => bad (i + 1) (j + 1) i.succ_pos (by omega))
  have longer {m : ℕ} (w : List (Fin 4)) (hw : w.length = m)
      (bad : ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
        ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))) :
      ((m + 1 : ℕ) : ℕ∞) ≤ tree 3 :=
    (Nat.cast_le.mpr (by omega)).trans (le_supOf (CombTree.admissible_of_word w hw
      fun i j hij => bad (i + 1) (j + 1) i.succ_pos (by omega)))
  by_contra! h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp finite
  rw [← hn] at h
  have pos : 0 + 1 ≤ n := Nat.cast_le.mp
    ((longer (m := 0) [] rfl fun _ _ _ _ _ => by omega).trans h)
  have le : friedmanN 4 ≤ ((n - 1 : ℕ) : ℕ∞) := by
    refine supOf_le ?_
    rintro m ⟨w, hw, bad⟩
    have := Nat.cast_le.mp ((longer w hw bad).trans h)
    exact Nat.cast_le.mpr (by omega)
  rw [← hn] at le
  have := Nat.cast_le.mp le
  omega

end Googology
