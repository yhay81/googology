import Googology.Catalog.LongSequences
import Googology.Notation.FriedmanEncoding
import Googology.Notation.BinaryArrow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

/-- Three fresh letters suffice to encode a bad sequence for F(k) in the
single word problem. The construction gives length 2^(m+2) - 1 for m words. -/
theorem friedmanF_le_friedmanN_of_add_three_le {k l : ℕ} (h : k + 3 ≤ l) :
    friedmanF k ≤ friedmanN l := by
  unfold friedmanF
  split
  · exact zero_le
  apply supOf_le
  rintro m ⟨u, hu, bad⟩
  have hm : m ≤ 2 ^ (m + 2) - 1 := by
    have := Nat.lt_two_pow_self (n := m + 2)
    omega
  exact (Nat.cast_le.mpr hm).trans (le_supOf (FriedmanEncoding.encode h u hu bad))

@[googol_edge "Friedman, Long Finite Sequences, Lemma 5.3. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanF_le_n_shift : Fn.LeAffine 1 1 7 friedmanF friedmanN :=
  fun _ _ => friedmanF_le_friedmanN_of_add_three_le (by omega)

end Googology
