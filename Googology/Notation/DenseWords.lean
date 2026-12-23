import Googology.Notation.SignedWord
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parameter spaces inside dense sets of binary words

A set that contains at least a 2⁻ᵉ part of all binary words of length (e + 1)(2ᵈ - 1) contains a
d-dimensional parameter space, if variables may be reversed. The reason is that any two different
binary words are the two points of a line.

For one dimension, take the 2ᵉ⁺¹ words w of a first block. A typical continuation y lies in the
set together with at least two of them on average. So for some pair of different words the
continuations common to both still make up at least a 2⁻⁽²ᵉ⁺¹⁾ part, and the argument can be
repeated with them. The statement keeps an extra factor Y, in which the density is preserved, so
that spaces can be found in several groups of coordinates one after the other.
-/

namespace Googology
namespace SignedWord

/-- The symbol with the values a at 0 and b at 1 of the variable j. -/
def between {d : ℕ} (j : Fin d) (a b : Fin 2) : Symb 2 d :=
  if a = b then .inl a else .inr (j, a = 1)

theorem value_between {d : ℕ} (j : Fin d) (a b : Fin 2) (x : Fin d → Fin 2) :
    value (between j a b) x = if x j = 0 then a else b := by
  generalize h : x j = t
  fin_cases a <;> fin_cases b <;> fin_cases t <;> simp_all [between, value]

/-- The same symbol with its variables renumbered to make room for a new first variable. -/
def shift {a d : ℕ} : Symb a d → Symb a (d + 1) := Sum.map id (Prod.map Fin.succ id)

theorem value_shift {a d : ℕ} (s : Symb a d) (x : Fin (d + 1) → Fin a) :
    value (shift s) x = value s (Fin.tail x) := by
  rcases s with c | ⟨j, r⟩ <;> simp [shift, value, Fin.tail]

/-- Two different words of the first block whose common continuations are still dense. -/
theorem exists_dense_pair {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    {e : ℕ} (hW : Fintype.card W = 2 ^ (e + 1)) [Nonempty Y] (A : Finset (W × Y))
    (dense : Fintype.card W * Fintype.card Y ≤ 2 ^ e * A.card) :
    ∃ w w' : W, w ≠ w' ∧ Fintype.card Y ≤
      2 ^ (2 * e + 1) * (Finset.univ.filter fun y => (w, y) ∈ A ∧ (w', y) ∈ A).card := by
  by_contra! sparse
  let deg (y : Y) : ℕ := (Finset.univ.filter fun w => (w, y) ∈ A).card
  have positive : 0 < Fintype.card Y := Fintype.card_pos
  have card_A : A.card = ∑ y, deg y := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.card_filter,
      Finset.filter_univ_mem]
  -- Ordered pairs of different words, counted with their common continuations.
  have pairs : ∑ p ∈ (Finset.univ : Finset W).offDiag,
      (Finset.univ.filter fun y => (p.1, y) ∈ A ∧ (p.2, y) ∈ A).card =
        ∑ y, (deg y * deg y - deg y) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.card_filter, ← Finset.offDiag_card]
    congr 1
    ext ⟨w, w'⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    tauto
  have few : 2 ^ (2 * e + 1) * ∑ y, (deg y * deg y - deg y) ≤
      (Fintype.card W * Fintype.card W - Fintype.card W) * Fintype.card Y := by
    rw [← pairs, Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card Y) fun p hp => ?_).trans ?_
    · exact (sparse p.1 p.2 (Finset.mem_offDiag.mp hp).2.2).le
    · rw [smul_eq_mul, Finset.offDiag_card, Finset.card_univ]
  have tangent : 2 * ∑ y, deg y ≤ ∑ y, (deg y * deg y - deg y) + 2 * Fintype.card Y := by
    rw [Finset.mul_sum, mul_comm 2 (Fintype.card Y), ← smul_eq_mul (Fintype.card Y) 2,
      ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases deg y with _ | _ | k
    · omega
    · omega
    · have : (k + 1 + 1) * (k + 1 + 1) = k * k + 4 * k + 4 := by ring
      omega
  rw [hW, pow_succ, mul_assoc] at dense
  have many : 2 * Fintype.card Y ≤ A.card := Nat.le_of_mul_le_mul_left dense (Nat.two_pow_pos e)
  have strict : 2 ^ (2 * e + 1) * ∑ y, (deg y * deg y - deg y) <
      2 ^ (2 * e + 1) * (2 * Fintype.card Y) := by
    refine few.trans_lt ?_
    rw [← mul_assoc, show 2 ^ (2 * e + 1) * 2 = Fintype.card W * Fintype.card W by rw [hW]; ring]
    refine Nat.mul_lt_mul_of_pos_right (Nat.sub_lt ?_ ?_) positive <;> simp [hW]
  have := Nat.lt_of_mul_lt_mul_left strict
  omega

/-- The word length that suffices for d dimensions and density 2⁻ᵉ. -/
def denseLength : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, e => e + 1 + denseLength d (2 * e + 1)

/-- The exponent of the density that is left for the other coordinates. -/
def denseLoss : ℕ → ℕ → ℕ
  | 0, e => e
  | d + 1, e => denseLoss d (2 * e + 1)

/-- A dense set of pairs contains a d-dimensional parameter space in the first component, for a
set of second components that is still dense. -/
theorem exists_dense_space {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] (d : ℕ) :
    ∀ e n, denseLength d e = n → ∀ A : Finset ((Fin n → Fin 2) × Y),
      2 ^ n * Fintype.card Y ≤ 2 ^ e * A.card →
      ∃ w : Fin n → Symb 2 d, Proper w ∧ Fintype.card Y ≤ 2 ^ denseLoss d e *
        (Finset.univ.filter fun y => ∀ x, ((fun i => value (w i) x), y) ∈ A).card := by
  induction d with
  | zero =>
    intro e n hn A dense
    obtain rfl : n = 0 := hn.symm
    refine ⟨fun i => i.elim0, fun j => j.elim0, ?_⟩
    rw [pow_zero, one_mul] at dense
    refine dense.trans (Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn Prod.snd ?_ ?_))
    · rintro ⟨v, y⟩ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro x
      rwa [Subsingleton.elim (fun i => _) v]
    · rintro ⟨v, y⟩ - ⟨v', y'⟩ - h
      exact Prod.ext (Subsingleton.elim _ _) h
  | succ d ih =>
    intro e n hn A dense
    obtain ⟨m, hm⟩ : ∃ m, denseLength d (2 * e + 1) = m := ⟨_, rfl⟩
    rw [denseLength, hm] at hn
    subst hn
    let split : (Fin (e + 1) → Fin 2) × ((Fin m → Fin 2) × Y) ≃
        (Fin (e + 1 + m) → Fin 2) × Y :=
      (Equiv.prodAssoc _ _ _).symm.trans ((Fin.appendEquiv _ _).prodCongr (Equiv.refl Y))
    obtain ⟨u, u', ne, common⟩ := exists_dense_pair (e := e) (by simp)
      (A.map split.symm.toEmbedding) (by
        simpa [pow_add, mul_assoc] using dense)
    obtain ⟨w, proper, rest⟩ := ih (2 * e + 1) m hm _ (by simpa using common)
    refine ⟨Fin.append (fun k => between 0 (u k) (u' k)) fun k => shift (w k), fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
        exact ⟨Fin.castAdd m k, _, by simp [between, hk]; rfl⟩
      · obtain ⟨k, r, hk⟩ := proper j
        exact ⟨Fin.natAdd _ k, r, by simp [shift, hk]⟩
    · refine rest.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun y hy => ?_))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro x
      have apply : (fun i => value (Fin.append (fun k => between 0 (u k) (u' k))
          (fun k => shift (w k)) i) x) =
            Fin.append (if x 0 = 0 then u else u') fun k => value (w k) (Fin.tail x) := by
        funext i
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i
        · simp only [Fin.append_left, value_between]
          split_ifs <;> rfl
        · simp only [Fin.append_right, value_shift]
      rw [apply]
      have both := hy (Fin.tail x)
      split_ifs
      · simpa [split, Fin.appendEquiv] using both.1
      · simpa [split, Fin.appendEquiv] using both.2

theorem exists_space_of_dense {d e n : ℕ} (hn : denseLength d e = n) (A : Finset (Fin n → Fin 2))
    (dense : 2 ^ n ≤ 2 ^ e * A.card) :
    ∃ w : Fin n → Symb 2 d, Proper w ∧ ∀ x, (fun i => value (w i) x) ∈ A := by
  obtain ⟨w, proper, rest⟩ := exists_dense_space (Y := Unit) d e n hn (A ×ˢ Finset.univ)
    (by simpa using dense)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le rest))
  exact ⟨w, proper, fun x => (Finset.mem_product.mp ((Finset.mem_filter.mp hy).2 x)).1⟩

/-- Some color class is at least as dense as the average. -/
theorem exists_dense_class {X C : Type} [Fintype X] [Fintype C] [DecidableEq C] [Nonempty X]
    {e : ℕ} (hC : Fintype.card C ≤ 2 ^ e) (color : X → C) :
    ∃ c, Fintype.card X ≤ 2 ^ e * (Finset.univ.filter fun x => color x = c).card := by
  by_contra! small
  have sum := Finset.card_eq_sum_card_fiberwise (f := color) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have positive : 0 < Fintype.card X := Fintype.card_pos
  have total : 2 ^ e * Fintype.card X < Fintype.card C * Fintype.card X := by
    nth_rw 1 [← Finset.card_univ, sum]
    rw [Finset.mul_sum, ← smul_eq_mul (Fintype.card C), ← Finset.card_univ (α := C),
      ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty ⟨color (Classical.arbitrary X), Finset.mem_univ _⟩
      fun c _ => small c
  exact absurd (Nat.lt_of_mul_lt_mul_right total) (Nat.not_lt.mpr hC)

/-- Binary words of this length, colored with at most 2ᵉ colors, contain a monochromatic
d-dimensional parameter space. -/
theorem exists_mono_word {C : Type} [Fintype C] {d e n : ℕ} (hn : denseLength d e = n)
    (hC : Fintype.card C ≤ 2 ^ e) (color : (Fin n → Fin 2) → C) :
    ∃ (c : C) (w : Fin n → Symb 2 d), Proper w ∧ ∀ x, color (fun i => value (w i) x) = c := by
  classical
  obtain ⟨c, dense⟩ := exists_dense_class hC color
  obtain ⟨w, proper, mem⟩ := exists_space_of_dense hn _ (by simpa using dense)
  exact ⟨c, w, proper, by simpa using mem⟩

/-- The same for pairs of words, with independent spaces in the two components. -/
theorem exists_mono_pair {C : Type} [Fintype C] {d e n d' n' : ℕ} (hn : denseLength d e = n)
    (hn' : denseLength d' (denseLoss d e) = n') (hC : Fintype.card C ≤ 2 ^ e)
    (color : (Fin n → Fin 2) × (Fin n' → Fin 2) → C) :
    ∃ (c : C) (w : Fin n → Symb 2 d) (w' : Fin n' → Symb 2 d'), Proper w ∧ Proper w' ∧
      ∀ x y, color (fun i => value (w i) x, fun i => value (w' i) y) = c := by
  classical
  obtain ⟨c, dense⟩ := exists_dense_class hC color
  obtain ⟨w, proper, rest⟩ := exists_dense_space d e n hn (Finset.univ.filter fun p => color p = c)
    (by simpa using dense)
  obtain ⟨w', proper', mem⟩ := exists_space_of_dense hn' _
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using rest)
  exact ⟨c, w, w', proper, proper', fun x y => by simpa using (Finset.mem_filter.mp (mem y)).2 x⟩

end SignedWord
end Googology
