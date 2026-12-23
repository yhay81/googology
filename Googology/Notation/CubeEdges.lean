import Googology.Notation.SignedWord
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.PiLex
import Mathlib.Order.Fin.Basic

/-!
# Edges of the binary cube as four-letter words

An edge of a binary cube is a pair of binary words, which can be read as one word on the four
letters 00, 01, 10, 11. Reversing a coordinate of the cube interchanges 00 with 11 and 01 with 10,
so it reverses the letter. Under this correspondence subcubes give tic-tac-toe spaces.

The lower bound below is Theorem 1.2 of Lavrov, Lee and Mackey, https://arxiv.org/abs/1304.6910.
Color the edges of the (m + 1)-cube by the color of the word formed by the last m coordinates,
with each edge directed from the lexicographically smaller end to the larger one. In a
monochromatic subcube, take the first coordinate that varies. The edges along which its variable
changes are all directed the same way, and their words fill a tic-tac-toe space.
-/

namespace Googology
namespace SignedWord

/-- The four-letter word of an edge, without its first coordinate. -/
def edgeWord {m : ℕ} (u v : Fin (m + 1) → Fin 2) (i : Fin m) : Fin 4 := pair (u i.succ) (v i.succ)

/-- Color an edge by its word, read from the lexicographically smaller end. -/
noncomputable def edgeColor {m : ℕ} (color : (Fin m → Fin 4) → Bool) :
    Sym2 (Fin (m + 1) → Fin 2) → Bool := by
  classical
  exact Sym2.lift ⟨fun u v =>
    if toLex u ≤ toLex v then color (edgeWord u v) else color (edgeWord v u), fun u v => by
      rcases lt_trichotomy (toLex u) (toLex v) with h | h | h
      · simp [h.le, h.not_ge]
      · simp [toLex_inj.mp h]
      · simp [h.le, h.not_ge]⟩

theorem edgeColor_of_lt {m : ℕ} (color : (Fin m → Fin 4) → Bool) {u v : Fin (m + 1) → Fin 2}
    (h : toLex u < toLex v) : edgeColor color s(u, v) = color (edgeWord u v) := by
  simp [edgeColor, h.le]

/-- If every coloring of the edges of the (m + 1)-cube has a monochromatic (d + 1)-dimensional
subcube, then every coloring of the four-letter words of length m has a monochromatic
d-dimensional tic-tac-toe space. -/
theorem exists_mono_space_of_edges {d m : ℕ}
    (h : ∀ color : Sym2 (Fin (m + 1) → Fin 2) → Bool,
      ∃ (space : Combinatorics.Subspace (Fin (d + 1)) (Fin 2) (Fin (m + 1)))
        (flip : Fin (m + 1) → Bool) (c : Bool), ∀ x y, x ≠ y →
          color (Sym2.mk (point space flip x) (point space flip y)) = c)
    (color : (Fin m → Fin 4) → Bool) :
    ∃ (space : Combinatorics.Subspace (Fin d) (Fin 4) (Fin m)) (flip : Fin m → Bool) (c : Bool),
      ∀ z, color (point space flip z) = c := by
  classical
  obtain ⟨space, flip, c, mono⟩ := h (edgeColor color)
  obtain ⟨w, hw, value_w⟩ := exists_word space flip
  -- The first coordinate `k` that varies, with its variable `j` and its direction `r`.
  obtain ⟨k, ⟨j, r, hk⟩, first⟩ : ∃ k, (∃ j r, w k = .inr (j, r)) ∧
      ∀ i < k, ¬ ∃ j r, w i = .inr (j, r) := by
    have ex : ∃ k, ∃ j r, w k = .inr (j, r) := (hw 0).imp fun _ hi => ⟨0, hi⟩
    exact ⟨_, WellFounded.min_mem wellFounded_lt {k | ∃ j r, w k = .inr (j, r)} ex,
      fun i hi mem => WellFounded.not_lt_min wellFounded_lt {k | ∃ j r, w k = .inr (j, r)} mem hi⟩
  -- The two ends of an edge: `j` has the value that puts 0 or 1 at `k`, the rest come from `z`.
  let low (z : Fin d → Fin 4) : Fin (d + 1) → Fin 2 :=
    j.insertNth (if r then 1 else 0) (fstBit ∘ z)
  let high (z : Fin d → Fin 4) : Fin (d + 1) → Fin 2 :=
    j.insertNth (if r then 0 else 1) (sndBit ∘ z)
  let word (i : Fin m) : Symb 4 d := match w i.succ with
    | .inl b => .inl (pair b b)
    | .inr (e, s) => if he : e = j
        then .inl (if s = r then 1 else 2)
        else .inr ((Fin.exists_succAbove_eq he).choose, s)
  have word_value (z : Fin d → Fin 4) :
      edgeWord (point space flip (low z)) (point space flip (high z)) =
        fun i => value (word i) z := by
    funext i
    simp only [edgeWord, value_w, word]
    rcases hi : w i.succ with b | ⟨e, s⟩
    · rfl
    by_cases he : e = j
    · subst he
      cases r <;> cases s <;> simp [value, low, high] <;> decide
    · have spec := (Fin.exists_succAbove_eq he).choose_spec
      simp only [he, dite_false]
      generalize (Fin.exists_succAbove_eq he).choose = e' at spec
      subst spec
      cases s <;> simp [value, low, high, pair_rev, pair_bits]
  have proper : Proper word := by
    intro e
    obtain ⟨i, s, hi⟩ := hw (j.succAbove e)
    have pos : i ≠ 0 := by
      rintro rfl
      rcases (Fin.zero_le k).eq_or_lt with h0 | h0
      · subst h0
        rw [hk] at hi
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hi
        exact Fin.succAbove_ne j e hi.1.symm
      · exact first 0 h0 ⟨_, _, hi⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr pos
    refine ⟨i, s, ?_⟩
    have ne := Fin.succAbove_ne j e
    simp only [word, hi, ne, dite_false]
    rw [Fin.succAbove_right_injective (Fin.exists_succAbove_eq ne).choose_spec]
  obtain ⟨space', flip', value'⟩ := exists_space proper
  refine ⟨space', flip', c, fun z => ?_⟩
  have lt : toLex (point space flip (low z)) < toLex (point space flip (high z)) := by
    refine ⟨k, fun i hi => ?_, ?_⟩
    · change point space flip (low z) i = point space flip (high z) i
      rw [value_w, value_w]
      rcases h : w i with b | ⟨e, s⟩
      · rfl
      · exact (first i hi ⟨e, s, h⟩).elim
    · change point space flip (low z) k < point space flip (high z) k
      rw [value_w, value_w, hk]
      cases r <;> simp [value, low, high]
  have ne : low z ≠ high z := fun h => lt.ne (by rw [h])
  rw [show point space' flip' z = fun i => value (word i) z from funext (value' z), ← word_value,
    ← edgeColor_of_lt color lt]
  exact mono _ _ ne

end SignedWord
end Googology
