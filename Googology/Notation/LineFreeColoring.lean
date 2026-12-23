import Googology.Notation.SignedWord
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A coloring of the four-letter words of length five without a monochromatic line

A line of four-letter words has at least one variable coordinate, and each variable may be reversed.
A SAT solver found a coloring of the 4⁵ = 1024 words of length five in which no line has one color.
The coloring is stored as the binary digits of one number. A word is read as a number in base four,
and the bit at that place is its color. Shorter words are read as words with zeros in front, so the
same number serves for every length up to five. The kernel checks all lines.
-/

namespace Googology.LineFreeColoring

open SignedWord

/-- The colors of the words of length at most five, in 16 rows of 64 bits. -/
def table : ℕ := List.foldl (fun n row => 2 ^ 64 * n + row) 0 [
  0xda3ce5db5cb22d62, 0x874979a2c3d4d653, 0x7d9292e5b52a278c, 0xab2cd65321cde2d9,
  0x82e12d2be3c4dad3, 0x36a1d3562dbee1c4, 0x827b648d78136d3a, 0x7d1652d5972a25cc,
  0x583286dd3d2265be, 0xe9d71428de521c22, 0x25ae7a5125ad93e5, 0x87c9292e82d5d343,
  0x358d5932e2e934dc, 0x5a3ae4c93d2365bc, 0xc3a52dae83d49243, 0xc2d423acdb41ac3a]

/-- A word read as a number in base four, after the digits already read. -/
def code : ∀ n, (Fin n → Fin 4) → ℕ → ℕ
  | 0, _, p => p
  | n + 1, x, p => code n (fun i => x i.succ) (4 * p + x 0)

/-- Go through all lines with n more coordinates. The numbers are the parts already read of the four
points of the line, and the mark says whether a variable has occurred. -/
def avoids (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, p, q, r, s, v => !v || !(t.testBit p == t.testBit q && t.testBit q == t.testBit r &&
      t.testBit r == t.testBit s)
  | n + 1, p, q, r, s, v =>
    avoids t n (4 * p) (4 * q) (4 * r) (4 * s) v &&
    avoids t n (4 * p + 1) (4 * q + 1) (4 * r + 1) (4 * s + 1) v &&
    avoids t n (4 * p + 2) (4 * q + 2) (4 * r + 2) (4 * s + 2) v &&
    avoids t n (4 * p + 3) (4 * q + 3) (4 * r + 3) (4 * s + 3) v &&
    avoids t n (4 * p) (4 * q + 1) (4 * r + 2) (4 * s + 3) true &&
    avoids t n (4 * p + 3) (4 * q + 2) (4 * r + 1) (4 * s) true

theorem not_mono_of_avoids (t : ℕ) : ∀ {n p q r s v}, avoids t n p q r s v = true →
    ∀ w : Fin n → Symb 4 1, (v = true ∨ ∃ i j, w i = .inr (0, j)) → ∀ c,
      ¬ ∀ a, t.testBit (code n (fun i => value (w i) fun _ => a) (![p, q, r, s] a)) = c
  | 0, p, q, r, s, v, h, w, hv, c, mono => by
    have hv : v = true := hv.resolve_right fun ⟨i, _⟩ => i.elim0
    have h0 := mono 0
    have h1 := mono 1
    have h2 := mono 2
    have h3 := mono 3
    simp only [code, Matrix.cons_val] at h0 h1 h2 h3
    simp [avoids, hv, h0, h1, h2, h3] at h
  | n + 1, p, q, r, s, v, h, w, hv, c, mono => by
    simp only [avoids, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, up⟩, down⟩ := h
    -- The rest of the line, once the first coordinate has been read.
    have rest {p' q' r' s' v'} (h : avoids t n p' q' r' s' v' = true)
        (hv' : v' = true ∨ ∃ i j, w (Fin.succ i) = .inr (0, j))
        (read : ∀ a, 4 * ![p, q, r, s] a + (value (w 0) fun _ => a).val = ![p', q', r', s'] a) :
        False := by
      refine not_mono_of_avoids t h (fun i => w i.succ) hv' c fun a => ?_
      rw [← read, ← mono a]
      rfl
    have later (x : Fin 4) (hx : w 0 = .inl x) :
        v = true ∨ ∃ i j, w (Fin.succ i) = .inr (0, j) := by
      refine hv.imp_right fun ⟨i, j, hi⟩ => ?_
      induction i using Fin.cases with
      | zero => simp [hx] at hi
      | succ i => exact ⟨i, j, hi⟩
    rcases hw : w 0 with x | ⟨e, j⟩
    · fin_cases x
      · exact rest h0 (later _ hw) (by simp [hw, value, Fin.forall_fin_succ])
      · exact rest h1 (later _ hw) (by simp [hw, value, Fin.forall_fin_succ])
      · exact rest h2 (later _ hw) (by simp [hw, value, Fin.forall_fin_succ])
      · exact rest h3 (later _ hw) (by simp [hw, value, Fin.forall_fin_succ])
    · cases j
      · exact rest up (.inl rfl) (by simp [hw, value, Fin.forall_fin_succ])
      · exact rest down (.inl rfl) (by simp [hw, value, Fin.forall_fin_succ])

/-- Up to length five there is a coloring without a monochromatic line. -/
theorem exists_line_free {n : ℕ} (hn : n ≤ 5) : ∃ color : (Fin n → Fin 4) → Bool,
    ∀ (line : Combinatorics.Subspace (Fin 1) (Fin 4) (Fin n)) (flip : Fin n → Bool) (c : Bool),
      ¬ ∀ x, color (point line flip x) = c := by
  have check : ∀ n ≤ 5, avoids table n 0 0 0 0 false = true := by decide +kernel
  refine ⟨fun x => table.testBit (code n x 0), fun line flip c mono => ?_⟩
  obtain ⟨w, proper, same⟩ := exists_word line flip
  obtain ⟨i, j, hi⟩ := proper 0
  refine not_mono_of_avoids table (check n hn) w (.inr ⟨i, j, hi⟩) c fun a => ?_
  rw [← mono fun _ => a, show point line flip (fun _ => a) = fun i => value (w i) fun _ => a from
    funext fun i => same _ i]
  fin_cases a <;> rfl

end Googology.LineFreeColoring
