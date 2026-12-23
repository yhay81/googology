import Googology.Notation.BinaryArrow
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A quantitative form of Shelah's cube lemma

Fix two of four letters, u and v. Every coloring of long enough words has a combinatorial
space of a prescribed dimension on which the color does not notice when a letter v is replaced
by u. This is the step that lowers the number of letters in Shelah's proof of the Hales–Jewett
theorem.

For one dimension, look at the N + 1 words uᵖvᴺ⁻ᵖ. With at most N colors, two of them have the
same color, and they are the values at u and v of the line that is variable between the two
changes of letter. For more dimensions, split the word into a first block and a rest. Color the
first block by the whole coloring it induces on the rest, find a line there, and then treat the
rest with the colors "function of the letter on the line". Every dimension costs two exponentials.
-/

namespace Googology
namespace ShelahCube

open Combinatorics

/-- Replace the letter v by u. -/
def merge (u v a : Fin 4) : Fin 4 := if a = v then u else a

/-- The word length that suffices for l dimensions and c colors. -/
def size : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, c => c ^ 4 ^ size l (c ^ 4) + size l (c ^ 4)

/-- Among N + 1 words, each a block of u followed by a block of v, two have the same color. -/
theorem exists_line {κ : Type} [Fintype κ] {N : ℕ} (hN : Fintype.card κ ≤ N) (u v : Fin 4)
    (color : (Fin N → Fin 4) → κ) :
    ∃ line : Subspace (Fin 1) (Fin 4) (Fin N),
      color (line fun _ => u) = color (line fun _ => v) := by
  let word (p : Fin (N + 1)) (i : Fin N) : Fin 4 := if i.val < p.val then u else v
  obtain ⟨p, q, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p => color (word p))
    (by simpa using Nat.lt_succ_of_le hN)
  wlog lt : p < q generalizing p q
  · exact this q p ne.symm same.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  have lt' : p.val < q.val := lt
  refine ⟨⟨fun i => if i.val < p.val then .inl u else if i.val < q.val then .inr 0 else .inl v,
    fun e => ⟨⟨p.val, by omega⟩, by simp [lt', Subsingleton.elim e 0]⟩⟩, ?_⟩
  convert! same.symm using 2 <;> funext i <;>
    by_cases h₁ : i.val < p.val <;> by_cases h₂ : i.val < q.val <;>
    first | omega | simp [Subspace.coe_apply, word, h₁, h₂]

/-- Shelah's cube lemma for four letters: on a suitable l-dimensional combinatorial space, the
color does not change when v is replaced by u. -/
theorem exists_insensitive (u v : Fin 4) (l : ℕ) :
    ∀ (κ : Type) [Fintype κ] (N : ℕ), size l (Fintype.card κ) = N →
      ∀ color : (Fin N → Fin 4) → κ, ∃ space : Subspace (Fin l) (Fin 4) (Fin N),
        ∀ x, color (space (merge u v ∘ x)) = color (space x) := by
  classical
  induction l with
  | zero =>
    rintro κ _ N rfl color
    exact ⟨⟨fun i => i.elim0, fun e => e.elim0⟩, fun x => congrArg color (funext fun i => i.elim0)⟩
  | succ l ih =>
    intro κ _ N hN color
    obtain ⟨n, hn⟩ : ∃ n, size l (Fintype.card κ ^ 4) = n := ⟨_, rfl⟩
    rw [size, hn] at hN
    subst hN
    have rest := ih (Fin 4 → κ) n (by simpa using hn)
    obtain ⟨line, same⟩ := exists_line (κ := (Fin n → Fin 4) → κ)
      (N := Fintype.card κ ^ 4 ^ n) (by simp) u v fun w y => color (Fin.append w y)
    obtain ⟨space, insensitive⟩ := rest fun y a => color (Fin.append (line fun _ => a) y)
    let both : Subspace (Fin (l + 1)) (Fin 4) (Fin (Fintype.card κ ^ 4 ^ n + n)) :=
      ⟨Fin.append (fun i => (line.idxFun i).map id fun _ => 0)
        (fun i => (space.idxFun i).map id Fin.succ), by
        refine Fin.cases ?_ fun e => ?_
        · obtain ⟨i, hi⟩ := line.proper 0
          exact ⟨Fin.castAdd n i, by simp [hi]⟩
        · obtain ⟨i, hi⟩ := space.proper e
          exact ⟨Fin.natAdd _ i, by simp [hi]⟩⟩
    have apply (x) : both x = Fin.append (line fun _ => x 0) (space (Fin.tail x)) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · cases h : line.idxFun i <;> simp [both, Subspace.coe_apply, h]
      · cases h : space.idxFun i <;> simp [both, Subspace.coe_apply, h, Fin.tail]
    refine ⟨both, fun x => ?_⟩
    rw [apply, apply]
    have first (a : Fin 4) (y) :
        color (Fin.append (line fun _ => merge u v a) y) =
          color (Fin.append (line fun _ => a) y) := by
      by_cases h : a = v
      · simpa [merge, h] using congrFun same y
      · simp [merge, h]
    exact (first (x 0) _).trans (congrFun (insensitive (Fin.tail x)) (x 0))

/-! ## The size as a tower of twos -/

theorem tower_succ (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow, arrow_one]

/-- Each dimension adds two floors to the tower. The number B bounds the double logarithms of
all numbers of colors that occur. -/
theorem size_le_tower {B h : ℕ} (hB : B + 1 ≤ arrow 2 2 h) (two : 2 ≤ arrow 2 2 h) (l : ℕ) :
    ∀ s, s + 2 * l ≤ B → 2 * size l (2 ^ 2 ^ s) + B + 1 ≤ arrow 2 2 (h + 2 * l) := by
  induction l with
  | zero => intro s _; simpa [size] using hB
  | succ l ih =>
    intro s hs
    have prev := ih (s + 2) (by omega)
    have colors : (2 ^ 2 ^ s) ^ 4 = 2 ^ 2 ^ (s + 2) := by
      rw [← pow_mul, pow_add]; norm_num
    rw [size, colors, show h + 2 * (l + 1) = h + 2 * l + 1 + 1 by ring, tower_succ, tower_succ]
    generalize size l (2 ^ 2 ^ (s + 2)) = n at *
    have mono : arrow 2 2 h ≤ arrow 2 2 (h + 2 * l) := (binaryArrow_strict 2).monotone (by omega)
    generalize arrow 2 2 (h + 2 * l) = t at *
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have block : (2 ^ 2 ^ s) ^ 4 ^ n ≤ 2 ^ 2 ^ t := by
      rw [← pow_mul, show 4 ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have lin : t + 1 < 2 ^ (t + 1) := Nat.lt_two_pow_self
    have small : t + 1 ≤ 2 ^ 2 ^ t := calc
      t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      _ ≤ 2 ^ 2 ^ t := Nat.lt_two_pow_self.le
    have double : 2 ≤ 2 ^ t := le_self_pow₀ (M₀ := ℕ) (by decide) (by omega)
    calc 2 * ((2 ^ 2 ^ s) ^ 4 ^ n + n) + B + 1 ≤ 2 ^ 2 ^ t * 4 := by omega
      _ = 2 ^ (2 ^ t + 2) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by rw [pow_succ 2 t]; omega)

/-- Two applications of the cube lemma to two colors, starting from l dimensions. -/
theorem size_size_lt_tower {h l : ℕ} (hl : 2 * l + 1 ≤ arrow 2 2 h) (two : 2 ≤ arrow 2 2 h) :
    size (size l 2) 2 + 1 < arrow 2 2 (arrow 2 2 (h + 2 * l + 1)) := by
  have first := size_le_tower hl two l 0 (by omega)
  have mono : arrow 2 2 h ≤ arrow 2 2 (h + 2 * l) := (binaryArrow_strict 2).monotone (by omega)
  have second := size_le_tower (B := 2 * size l 2) (h := h + 2 * l)
    (by norm_num at first; omega) (by omega) (size l 2) 0 (by omega)
  norm_num at first second
  have id_le : h + 2 * l ≤ arrow 2 2 (h + 2 * l) := (binaryArrow_strict 2).le_apply
  have lt : h + 2 * l + 2 * size l 2 < arrow 2 2 (h + 2 * l + 1) := by
    rw [tower_succ]
    generalize arrow 2 2 (h + 2 * l) = t at *
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have := binaryArrow_strict 2 lt
  omega

end ShelahCube
end Googology
