import Googology.Notation.SignedWord
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Lower bounds for monochromatic spaces by counting

Suppose every coloring of V with two colors is constant on some member of a family of copies of X.
Recolor that copy in an arbitrary way and write down which copy it was and which color it had. The
old coloring and the new colors of the copy can be read off, so 2^|X| is at most twice the number of
copies. Hence a family with fewer copies leaves a coloring that is constant on none of them. This is
Erdős's counting argument for Ramsey numbers.

A six-dimensional space of four-letter words has 4⁶ = 4096 points, and a word of length n over four
letters and twelve signed variables describes it, so there are at most 16ⁿ of these spaces.
-/

namespace Googology.CountedColorings

open SignedWord Function

theorem exists_coloring {V X I : Type} [Fintype V] [Fintype X] [Fintype I] (copy : I → X → V)
    (inj : ∀ i, Injective (copy i)) (few : Fintype.card I * 2 < 2 ^ Fintype.card X) :
    ∃ color : V → Bool, ∀ i c, ¬ ∀ x, color (copy i x) = c := by
  classical
  by_contra none
  push Not at none
  choose i c mono using none
  let record (p : (V → Bool) × (X → Bool)) : (V → Bool) × I × Bool :=
    (extend (copy (i p.1)) p.2 p.1, i p.1, c p.1)
  have injective : Injective record := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ same
    simp only [record, Prod.mk.injEq] at same
    obtain ⟨values, hi, hc⟩ := same
    rw [← hi] at values
    have hg : g = g' := funext fun x => by
      simpa [(inj (i f)).extend_apply] using congrFun values (copy (i f) x)
    have hf : f = f' := funext fun v => by
      by_cases hv : ∃ x, copy (i f) x = v
      · obtain ⟨x, rfl⟩ := hv
        rw [mono f x, hc, hi, mono f' x]
      · simpa [extend_apply' _ _ _ hv] using congrFun values v
    rw [hf, hg]
  have count := Fintype.card_le_of_injective record injective
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun] at count
  exact absurd (Nat.le_of_mul_le_mul_left count (Nat.two_pow_pos _)) (not_le.mpr few)

theorem value_injective {d n : ℕ} {w : Fin n → Symb 4 d} (proper : Proper w) :
    Injective fun (x : Fin d → Fin 4) i => value (w i) x := by
  intro x y same
  funext j
  obtain ⟨i, r, hi⟩ := proper j
  have h := congrFun same i
  cases r <;> simpa [hi, value] using h

/-- Below length 1024 some coloring has no monochromatic six-dimensional tic-tac-toe space. -/
theorem exists_space_free {n : ℕ} (hn : n < 1024) : ∃ color : (Fin n → Fin 4) → Bool,
    ∀ (space : Combinatorics.Subspace (Fin 6) (Fin 4) (Fin n)) (flip : Fin n → Bool) (c : Bool),
      ¬ ∀ x, color (point space flip x) = c := by
  classical
  have few : Fintype.card {w : Fin n → Symb 4 6 // Proper w} * 2 <
      2 ^ Fintype.card (Fin 6 → Fin 4) := by
    have words := Fintype.card_subtype_le fun w : Fin n → Symb 4 6 => Proper w
    have total : Fintype.card (Fin n → Symb 4 6) = 2 ^ (4 * n) := by
      rw [pow_mul]
      simp
    have points : Fintype.card (Fin 6 → Fin 4) = 4096 := by simp
    calc _ ≤ 2 ^ (4 * n) * 2 := Nat.mul_le_mul_right 2 (words.trans_eq total)
      _ = 2 ^ (4 * n + 1) := (pow_succ 2 (4 * n)).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by rw [points]; omega)
  obtain ⟨color, free⟩ := exists_coloring
    (fun (w : {w : Fin n → Symb 4 6 // Proper w}) x i => value (w.1 i) x)
    (fun w => value_injective w.2) few
  refine ⟨color, fun space flip c mono => ?_⟩
  obtain ⟨w, proper, same⟩ := exists_word space flip
  refine free ⟨w, proper⟩ c fun x => ?_
  rw [← mono x]
  exact congrArg color (funext fun i => (same x i).symm)

end Googology.CountedColorings
