import Googology.Notation.ArrowBases
import Googology.Notation.ShelahCube

/-!
# A bound for monochromatic spaces of four-letter words

The cube lemma gives a space on which the color does not notice one change of letter. Three
applications, one inside the other, allow the changes 3 → 2, 2 → 1 and 1 → 0. Together they turn
every word into the word of zeros, so the innermost space is monochromatic. Its dimension is free,
and only its value enters the three nested towers.
-/

namespace Googology
namespace HalesJewettBound

open Combinatorics ShelahCube

/-- If the color does not notice the change of v into u, then it does not notice it inside any
subspace either. -/
theorem insensitive_comp {l N : ℕ} {u v : Fin 4} (huv : u ≠ v) {color : (Fin N → Fin 4) → Bool}
    (h : ∀ x, color (merge u v ∘ x) = color x) (space : Subspace (Fin l) (Fin 4) (Fin N))
    (x : Fin l → Fin 4) : color (space (merge u v ∘ x)) = color (space x) := by
  rw [← h, ← h (space x)]
  congr 1
  funext i
  cases hi : space.idxFun i with
  | inl a => simp [Subspace.coe_apply, hi]
  | inr e => by_cases he : x e = v <;> simp [Subspace.coe_apply, hi, merge, he, huv]

/-- A subspace of a subspace. -/
theorem exists_comp {l k N : ℕ} (outer : Subspace (Fin k) (Fin 4) (Fin N))
    (inner : Subspace (Fin l) (Fin 4) (Fin k)) :
    ∃ space : Subspace (Fin l) (Fin 4) (Fin N), ∀ x, space x = outer (inner x) := by
  refine ⟨⟨fun i => (outer.idxFun i).elim .inl inner.idxFun, fun e => ?_⟩, fun x => ?_⟩
  · obtain ⟨k, hk⟩ := inner.proper e
    obtain ⟨i, hi⟩ := outer.proper k
    exact ⟨i, by simp [hi, hk]⟩
  · funext i
    cases h : outer.idxFun i <;> simp [Subspace.coe_apply, h]

/-- Words of this length have a monochromatic d-dimensional space for every coloring with two
colors. -/
theorem exists_mono (d : ℕ) {N : ℕ} (hN : size (size (size d 2) 2) 2 = N)
    (color : (Fin N → Fin 4) → Bool) :
    ∃ space : Subspace (Fin d) (Fin 4) (Fin N), space.IsMono color := by
  obtain ⟨p, hp⟩ : ∃ p, size d 2 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, size p 2 = q := ⟨_, rfl⟩
  rw [hp, hq] at hN
  obtain ⟨a, ha⟩ := exists_insensitive 2 3 q Bool N (by simpa using hN) color
  obtain ⟨b, hb⟩ := exists_insensitive 1 2 p Bool q (by simpa using hq) fun x => color (a x)
  obtain ⟨c, hc⟩ := exists_insensitive 0 1 d Bool p (by simpa using hp) fun x => color (a (b x))
  obtain ⟨ab, hab⟩ := exists_comp a b
  obtain ⟨space, hspace⟩ := exists_comp ab c
  have hb' := insensitive_comp (u := 2) (v := 3) (color := fun x => color (a x)) (by decide) ha b
  have hb'' := insensitive_comp (u := 2) (v := 3)
    (color := fun x => color (a (b x))) (by decide) hb' c
  have hc' := insensitive_comp (u := 1) (v := 2)
    (color := fun x => color (a (b x))) (by decide) hb c
  refine ⟨space, color (space fun _ => 0), fun x => ?_⟩
  have zero : merge 0 1 ∘ merge 1 2 ∘ merge 2 3 ∘ x = fun _ => 0 :=
    funext fun i => (by decide : ∀ y, merge 0 1 (merge 1 2 (merge 2 3 y)) = 0) (x i)
  simp only [hspace, hab] at *
  rw [← hb'' x, ← hc' (merge 2 3 ∘ x), ← hc (merge 1 2 ∘ merge 2 3 ∘ x), zero]

/-- The three nested towers stay below 2↑↑↑d from dimension six on. -/
theorem size_size_size_le {d : ℕ} (hd : 6 ≤ d) : size (size (size d 2) 2) 2 ≤ arrow 2 3 d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have mono := (binaryArrow_strict 2).monotone
  have pent (n : ℕ) : arrow 2 3 (n + 1) = arrow 2 2 (arrow 2 3 n) := arrow_succ_succ 2 2 n
  have twice (n : ℕ) : 2 * n ≤ arrow 2 2 n := by
    have h : arrow 2 0 n ≤ arrow 2 2 n := binaryArrow_rank_mono n (Nat.zero_le 2)
    rwa [arrow] at h
  have double (n : ℕ) : 2 * arrow 2 2 n ≤ arrow 2 2 (n + 1) := by
    rw [tower_succ]
    have : arrow 2 2 n < 2 ^ arrow 2 2 n := Nat.lt_two_pow_self
    generalize arrow 2 2 n = t at *
    cases t with
    | zero => simp
    | succ t =>
      have : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
  have linear : ∀ j, 2 * j + 13 ≤ arrow 2 2 (j + 6) := by
    intro j
    induction j with
    | zero =>
      have four : arrow 2 2 4 = 65536 := by
        norm_num [tower_succ, show arrow 2 2 0 = 1 by rw [arrow]]
      exact (by rw [four]; decide : 2 * 0 + 13 ≤ arrow 2 2 4).trans (mono (by decide))
    | succ j ih =>
      have := double (j + 6)
      rw [show j + 1 + 6 = j + 6 + 1 by ring]
      omega
  have room : ∀ j, 3 * j + 20 ≤ arrow 2 3 (j + 3) := by
    intro j
    induction j with
    | zero =>
      have : arrow 2 3 3 = 65536 := by
        rw [show arrow 2 3 3 = arrow 2 2 (arrow 2 3 2) from arrow_succ_succ 2 2 2,
          ArrowBases.arrow_two_two]
        norm_num [tower_succ, show arrow 2 2 0 = 1 by rw [arrow]]
      rw [this]
      decide
    | succ j ih =>
      have := twice (arrow 2 3 (j + 3))
      rw [show j + 1 + 3 = j + 3 + 1 by ring, pent]
      omega
  have two := size_size_lt_tower (h := j + 6) (l := j + 6) (by have := linear j; omega)
    (by have := linear j; omega)
  generalize size (size (j + 6) 2) 2 = q at *
  have inside : arrow 2 2 (j + 6 + 2 * (j + 6) + 1) + 2 ≤ arrow 2 3 (j + 3 + 1) := by
    rw [pent]
    have := double (j + 6 + 2 * (j + 6) + 1)
    have := (binaryArrow_strict 2).le_apply (x := j + 6 + 2 * (j + 6) + 1)
    have := mono (show j + 6 + 2 * (j + 6) + 1 + 1 ≤ arrow 2 3 (j + 3) by have := room j; omega)
    omega
  generalize arrow 2 2 (j + 6 + 2 * (j + 6) + 1) = t at *
  have one := double t
  have more : 2 * arrow 2 2 (t + 1) ≤ arrow 2 2 (t + 2) := double (t + 1)
  have self := (binaryArrow_strict 2).le_apply (x := t)
  have three : 2 * size q 2 + 2 * q + 1 ≤ arrow 2 2 (t + 1 + 2 * q) :=
    size_le_tower (B := 2 * q) (h := t + 1) (by omega) (by omega) q 0 (by omega)
  have middle : arrow 2 2 (t + 2) ≤ arrow 2 2 (arrow 2 3 (j + 3 + 1)) := mono inside
  have top : arrow 2 2 (t + 1 + 2 * q) ≤ arrow 2 2 (arrow 2 3 (j + 3 + 1 + 1)) := mono (by
    rw [pent (j + 3 + 1)]
    omega)
  rw [show j + 6 = j + 3 + 1 + 1 + 1 by ring, pent (j + 3 + 1 + 1)]
  omega

end HalesJewettBound
end Googology
