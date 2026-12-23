import Googology.Notation.CubeDimensionBound

/-!
# Coloring the edges of a cube by their differences

`CubeDimensionBound` first makes the color of an edge depend on position and prefix, and then
removes the prefix. The second step is only possible in a cube with very many dimensions, and all of
them enter the number of steps of 2↑↑↑. This file removes the prefix before the first step.

Exchanging the letters `(0,0)` and `(1,1)` in an edge changes both ends at a coordinate where they
agree. Both letters are allowed as constants of a subcube, so Shelah's cube lemma applies to this
exchange, and it gives a subcube where the color depends only on how the two ends differ. Stage 1
now needs only the 2d positions of the pigeonhole principle. The dimension is at most
2↑↑↑(8d + 4).
-/

namespace Googology
namespace CubeDifference

open Combinatorics CubeDimensionBound GrahamRothschild ShelahCube

/-- The color of an ordered pair of points does not change when common coordinates of the two points
are replaced by other common ones. -/
def DifferenceOnly {n : ℕ} {κ : Type} (color : Point n → Point n → κ) : Prop :=
  ∀ p q p' q', (∀ i, p i = p' i ∧ q i = q' i ∨ p i = q i ∧ p' i = q' i) → color p q = color p' q'

theorem DifferenceOnly.comp {d n : ℕ} {κ : Type} {color : Point n → Point n → κ}
    (h : DifferenceOnly color) {f : Point d → Point n} (hf : IsCube f) :
    DifferenceOnly fun p q => color (f p) (f q) := by
  obtain ⟨space, flip, hf⟩ := hf
  refine fun p q p' q' same => h _ _ _ _ fun i => ?_
  simp only [hf]
  cases hi : space.idxFun i with
  | inl a => simp [Subspace.coe_apply, hi]
  | inr e =>
    obtain ⟨hp, hq⟩ | ⟨hp, hq⟩ := same e
    · exact .inl (by simp [Subspace.coe_apply, hi, hp, hq])
    · exact .inr (by simp [Subspace.coe_apply, hi, hp, hq])

/-- Shelah's cube lemma for the exchange of the letters `(0,0)` and `(1,1)`. -/
theorem exists_differenceOnly (d : ℕ) : ∀ (κ : Type) [Fintype κ] (n : ℕ),
    size d (Fintype.card κ) = n → ∀ color : Point n → Point n → κ,
      ∃ f : Point d → Point n, IsCube f ∧ DifferenceOnly fun p q => color (f p) (f q) := by
  classical
  induction d with
  | zero =>
    rintro κ _ n rfl color
    exact ⟨_, IsCube.id 0, fun p q p' q' _ => by
      rw [Subsingleton.elim p p', Subsingleton.elim q q']⟩
  | succ d ih =>
    intro κ _ N hN color
    obtain ⟨m, hm⟩ : ∃ m, size d (Fintype.card κ ^ 4) = m := ⟨_, rfl⟩
    rw [size, hm] at hN
    subst hN
    have colors : Fintype.card (Point m × Point m → κ) = Fintype.card κ ^ 4 ^ m := by
      simp [← mul_pow]
    obtain ⟨l, same⟩ := exists_line colors.le fun a e =>
      color (Fin.append a e.1) (Fin.append a e.2)
    have hl : ∀ (a b : Fin 2) (y z : Point m),
        color (Fin.append (l fun _ => a) y) (Fin.append (l fun _ => a) z) =
          color (Fin.append (l fun _ => b) y) (Fin.append (l fun _ => b) z) := by
      have h (y z) := congrFun same (y, z)
      intro a b y z
      fin_cases a <;> fin_cases b <;> first | rfl | exact h y z | exact (h y z).symm
    obtain ⟨g, hg, rest⟩ := ih (Fin 2 × Fin 2 → κ) m (by simpa using hm)
      fun y z a => color (Fin.append (l fun _ => a.1) y) (Fin.append (l fun _ => a.2) z)
    refine ⟨_, isCube_append l hg, fun p q p' q' h => ?_⟩
    refine (congrFun (rest _ _ (Fin.tail p') (Fin.tail q') fun i => h i.succ) (p 0, q 0)).trans ?_
    obtain ⟨hp, hq⟩ | ⟨hp, hq⟩ := h 0
    · simp only [hp, hq]
    · simp only [← hp, ← hq]
      exact hl _ _ _ _

/-- If the color of an edge depends on position and prefix and also only on the difference, then it
depends only on the position. -/
theorem exists_position_color {n : ℕ} {κ : Type} {c : Sym2 (Point n) → κ} (hpre : PrefixOnly c)
    (hdiff : DifferenceOnly fun p q => c s(p, q)) :
    ∃ col : Fin n → κ, ∀ p q k, FirstDiff p q k → c s(p, q) = col k := by
  refine ⟨fun k => c s(0, Pi.single k 1), fun p q k h => ?_⟩
  have clear := hdiff p q (fun j => if j < k then 0 else p j) (fun j => if j < k then 0 else q j)
    fun j => by
      by_cases hj : j < k
      · exact .inr ⟨h.1 j hj, by simp [hj]⟩
      · exact .inl (by simp [hj])
  refine clear.trans (hpre k _ _ _ _ ⟨fun j hj => by simp [hj], by simpa using h.2⟩
    ⟨fun j hj => by simp [hj.ne], by simp⟩ fun j hj => by simp [hj])

/-- The Graham–Rothschild theorem for edges and two colors, with a dimension that uses only 2d
positions in stage 1. -/
theorem exists_mono_cube (d : ℕ) {n : ℕ} (hn : size (prefixSize (2 * d) 2) 2 = n)
    (c : Sym2 (Point n) → Bool) :
    ∃ f : Point d → Point n, IsCube f ∧ ∃ b, ∀ p q, p ≠ q → c s(f p, f q) = b := by
  obtain ⟨f, hf, hdiff⟩ :=
    exists_differenceOnly (prefixSize (2 * d) 2) Bool n (by simpa using hn) fun p q => c s(p, q)
  obtain ⟨g, hg, hpre⟩ :=
    exists_prefixOnly (2 * d) Bool _ (by simp) fun e => c (e.map f)
  obtain ⟨col, hcol⟩ := exists_position_color hpre (hdiff.comp hg)
  obtain ⟨e, b, he, hb⟩ := exists_mono_positions d col
  obtain ⟨h, hh, hpos⟩ := exists_isCube_positions he
  refine ⟨_, hf.comp (hg.comp hh), b, fun p q hpq => ?_⟩
  obtain ⟨k, hk⟩ := exists_firstDiff hpq
  exact (hcol _ _ _ (hpos p q k hk)).trans (hb k)

/-- The dimension for d variables is less than 2↑↑↑(8d + 4). -/
theorem dimension_lt (d : ℕ) : size (prefixSize (2 * d) 2) 2 < arrow 2 3 (8 * d + 4) := by
  have positions := prefixSize_le (2 * d) 0
  have total := size_step (l := prefixSize (2 * d) 2) (s := 0) (by simpa using positions)
  rw [← pentation_succ, show 4 * (2 * d) + 0 + 3 + 1 = 8 * d + 4 by ring] at total
  norm_num at total
  omega

end CubeDifference
end Googology
