import Googology.Notation.DiagonalScale
import Googology.Notation.GrahamRothschild
import Googology.Notation.HalesJewettBound
import Googology.Notation.SignedWord
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A bound for the dimension in the Graham–Rothschild theorem for edges

`GrahamRothschild` proves that some dimension suffices for a monochromatic d-dimensional subcube.
Its three stages stay the same here, but every use of the Hales–Jewett theorem is replaced by one
with an explicit word length.

* Stage 1 needs monochromatic spaces of four-letter words, for any number of colors. Shelah's cube
  lemma, used three times, gives the length `wordSize`, which is three nested towers of twos. Each
  position in the cube costs one such step, so m positions cost at most 4m + 3 steps of 2↑↑↑.
* Stage 2 needs one line at a time over the letters 0 and 1. The pigeonhole principle is enough,
  and 2d positions cost a tower of twos of height at most 8d + 8.

Together the dimension is at most 2↑↑↑(2↑↑(8d + 8)). This is less than A(d, d) from d = 6 on, where
A(d, d) has at least four arrows.
-/

namespace Googology
namespace CubeDimensionBound

open Combinatorics GrahamRothschild ShelahCube

/-! ## Words over four letters -/

/-- The word length that suffices for a monochromatic d-dimensional space and c colors. -/
def wordSize (d c : ℕ) : ℕ := size (size (size d c) c) c

/-- `HalesJewettBound.insensitive_comp` for any set of colors: compare with one color at a time. -/
theorem insensitive_comp {κ : Type} {l N : ℕ} {u v : Fin 4} (huv : u ≠ v)
    {color : (Fin N → Fin 4) → κ} (h : ∀ x, color (merge u v ∘ x) = color x)
    (space : Subspace (Fin l) (Fin 4) (Fin N)) (x : Fin l → Fin 4) :
    color (space (merge u v ∘ x)) = color (space x) := by
  classical
  have := HalesJewettBound.insensitive_comp huv
    (color := fun w => decide (color w = color (space x))) (fun y => by simp only [h]) space x
  simpa using this

/-- `HalesJewettBound.exists_mono` for any finite set of colors. -/
theorem exists_mono {κ : Type} [Fintype κ] {d N : ℕ} (hN : wordSize d (Fintype.card κ) = N)
    (color : (Fin N → Fin 4) → κ) :
    ∃ space : Subspace (Fin d) (Fin 4) (Fin N), space.IsMono color := by
  obtain ⟨p, hp⟩ : ∃ p, size d (Fintype.card κ) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, size p (Fintype.card κ) = q := ⟨_, rfl⟩
  rw [wordSize, hp, hq] at hN
  obtain ⟨a, ha⟩ := exists_insensitive 2 3 q κ N hN color
  obtain ⟨b, hb⟩ := exists_insensitive 1 2 p κ q hq fun x => color (a x)
  obtain ⟨c, hc⟩ := exists_insensitive 0 1 d κ p hp fun x => color (a (b x))
  obtain ⟨ab, hab⟩ := HalesJewettBound.exists_comp a b
  obtain ⟨space, hspace⟩ := HalesJewettBound.exists_comp ab c
  have ha' := insensitive_comp (u := 2) (v := 3)
    (color := fun x => color (a (b x))) (by decide)
    (insensitive_comp (u := 2) (v := 3) (color := fun x => color (a x)) (by decide) ha b) c
  have hb' := insensitive_comp (u := 1) (v := 2)
    (color := fun x => color (a (b x))) (by decide) hb c
  refine ⟨space, color (space fun _ => 0), fun x => ?_⟩
  have zero : merge 0 1 ∘ merge 1 2 ∘ merge 2 3 ∘ x = fun _ => 0 :=
    funext fun i => (by decide : ∀ y, merge 0 1 (merge 1 2 (merge 2 3 y)) = 0) (x i)
  simp only [hspace, hab] at *
  rw [← ha' x, ← hb' (merge 2 3 ∘ x), ← hc (merge 1 2 ∘ merge 2 3 ∘ x), zero]

/-- The same for words over pairs of bits. -/
theorem exists_mono_pairs {κ : Type} [Fintype κ] {d N : ℕ}
    (hN : wordSize d (Fintype.card κ) = N) (color : (Fin N → Fin 2 × Fin 2) → κ) :
    ∃ space : Subspace (Fin d) (Fin 2 × Fin 2) (Fin N), space.IsMono color := by
  let letter : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  obtain ⟨space, mono⟩ := exists_mono hN fun w => color (letter ∘ w)
  exact ⟨space.reindex (.refl _) letter (.refl _), Subspace.reindex_isMono.mpr mono⟩

/-! ## The three stages -/

/-- The dimension in which stage 1 finds m dimensions, for c colors. -/
def prefixSize : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, c => wordSize (prefixSize m (c ^ 2)) c + 1

/-- Stage 1 for a given step. If N letters suffice for M dimensions, and M dimensions suffice for m
positions with a color for each value of the first variable, then N + 1 dimensions suffice for
m + 1 positions. -/
theorem prefixOnly_succ {m M N : ℕ} {κ : Type}
    (hM : ∀ c : Sym2 (Point M) → Fin 2 → κ,
      ∃ f : Point m → Point M, IsCube f ∧ PrefixOnly (fun e => c (e.map f)))
    (hN : ∀ color : (Fin N → Fin 2 × Fin 2) → κ,
      ∃ space : Subspace (Fin M) (Fin 2 × Fin 2) (Fin N), space.IsMono color)
    (c : Sym2 (Point (N + 1)) → κ) :
    ∃ f : Point (m + 1) → Point (N + 1), IsCube f ∧ PrefixOnly (fun e => c (e.map f)) := by
  obtain ⟨s, col, hs⟩ := hN fun b =>
    c s(Fin.cons 0 fun j => (b j).1, Fin.cons 1 fun j => (b j).2)
  obtain ⟨v, hv, hpre⟩ := hM fun e a => c (e.map fun y => Fin.cons a (fill s a y))
  refine ⟨_, isCube_fill s hv, fun k => ?_⟩
  refine Fin.cases (fun p q p' q' h h' _ => ?_) (fun k p q p' q' h h' hp => ?_) k
  · have zero {p q : Point (m + 1)} (hpq : p 0 ≠ q 0) :
        c (s(p, q).map fun x => Fin.cons (x 0) (fill s (x 0) (v (Fin.tail x)))) = col := by
      refine color_position_zero (c := fun e => c (e.map _)) (fun p q hp hq => ?_) hpq
      rw [Sym2.map_mk, hp, hq, fill_zero s _ (v (Fin.tail q)), fill_one s (v (Fin.tail p))]
      exact hs _
    exact (zero h.2).trans (zero h'.2).symm
  · have key := congrFun (hpre k _ _ _ _ h.tail h'.tail fun j hj =>
      hp j.succ (Fin.succ_lt_succ_iff.mpr hj)) (p 0)
    have hq : q 0 = p 0 := (h.1 0 k.succ_pos).symm
    have hp' : p' 0 = p 0 := (hp 0 k.succ_pos).symm
    have hq' : q' 0 = p 0 := (h'.1 0 k.succ_pos).symm.trans hp'
    simpa only [Sym2.map_mk, hq, hp', hq'] using key

/-- Stage 1 with an explicit dimension. -/
theorem exists_prefixOnly (m : ℕ) : ∀ (κ : Type) [Fintype κ] (n : ℕ),
    prefixSize m (Fintype.card κ) = n → ∀ c : Sym2 (Point n) → κ,
      ∃ f : Point m → Point n, IsCube f ∧ PrefixOnly (fun e => c (e.map f)) := by
  classical
  induction m with
  | zero =>
    rintro κ _ n rfl c
    exact ⟨_, IsCube.id 0, fun k => k.elim0⟩
  | succ m ih =>
    rintro κ _ n rfl
    exact prefixOnly_succ (ih (Fin 2 → κ) _ (by simp)) (exists_mono_pairs rfl)

/-- A line over the letters 0 and 1 whose two points have the same color. -/
theorem exists_line {κ : Type} [Fintype κ] {N : ℕ} (hN : Fintype.card κ ≤ N)
    (color : Point N → κ) :
    ∃ line : Subspace (Fin 1) (Fin 2) (Fin N),
      color (line fun _ => 0) = color (line fun _ => 1) := by
  obtain ⟨line, same⟩ := ShelahCube.exists_line hN 0 1 fun w => color (SignedWord.sndBit ∘ w)
  refine ⟨⟨fun i => (line.idxFun i).map SignedWord.sndBit id, fun e => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := line.proper e
    exact ⟨i, by simp [hi]⟩
  · convert! same using 2 <;> funext i <;> cases h : line.idxFun i <;>
      simp [Subspace.coe_apply, h, SignedWord.sndBit]

/-- Stage 2 with an explicit dimension. The dimension `size d c` of the cube lemma is more than
enough: it allows for the fourth power of the number of colors at each step. -/
theorem exists_positionOnly (d : ℕ) : ∀ (κ : Type) [Fintype κ] (n : ℕ),
    size d (Fintype.card κ) = n → ∀ c : Sym2 (Point n) → κ, PrefixOnly c →
      ∃ f : Point d → Point n, IsCube f ∧
        ∃ col : Fin d → κ, ∀ p q k, FirstDiff p q k → c s(f p, f q) = col k := by
  classical
  induction d with
  | zero =>
    rintro κ _ n rfl c -
    exact ⟨_, IsCube.id 0, fun k => k.elim0, fun _ _ k => k.elim0⟩
  | succ d ih =>
    intro κ _ N hN c hc
    obtain ⟨m, hm⟩ : ∃ m, size d (Fintype.card κ ^ 4) = m := ⟨_, rfl⟩
    rw [size, hm] at hN
    subst hN
    have colors : Fintype.card (Point m × Point m → κ) = Fintype.card κ ^ 4 ^ m := by
      simp [← mul_pow]
    obtain ⟨l, same⟩ := exists_line colors.le fun a e => c s(Fin.append a e.1, Fin.append a e.2)
    have hl (a : Fin 2) (y z : Point m) :
        c s(Fin.append (l fun _ => a) y, Fin.append (l fun _ => a) z) =
          c s(Fin.append (l fun _ => 0) y, Fin.append (l fun _ => 0) z) := by
      fin_cases a
      · rfl
      · exact (congrFun same (y, z)).symm
    obtain ⟨g, hg, col, hcol⟩ := ih (Fin 4 → κ) m (by simpa using hm)
      (fun e _ => c (e.map (Fin.append (l fun _ => 0)))) fun k p q p' q' h h' hp =>
        funext fun _ => hc _ _ _ _ _ (h.append_right _) (h'.append_right _) (append_eq_of_lt _ hp)
    obtain ⟨i, hi⟩ := l.proper 0
    obtain ⟨r, hr⟩ := exists_firstDiff (p := l fun _ => 0) (q := l fun _ => 1)
      fun h => by simpa [Subspace.coe_apply, hi] using congrFun h i
    refine ⟨_, isCube_append l hg, Fin.cons
      (c s(Fin.append (l fun _ => 0) 0, Fin.append (l fun _ => 1) 0)) fun k => col k 0,
      fun p q k => ?_⟩
    refine Fin.cases (fun h => ?_) (fun k h => ?_) k
    · refine color_position_zero (c := fun e => c (e.map fun x : Point (d + 1) =>
        Fin.append (l fun _ => x 0) (g (Fin.tail x)))) (fun p q hp hq => ?_) h.2
      simp only [Sym2.map_mk, hp, hq, Fin.cons_zero]
      refine hc _ _ _ _ _ (hr.append_left _ _) (hr.append_left _ _) fun j hj => ?_
      have hjr : j.val < r.val := hj
      rw [show j = Fin.castAdd m ⟨j, hjr.trans r.isLt⟩ from rfl, Fin.append_left, Fin.append_left]
    · have hq : q 0 = p 0 := (h.1 0 k.succ_pos).symm
      simp only [hq, Fin.cons_succ]
      rw [hl]
      exact congrFun (hcol _ _ k h.tail) 0

/-- The Graham–Rothschild theorem for edges and two colors with an explicit dimension. -/
theorem exists_mono_cube (d : ℕ) {n : ℕ} (hn : prefixSize (size (2 * d) 2) 2 = n)
    (c : Sym2 (Point n) → Bool) :
    ∃ f : Point d → Point n, IsCube f ∧ ∃ b, ∀ p q, p ≠ q → c s(f p, f q) = b := by
  obtain ⟨f, hf, hpre⟩ := exists_prefixOnly (size (2 * d) 2) Bool n (by simpa using hn) c
  obtain ⟨g, hg, col, hcol⟩ := exists_positionOnly (2 * d) Bool _ (by simp) _ hpre
  obtain ⟨e, b, he, hb⟩ := exists_mono_positions d col
  obtain ⟨h, hh, hdiff⟩ := exists_isCube_positions he
  refine ⟨_, hf.comp (hg.comp hh), b, fun p q hpq => ?_⟩
  obtain ⟨k, hk⟩ := exists_firstDiff hpq
  exact (hcol _ _ _ (hdiff p q k hk)).trans (hb k)

/-! ## The size of the dimension -/

theorem pentation_succ (n : ℕ) : arrow 2 3 (n + 1) = arrow 2 2 (arrow 2 3 n) :=
  arrow_succ_succ 2 2 n

theorem two_mul_arrow_le (r n : ℕ) : 2 * n ≤ arrow 2 r n := by
  have h : arrow 2 0 n ≤ arrow 2 r n := binaryArrow_rank_mono n (Nat.zero_le r)
  rwa [arrow] at h

theorem two_mul_tower_le (n : ℕ) : 2 * arrow 2 2 n ≤ arrow 2 2 (n + 1) := by
  rw [tower_succ, ← arrow_one]
  exact two_mul_arrow_le 1 _

theorem two_mul_pentation_le (n : ℕ) : 2 * arrow 2 3 n ≤ arrow 2 3 (n + 1) := by
  rw [pentation_succ]
  exact two_mul_arrow_le 2 _

theorem add_eight_le_pentation (n : ℕ) : n + 8 ≤ arrow 2 3 (n + 3) := by
  have two : arrow 2 3 2 = 4 := ArrowBases.arrow_two_two 3
  have three : 2 * arrow 2 3 2 ≤ arrow 2 3 3 := two_mul_pentation_le 2
  have := (binaryArrow_strict 3).add_le_nat n 3
  omega

/-- One use of the cube lemma costs one tower. The number of colors is 2^2^s. The hypothesis asks
for less room than the conclusion gives, which pays for the added one in `prefixSize`. -/
theorem size_step {l s x : ℕ} (h : s + 4 * l + 8 ≤ x) :
    s + 4 * size l (2 ^ 2 ^ s) + 12 ≤ arrow 2 2 x := by
  have one : arrow 2 2 1 = 2 := ArrowBases.arrow_one_arg 2 2
  have self := (binaryArrow_strict 2).add_le_nat (s + 2 * l) 1
  have bound := size_le_tower (B := s + 2 * l) (h := s + 2 * l + 1) (by omega) (by omega) l s le_rfl
  have double := two_mul_tower_le (s + 2 * l + 1 + 2 * l)
  have shift := (binaryArrow_strict 2).add_le_nat 5 (s + 2 * l + 1 + 2 * l + 1)
  have again := two_mul_tower_le (5 + (s + 2 * l + 1 + 2 * l + 1))
  have mono := (binaryArrow_strict 2).monotone
    (by omega : 5 + (s + 2 * l + 1 + 2 * l + 1) + 1 ≤ x)
  omega

/-- Each position costs three towers, that is three steps of 2↑↑↑. A fourth step pays for the
larger number of colors. -/
theorem prefixSize_le (m : ℕ) : ∀ s,
    s + 4 * prefixSize m (2 ^ 2 ^ s) + 8 ≤ arrow 2 3 (4 * m + s + 3) := by
  induction m with
  | zero => intro s; simpa [prefixSize] using add_eight_le_pentation s
  | succ m ih =>
    intro s
    have colors : (2 ^ 2 ^ s) ^ 2 = 2 ^ 2 ^ (s + 1) := by rw [← pow_mul, ← pow_succ]
    have h := ih (s + 1)
    rw [prefixSize, wordSize, colors, show 4 * (m + 1) + s + 3 = 4 * m + (s + 1) + 3 + 1 + 1 + 1 by
      ring, pentation_succ, pentation_succ, pentation_succ]
    generalize prefixSize m (2 ^ 2 ^ (s + 1)) = l at *
    have first := size_step (l := l) (s := s) (x := arrow 2 3 (4 * m + (s + 1) + 3)) (by omega)
    have second := size_step ((Nat.add_le_add_left (by decide : 8 ≤ 12) _).trans first)
    have third := size_step ((Nat.add_le_add_left (by decide : 8 ≤ 12) _).trans second)
    omega

/-- The dimension for d variables is at most 2↑↑↑(2↑↑(8d + 8)), with room for the 3 by which
A(d, d) falls short of a value of 2 ↑ᵈ⁻². -/
theorem dimension_le (d : ℕ) :
    prefixSize (size (2 * d) 2) 2 + 3 ≤ arrow 2 3 (arrow 2 2 (8 * d + 8)) := by
  have positions := size_step (l := 2 * d) (s := 0) (x := 8 * d + 8) (by omega)
  have total := prefixSize_le (size (2 * d) 2) 0
  norm_num at positions total
  have := (binaryArrow_strict 3).monotone
    (by omega : 4 * size (2 * d) 2 + 3 ≤ arrow 2 2 (8 * d + 8))
  omega

/-- From six on, A(d, d) = 2 ↑ᵈ⁻² (d + 3) − 3 has at least four arrows, and four are enough. -/
theorem dimension_le_ack {d : ℕ} (hd : 6 ≤ d) : prefixSize (size (2 * d) 2) 2 ≤ ack d d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have height : 8 * (j + 6) + 8 ≤ arrow 2 3 (j + 7) := by
    have := add_eight_le_pentation (j + 1)
    have := two_mul_pentation_le (j + 4)
    have := two_mul_pentation_le (j + 5)
    have := two_mul_pentation_le (j + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have inside : arrow 2 2 (8 * (j + 6) + 8) ≤ arrow 2 4 (j + 8) :=
    calc arrow 2 2 (8 * (j + 6) + 8) ≤ arrow 2 2 (arrow 2 3 (j + 7)) :=
          (binaryArrow_strict 2).monotone height
      _ = arrow 2 3 (j + 8) := (pentation_succ (j + 7)).symm
      _ ≤ arrow 2 3 (arrow 2 4 (j + 7)) :=
          (binaryArrow_strict 3).monotone (ArrowBases.succ_le_arrow le_rfl 3 (j + 7))
      _ = arrow 2 4 (j + 8) := (arrow_succ_succ 2 3 (j + 7)).symm
  have value := DiagonalScale.ack_add_three (j + 4) (j + 6)
  have bound : prefixSize (size (2 * (j + 6)) 2) 2 + 3 ≤ arrow 2 (j + 4) (j + 6 + 3) :=
    calc _ ≤ arrow 2 3 (arrow 2 2 (8 * (j + 6) + 8)) := dimension_le (j + 6)
      _ ≤ arrow 2 3 (arrow 2 4 (j + 8)) := (binaryArrow_strict 3).monotone inside
      _ = arrow 2 4 (j + 6 + 3) := (arrow_succ_succ 2 3 (j + 8)).symm
      _ ≤ arrow 2 (j + 4) (j + 6 + 3) := binaryArrow_rank_mono _ (Nat.le_add_left 4 j)
  rw [← value] at bound
  exact Nat.le_of_add_le_add_right bound

end CubeDimensionBound
end Googology
