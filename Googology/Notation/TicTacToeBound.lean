import Googology.Notation.ShelahCube
import Googology.Notation.DenseWords

/-!
# An upper bound for four-letter tic-tac-toe spaces

This follows Lipka's variant of Shelah's argument, https://arxiv.org/abs/1905.05617, Lemma 4.
Two applications of the cube lemma give a space on which the color does not change when 0 is
replaced by 1 and 3 by 2. Only the letters 1 and 2 are left, and reversal interchanges them.

On two letters a dense set of words already contains a space, see `exists_mono_word`.
-/

namespace Googology
namespace SignedWord

open Combinatorics ShelahCube

/-- The two middle letters. -/
def mid (b : Fin 2) : Fin 4 := b.succ.castSucc

/-- A binary symbol, on the two middle letters. -/
def midSymb {d : ℕ} : Symb 2 d → Symb 4 d := Sum.map mid id

theorem value_midSymb {d : ℕ} (s : Symb 2 d) (x : Fin d → Fin 2) :
    value (midSymb s) (mid ∘ x) = mid (value s x) := by
  have rev : ∀ b, (mid b).rev = mid b.rev := by decide
  rcases s with c | ⟨j, r⟩
  · rfl
  · cases r <;> simp [midSymb, value, rev]

/-- Replace 0 by 1 and 3 by 2. -/
def clamp (a : Fin 4) : Fin 4 := merge 1 0 (merge 2 3 a)

theorem clamp_eq_mid : ∀ a, clamp a = mid (fstBit a) := by decide

theorem clamp_value {d : ℕ} (s : Symb 4 d) (x : Fin d → Fin 4) :
    clamp (value s (clamp ∘ x)) = clamp (value s x) := by
  have idem : ∀ a, clamp (clamp a) = clamp a := by decide
  have rev : ∀ a, clamp (clamp a).rev = clamp a.rev := by decide
  rcases s with c | ⟨j, r⟩
  · rfl
  · cases r <;> simp [value, idem, rev]

/-- A symbol of one space, in the coordinates of a space it is embedded in. -/
theorem exists_comp {l d N : ℕ} (space : Subspace (Fin l) (Fin 4) (Fin N))
    {w : Fin l → Symb 4 d} (hw : Proper w) :
    ∃ w' : Fin N → Symb 4 d, Proper w' ∧
      ∀ x, (fun i => value (w' i) x) = space fun k => value (w k) x := by
  refine ⟨fun i => (space.idxFun i).elim .inl w, fun j => ?_, fun x => funext fun i => ?_⟩
  · obtain ⟨k, r, hk⟩ := hw j
    obtain ⟨i, hi⟩ := space.proper k
    exact ⟨i, r, by simp [hi, hk]⟩
  · cases h : space.idxFun i <;> simp [Subspace.coe_apply, value, h]

/-- Applying the cube lemma to 2, 3 and then to 1, 0 gives a space on which only the clamped
letters matter. -/
theorem exists_clamped {l : ℕ} (color : (Fin (size (size l 2) 2) → Fin 4) → Bool) :
    ∃ space : Subspace (Fin l) (Fin 4) (Fin (size (size l 2) 2)),
      ∀ x, color (space (clamp ∘ x)) = color (space x) := by
  obtain ⟨outer, outer_eq⟩ :=
    exists_insensitive 2 3 (size l 2) Bool (size (size l 2) 2) (by simp) color
  obtain ⟨inner, inner_eq⟩ :=
    exists_insensitive 1 0 l Bool (size l 2) (by simp) fun y => color (outer y)
  let space : Subspace (Fin l) (Fin 4) (Fin (size (size l 2) 2)) :=
    ⟨fun i => (outer.idxFun i).elim .inl inner.idxFun, fun e => by
      obtain ⟨k, hk⟩ := inner.proper e
      obtain ⟨i, hi⟩ := outer.proper k
      exact ⟨i, by simp [hi, hk]⟩⟩
  have apply (x) : space x = outer (inner x) := by
    funext i
    cases h : outer.idxFun i <;> simp [space, Subspace.coe_apply, h]
  have idem : ∀ a, merge 2 3 (merge 2 3 a) = merge 2 3 a := by decide
  have inner_merge (x) : merge 2 3 ∘ inner (merge 2 3 ∘ x) = merge 2 3 ∘ inner x := by
    funext k
    cases h : inner.idxFun k <;> simp [Subspace.coe_apply, h, idem]
  refine ⟨space, fun x => ?_⟩
  calc color (space (clamp ∘ x)) = color (outer (inner (merge 1 0 ∘ (merge 2 3 ∘ x)))) := by
        rw [apply]; rfl
    _ = color (outer (inner (merge 2 3 ∘ x))) := inner_eq _
    _ = color (outer (inner x)) := by rw [← outer_eq, inner_merge, outer_eq]
    _ = color (space x) := by rw [apply]

/-- Every coloring of the four-letter words of this length has a monochromatic d-dimensional
tic-tac-toe space. -/
theorem exists_mono_space {d l N : ℕ} (hl : denseLength d 1 = l) (hN : size (size l 2) 2 = N)
    (color : (Fin N → Fin 4) → Bool) :
    ∃ (space : Subspace (Fin d) (Fin 4) (Fin N)) (flip : Fin N → Bool) (c : Bool),
      ∀ x, color (point space flip x) = c := by
  subst hN
  obtain ⟨big, clamped⟩ := exists_clamped color
  obtain ⟨c, v, proper, same⟩ := exists_mono_word hl (by simp) fun y => color (big (mid ∘ y))
  have proper' : Proper fun k => midSymb (v k) := fun j => by
    obtain ⟨k, r, hk⟩ := proper j
    exact ⟨k, r, by simp [midSymb, hk]⟩
  obtain ⟨w, hw, value_w⟩ := exists_comp big proper'
  obtain ⟨space, flip, value_space⟩ := exists_space hw
  refine ⟨space, flip, c, fun x => ?_⟩
  rw [show point space flip x = fun i => value (w i) x from funext (value_space x), value_w,
    ← clamped, ← same (fstBit ∘ x), ← clamped (mid ∘ _)]
  congr 2
  funext k
  change clamp (value (midSymb (v k)) x) = clamp (mid (value (v k) (fstBit ∘ x)))
  rw [← clamp_value _ x, ← value_midSymb]
  congr 2
  exact funext fun j => clamp_eq_mid (x j)

/-- Starting from at most 2500 dimensions, the length is below Lipka's bound. -/
theorem size_lt_tower {l : ℕ} (hl : l ≤ 2500) :
    size (size l 2) 2 + 1 < arrow 2 2 (arrow 2 2 5138) := by
  have four : arrow 2 2 4 = 65536 := by
    norm_num [tower_succ, show arrow 2 2 0 = 1 by rw [arrow]]
  refine (size_size_lt_tower (h := 4) (by omega) (by omega)).trans_le ?_
  exact (binaryArrow_strict 2).monotone ((binaryArrow_strict 2).monotone (by omega))

/-- A length below Lipka's bound suffices for six dimensions. The length stays behind an
existential quantifier so that nothing tries to compute it. -/
theorem exists_length_six :
    ∃ n, n + 1 < arrow 2 2 (arrow 2 2 5138) ∧ ∀ color : (Fin n → Fin 4) → Bool,
      ∃ (space : Subspace (Fin 6) (Fin 4) (Fin n)) (flip : Fin n → Bool) (c : Bool),
        ∀ x, color (point space flip x) = c :=
  ⟨_, size_lt_tower (by decide), exists_mono_space (d := 6) (l := 126) (by decide) rfl⟩

end SignedWord
end Googology
