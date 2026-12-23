import Googology.Notation.ArrowIterates
import Googology.Notation.GoodsteinDigits

/-!
# The exact lengths of the Goodstein sequences of 4 and 5

Write `f₂ s = 2 ^ s * s` and let `f₃ s` apply `f₂` to `s` exactly `s` times. These are the finite
levels `Wainer.rise Nat.succ 2` and `Wainer.rise Nat.succ 3`. In the bookkeeping of
`GoodsteinDigits`, where `s` is the next base, removing one square of the base turns `s` into
`f₂ s`. Removing one cube leaves `s - 1` squares after a first step to `f₂ s`, so it turns `s`
into `f₃ s`.

The sequence of 4 reaches one square at the next base `3 * 2 ^ 27`. The sequence of 5 reaches three
cubes at the next base `f₂ (f₂ (f₂ 64)) = f₃ 4`. The sequence ends when the last digit is gone, and
the step counter is three less than the next base. So the two lengths are `3 * 2 ^ 402653211 - 3`
and `f₃ (f₃ (f₃ (f₃ 4))) - 3`, which is `f₄ 4 - 3`.
-/

namespace Googology.GoodsteinLength

open ArrowBases GoodsteinDigits Goodstein

/-! ## Squares and cubes of the base -/

private theorem le_level (r s : ℕ) : s ≤ Wainer.rise Nat.succ r s := Wainer.le_rise Nat.le_succ r s

private theorem two_mul_le_rise_two {s : ℕ} (hs : 1 ≤ s) : 2 * s ≤ Wainer.rise Nat.succ 2 s := by
  rw [rise_two]
  exact Nat.mul_le_mul_right s (Nat.le_self_pow (by omega) 2)

/-- `j` units of the third digit apply `f₂` to the next base `j` times. -/
private theorem squares {n e a : ℕ} : ∀ {j s : ℕ}, Reaches n s e (a + j) 0 0 → 5 ≤ s → e < s - 1 →
    a + j < s - 1 → Reaches n ((Wainer.rise Nat.succ 2)^[j] s) e a 0 0
  | 0, _, h, _, _, _ => h
  | j + 1, s, h, hs, he, ha => by
    have h' : Reaches n (Wainer.rise Nat.succ 2 s) e (a + j) 0 0 := by
      rw [rise_two, Nat.mul_comm]
      exact h.power hs he ha
    have := le_level 2 s
    have h'' := squares h' (by omega) (by omega) (by omega)
    exact h''

/-- One unit of the first digit leaves the largest possible third digit, at the next base `f₂ s`. -/
private theorem cube_borrow {n s e : ℕ} (h : Reaches n s (e + 1) 0 0 0) (hs : 5 ≤ s)
    (he : e + 1 < s - 1) : Reaches n (Wainer.rise Nat.succ 2 s) e (s - 1) 0 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have h1 : Reaches n (r + 1 + 1) e r r r := by
    refine h.next hs he (by omega) (by omega) (by omega) ?_
    have : (e + 1) * (r + 1) ^ 3 =
        e * (r + 1) ^ 3 + (r * (r + 1) ^ 2 + (r * (r + 1) ^ 1 + r)) + 1 := by ring
    simp only [digits]
    omega
  have h2 := h1.units (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show r = 0 + r by omega] at h2
  have h3 := h2.doubles (by omega) (by omega) (by omega) (by omega)
  rw [rise_two]
  convert h3 using 1 <;> [ring; omega]

/-- One unit of the first digit applies `f₃` to the next base. -/
private theorem cube {n s e : ℕ} (h : Reaches n s (e + 1) 0 0 0) (hs : 5 ≤ s)
    (he : e + 1 < s - 1) : Reaches n (Wainer.rise Nat.succ 3 s) e 0 0 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have h' := cube_borrow h hs he
  have := two_mul_le_rise_two (Nat.le_add_left 1 r)
  rw [show r + 1 - 1 = 0 + r by omega] at h'
  have h'' := squares h' (by omega) (by omega) (by omega)
  exact h''

/-! ## The last step -/

/-- From the last digit on, the sequence loses one unit at each step. -/
private theorem length_of_units {n : ℕ} : ∀ {d s : ℕ}, Reaches n s 0 0 0 (d + 1) → 5 ≤ s →
    d + 1 < s - 1 → (firstWitness fun t => term n t = 0) = ((s + d + 1 - 3 : ℕ) : ℕ∞)
  | 0, s, h, hs, hd => by
    have h' : Reaches n (s + 1) 0 0 0 0 := h.next hs (by omega) (by omega) (by omega) hd rfl
    refine le_antisymm h'.firstWitness_le ?_
    have := Order.add_one_le_of_lt (h.lt_firstWitness (by omega))
    rw [show s + 0 + 1 - 3 = s - 3 + 1 by omega]
    exact_mod_cast this
  | d + 1, s, h, hs, hd => by
    have h' : Reaches n (s + 1) 0 0 0 (d + 1) :=
      h.next hs (by omega) (by omega) (by omega) hd (by simp only [digits]; omega)
    rw [length_of_units h' (by omega) (by omega), show s + 1 + d + 1 = s + (d + 1) + 1 by omega]

/-- If only one square is left at the next base `s`, the sequence ends at the next base `f₂ s`. -/
private theorem length_of_square {n s : ℕ} (h : Reaches n s 0 1 0 0) (hs : 5 ≤ s) :
    (firstWitness fun t => term n t = 0) = ((Wainer.rise Nat.succ 2 s - 3 : ℕ) : ℕ∞) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have h1 := h.borrow hs (by omega) (by omega)
  rw [show r + 2 - 1 = 1 + r by omega] at h1
  have h2 := h1.doubles (by omega) (by omega) (by omega) (by omega)
  have hx : 5 ≤ 2 * (r + 2) * 2 ^ r :=
    (by omega : 5 ≤ 2 * (r + 2)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))
  have hrise : Wainer.rise Nat.succ 2 (r + 2) = 2 * (2 * (r + 2) * 2 ^ r) := by
    rw [rise_two]
    ring
  rw [hrise]
  generalize 2 * (r + 2) * 2 ^ r = x at h2 hx
  obtain ⟨d, rfl⟩ : ∃ d, x = d + 2 := ⟨x - 2, by omega⟩
  have h3 : Reaches n (d + 2 + 1) 0 0 0 (d + 1) :=
    h2.next hx (by omega) (by omega) (by omega) (by omega) (by simp only [digits, pow_one]; omega)
  rw [length_of_units h3 (by omega) (by omega), show d + 2 + 1 + d + 1 = 2 * (d + 2) by omega]

/-- If only one cube is left at the next base `s`, the sequence ends at the next base `f₃ s`. -/
private theorem length_of_cube {n s : ℕ} (h : Reaches n s 1 0 0 0) (hs : 5 ≤ s) :
    (firstWitness fun t => term n t = 0) = ((Wainer.rise Nat.succ 3 s - 3 : ℕ) : ℕ∞) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have h' := cube_borrow h hs (by omega)
  have := two_mul_le_rise_two (by omega : 1 ≤ r + 2)
  rw [show r + 2 - 1 = 1 + r by omega] at h'
  have h'' := squares h' (by omega) (by omega) (by omega)
  have grow := Function.id_le_iterate_of_id_le (le_level 2) r (Wainer.rise Nat.succ 2 (r + 2))
  rw [length_of_square h'' ((by omega : 5 ≤ Wainer.rise Nat.succ 2 (r + 2)).trans grow),
    ← Function.iterate_succ_apply' (Wainer.rise Nat.succ 2)]
  rfl

/-! ## The two lengths -/

private theorem rise_four (f : ℕ → ℕ) (r : ℕ) : Wainer.rise f (r + 1) 4 =
    Wainer.rise f r (Wainer.rise f r (Wainer.rise f r (Wainer.rise f r 4))) := rfl

/-- The sequence of 4 takes `3 * 2 ^ 402653211 - 3` steps. -/
theorem length_four :
    (firstWitness fun t => term 4 t = 0) = ((3 * 2 ^ 402653211 - 3 : ℕ) : ℕ∞) := by
  -- The next base `3 * 2 ^ 27` stays a variable, so that Lean never evaluates a power of it.
  have shape {s e : ℕ} (h : Reaches 4 s 0 1 0 0) (hs : 5 ≤ s) (hs' : s = 3 * 2 ^ 27)
      (he : e = s + 27) : (firstWitness fun t => term 4 t = 0) = ((3 * 2 ^ e - 3 : ℕ) : ℕ∞) := by
    rw [length_of_square h hs, rise_two, he, pow_add, Nat.mul_left_comm, ← hs']
  exact shape four_one_square (by decide) (by decide) (by decide)

/-- The sequence of 5 reaches three cubes of its base at the next base `f₃ 4`. -/
private theorem five_cubes : Reaches 5 (Wainer.rise Nat.succ 3 4) 3 0 0 0 := by
  have start : Reaches 5 5 3 3 3 3 := ⟨2, rfl, by decide +kernel⟩
  have h : Reaches 5 64 3 3 0 0 := Reaches.doubles (j := 3) (c := 0)
    (start.units (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
  -- The next base 64 becomes a variable, so that Lean never evaluates `f₂` three more times.
  have three {s : ℕ} (h : Reaches 5 s 3 3 0 0) (hs : 64 ≤ s) : Reaches 5 (Wainer.rise Nat.succ 2
      (Wainer.rise Nat.succ 2 (Wainer.rise Nat.succ 2 s))) 3 0 0 0 :=
    squares (a := 0) (j := 3) h (by omega) (by omega) (by omega)
  rw [rise_four]
  exact three ((rise_two 4).symm ▸ h) (rise_two 4).ge

/-- Already `f₂ (f₂ 4) = 2 ^ 70` is above `3 ↑↑ 3 = 7625597484987`. -/
theorem arrow3_two_three_add_two_le : arrow3 2 3 + 2 ≤ Wainer.rise Nat.succ 3 4 := by
  have grow (s : ℕ) : s ≤ Wainer.rise Nat.succ 2 (Wainer.rise Nat.succ 2 s) :=
    (le_level 2 s).trans (le_level 2 _)
  rw [arrow3_two_three]
  calc 7625597484987 + 2 ≤ 2 ^ 64 * 64 := by decide
    _ = Wainer.rise Nat.succ 2 (Wainer.rise Nat.succ 2 4) := by
      rw [show Wainer.rise Nat.succ 2 4 = 64 from rise_two 4, rise_two]
    _ ≤ Wainer.rise Nat.succ 3 4 := by
      rw [rise_four Nat.succ 2]
      exact grow _

/-- The sequence of 5 takes `f₄ 4 - 3` steps, where `f₄ 4` applies `f₃` four times to 4. -/
theorem length_five :
    (firstWitness fun t => term 5 t = 0) = ((Wainer.rise Nat.succ 4 4 - 3 : ℕ) : ℕ∞) := by
  -- The final base stays a variable, so that Lean never subtracts from the evaluated `f₄ 4`.
  have three {s m : ℕ} (h : Reaches 5 s 3 0 0 0) (hs : 5 ≤ s)
      (hm : m = Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 s))) :
      (firstWitness fun t => term 5 t = 0) = ((m - 3 : ℕ) : ℕ∞) := by
    subst hm
    have h1 := le_level 3 s
    have h2 := le_level 3 (Wainer.rise Nat.succ 3 s)
    exact length_of_cube (cube (cube h hs (by omega)) (by omega) (by omega)) (by omega)
  have big := arrow3_two_three_add_two_le
  rw [arrow3_two_three] at big
  exact three five_cubes ((by decide : 5 ≤ 7625597484987 + 2).trans big) (rise_four Nat.succ 3)

/-! ## The length for 5 on the arrow scale

The map `f₃` lies between tetration at a slightly smaller and at twice the argument, so each of the
last three applications of `f₃` is one step of pentation. They start from `f₃ 4`, and `3 ↑↑↑ 5`
makes its last three steps from `3 ↑↑ 3`. A fourth step of pentation passes `f₃ 4` at once. -/

private theorem two_mul_tower_lt {w s : ℕ} (h : w + 2 ≤ s) :
    2 * arrow3 2 w < Wainer.rise Nat.succ 3 s :=
  (two_mul_arrow3_succ_le 0 w).trans
    (((binaryArrow_strict 2).monotone h).trans (arrow_two_le_rise 2 (by omega)))

private theorem two_mul_rise_three_le {s w : ℕ} (h : 2 * s ≤ w) :
    2 * Wainer.rise Nat.succ 3 s ≤ arrow3 2 w :=
  (two_mul_rise_le 2 s).trans (arrow3_mono 2 (by omega))

/-- The length `f₄ 4 - 3` for 5 is above `3 ↑↑↑ 5`. -/
theorem pentation_five_lt : arrow3 3 5 < Wainer.rise Nat.succ 4 4 - 3 := by
  have three {w s m : ℕ} (hw : 2 ≤ w) (h : w + 2 ≤ s)
      (hm : m = Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 s))) :
      arrow3 2 (arrow3 2 (arrow3 2 w)) < m - 3 := by
    have g1 := three_mul_le_arrow3 2 w
    have g2 := three_mul_le_arrow3 2 (arrow3 2 w)
    have g3 := three_mul_le_arrow3 2 (arrow3 2 (arrow3 2 w))
    have h1 := two_mul_tower_lt h
    have h2 := two_mul_tower_lt (by omega : arrow3 2 w + 2 ≤ Wainer.rise Nat.succ 3 s)
    have h3 := two_mul_tower_lt (by omega : arrow3 2 (arrow3 2 w) + 2 ≤
      Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 s))
    omega
  rw [arrow3_succ_succ 2 4, arrow3_succ_succ 2 3, arrow3_succ_succ 2 2, arrow3_succ_succ 2 1,
    arrow3_one_arg]
  exact three (by rw [arrow3_two_three]; decide) arrow3_two_three_add_two_le (rise_four Nat.succ 3)

/-- The length `f₄ 4 - 3` for 5 is below `3 ↑↑↑ 6`. -/
theorem lt_pentation_six : Wainer.rise Nat.succ 4 4 - 3 < arrow3 3 6 := by
  have three {w s m : ℕ} (hs : 1 ≤ s) (h : 2 * s ≤ w)
      (hm : m = Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 s))) :
      m - 3 < arrow3 2 (arrow3 2 (arrow3 2 w)) := by
    have h3 := two_mul_rise_three_le (two_mul_rise_three_le (two_mul_rise_three_le h))
    have g1 := le_level 3 s
    have g2 := le_level 3 (Wainer.rise Nat.succ 3 s)
    have g3 := le_level 3 (Wainer.rise Nat.succ 3 (Wainer.rise Nat.succ 3 s))
    omega
  rw [arrow3_succ_succ 2 5, arrow3_succ_succ 2 4, arrow3_succ_succ 2 3, arrow3_succ_succ 2 2,
    arrow3_succ_succ 2 1, arrow3_one_arg]
  refine three ((by decide : 1 ≤ 4).trans (le_level 3 4)) (two_mul_rise_three_le ?_)
    (rise_four Nat.succ 3)
  rw [arrow3_two_three]
  decide

end Googology.GoodsteinLength
