import Googology.Notation.DiagonalScale
import Mathlib.Data.Set.Basic

/-!
# Lengths of bad sequences in boxes

A sequence is bad for a relation `r` when no earlier term is related to a later one. After a term
`x`, a bad sequence lives in the residual of `x`, the set of all `y` with `¬ r x y`. A box of
dimension 0 is a set whose elements are all related, so a bad sequence visits it at most once. A box
of dimension `d + 1` is a set in which the residual of every `x` is covered by at most `size x`
boxes of dimension `d`. The tuples of `d` natural numbers, for example, are a box of dimension `d`.

A bad sequence therefore plays a game. The state is a finite family of boxes and a clock that bounds
the size of the next term. Each term removes one box, and puts at most as many boxes of the next
lower dimension in its place as the clock says. Then the clock advances by a function `K`.

The bound treats the boxes in order of their dimension, smallest first: start at the clock and
apply, for each box of dimension `j`, level `j` of the hierarchy above `K`. One move never increases
this number, whichever box it uses. With `K = succ` the levels are the finite levels of the
Löb–Wainer hierarchy, and `n` boxes of dimension `d` bound the length by `n` iterations of level
`d`.
-/

namespace Googology.ResidualBox

open DiagonalScale

variable {α : Type*}

/-- In a box of dimension 0 all elements are related. In a box of dimension `d + 1` the elements not
above a given `x` are covered by at most `size x` boxes of dimension `d`. -/
def Box (r : α → α → Prop) (size : α → ℕ) : ℕ → Set α → Prop
  | 0, Y => ∀ x ∈ Y, ∀ y ∈ Y, r x y
  | d + 1, Y => ∀ x ∈ Y, ∃ L : List (Set α), L.length ≤ size x ∧ (∀ Z ∈ L, Box r size d Z) ∧
      ∀ y ∈ Y, ¬ r x y → ∃ Z ∈ L, y ∈ Z

/-! ## The potential -/

/-- Start at `t + 1` and apply level `j` above `K` once for each of the `n j` boxes of dimension
`j`, for `j = 0, …, D` in this order. -/
def finish (K : ℕ → ℕ) (n : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => K^[n 0] (t + 1)
  | j + 1 => (Wainer.rise K (j + 1))^[n (j + 1)] (finish K n t j)

variable {K : ℕ → ℕ}

theorem iterate_le_iterate {f : ℕ → ℕ} (hf : Inflating f) {a b x y : ℕ} (h : a ≤ b)
    (hxy : x ≤ y) : f^[a] x ≤ f^[b] y :=
  (hf.strict.monotone.iterate a hxy).trans
    (Function.monotone_iterate_of_id_le (fun _ => hf.strict.le_apply) h y)

theorem finish_mono (hK : Inflating K) {n n' : ℕ → ℕ} {t t' : ℕ} (ht : t ≤ t') :
    ∀ {D}, (∀ j ≤ D, n j ≤ n' j) → finish K n t D ≤ finish K n' t' D
  | 0, h => iterate_le_iterate hK (h 0 le_rfl) (by omega)
  | D + 1, h => iterate_le_iterate (hK.rise (D + 1)) (h _ le_rfl)
      (finish_mono hK ht fun j hj => h j (by omega))

theorem lt_finish (hK : Inflating K) (n : ℕ → ℕ) (t : ℕ) : ∀ D, t + 1 ≤ finish K n t D
  | 0 => Function.id_le_iterate_of_id_le (fun _ => hK.strict.le_apply) _ _
  | D + 1 => (lt_finish hK n t D).trans
      (Function.id_le_iterate_of_id_le (fun _ => (hK.rise (D + 1)).strict.le_apply) _ _)

/-- Advancing the clock costs at most one application of the highest level in use. -/
theorem finish_advance (hK : Inflating K) {n : ℕ → ℕ} {t t' : ℕ} (ht : t' + 1 ≤ K (t + 1)) :
    ∀ D, finish K n t' D ≤ Wainer.rise K D (finish K n t D)
  | 0 => by
    change K^[n 0] (t' + 1) ≤ K (K^[n 0] (t + 1))
    rw [← Function.iterate_succ_apply' K, Function.iterate_succ_apply]
    exact hK.strict.monotone.iterate _ ht
  | D + 1 => by
    have mono := (hK.rise (D + 1)).strict.monotone
    rw [finish, finish, ← Function.iterate_succ_apply' (Wainer.rise K (D + 1)),
      Function.iterate_succ_apply]
    exact mono.iterate _ ((finish_advance hK ht D).trans
      (rise_le_succ hK D ((Nat.le_add_left 1 t).trans (lt_finish hK n t D))))

/-- A move that replaces a box of dimension `j + 1` by at most `t` boxes of dimension `j`. -/
theorem finish_move (hK : Inflating K) {n n' : ℕ → ℕ} {t t' s j D : ℕ} (ht : t' + 1 ≤ K (t + 1))
    (hs : s ≤ t) (hD : j + 1 ≤ D) (top : n' (j + 1) + 1 ≤ n (j + 1)) (new : n' j ≤ n j + s)
    (rest : ∀ i, i ≠ j → i ≠ j + 1 → n' i ≤ n i) : finish K n' t' D ≤ finish K n t D := by
  induction D, hD using Nat.le_induction with
  | base =>
    have low : finish K n' t' j ≤ (Wainer.rise K j)^[s] (finish K n t' j) := by
      cases j with
      | zero =>
        change K^[n' 0] (t' + 1) ≤ K^[s] (K^[n 0] (t' + 1))
        rw [← Function.iterate_add_apply]
        exact iterate_le_iterate hK (by omega) le_rfl
      | succ j =>
        rw [finish, finish, ← Function.iterate_add_apply]
        exact iterate_le_iterate (hK.rise (j + 1)) (by omega)
          (finish_mono hK le_rfl fun i hi => rest i (by omega) (by omega))
    have step : finish K n' t' j ≤ Wainer.rise K (j + 1) (finish K n t j) := by
      refine low.trans (((hK.rise j).strict.monotone.iterate s
        (finish_advance hK ht j)).trans ?_)
      rw [← Function.iterate_succ_apply]
      exact iterate_le_iterate (hK.rise j) (by have := lt_finish hK n t j; omega) le_rfl
    rw [finish, finish]
    refine ((hK.rise (j + 1)).strict.monotone.iterate _ step).trans ?_
    rw [← Function.iterate_succ_apply]
    exact iterate_le_iterate (hK.rise (j + 1)) top le_rfl
  | succ D hD ih => exact iterate_le_iterate (hK.rise (D + 1)) (rest _ (by omega) (by omega)) ih

/-- A move that removes a box of dimension 0. -/
theorem finish_move_zero (hK : Inflating K) {n n' : ℕ → ℕ} {t t' : ℕ} (ht : t' + 1 ≤ K (t + 1))
    (top : n' 0 + 1 ≤ n 0) (rest : ∀ i, i ≠ 0 → n' i ≤ n i) :
    ∀ D, finish K n' t' D ≤ finish K n t D
  | 0 => by
    refine (hK.strict.monotone.iterate _ ht).trans ?_
    rw [← Function.iterate_succ_apply]
    exact iterate_le_iterate hK top le_rfl
  | D + 1 => iterate_le_iterate (hK.rise (D + 1)) (rest _ (by omega))
      (finish_move_zero hK ht top rest D)

/-- With at most `N` boxes in each dimension, the highest level is applied at most `N * (D + 1)`
times. -/
theorem finish_le_iterate (hK : Inflating K) {n : ℕ → ℕ} {N t : ℕ} :
    ∀ {D}, (∀ j ≤ D, n j ≤ N) → finish K n t D ≤ (Wainer.rise K D)^[N * (D + 1)] (t + 1)
  | 0, h => iterate_le_iterate hK (by simpa using h 0 le_rfl) le_rfl
  | D + 1, h => by
    have level (a x : ℕ) (hx : 1 ≤ x) :
        (Wainer.rise K D)^[a] x ≤ (Wainer.rise K (D + 1))^[a] x := by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ((hK.rise D).strict.monotone ih).trans (rise_le_succ hK D (hx.trans
          (Function.id_le_iterate_of_id_le (fun _ => (hK.rise (D + 1)).strict.le_apply) a x)))
    rw [finish, show N * (D + 1 + 1) = N + N * (D + 1) by ring, Function.iterate_add_apply]
    exact iterate_le_iterate (hK.rise (D + 1)) (h _ le_rfl)
      ((finish_le_iterate hK fun j hj => h j (by omega)).trans (level _ _ (by omega)))

/-! ## Bad sequences -/

/-- The number of boxes of dimension `j` in a family. -/
def boxes (L : List (ℕ × Set α)) (j : ℕ) : ℕ := (L.map Prod.fst).count j

variable {r : α → α → Prop} {size : α → ℕ}

/-- The clock of a bad sequence in a family of boxes stays below the potential. If each term has
size at most `τ i` and the clock `τ` advances at most by `K`, then `τ m < finish K _ (τ 0) D`, where
`m` is the length. -/
theorem clock_lt_finish (hK : Inflating K) {D : ℕ} : ∀ (m : ℕ) (L : List (ℕ × Set α))
    (τ : ℕ → ℕ) (v : ℕ → α), (∀ p ∈ L, p.1 ≤ D ∧ Box r size p.1 p.2) →
    (∀ i < m, ∃ p ∈ L, v i ∈ p.2) → (∀ i < m, size (v i) ≤ τ i) →
    (∀ i < m, τ (i + 1) + 1 ≤ K (τ i + 1)) → (∀ i j, i < j → j < m → ¬ r (v i) (v j)) →
    τ m + 1 ≤ finish K (boxes L) (τ 0) D
  | 0, L, τ, _, _, _, _, _, _ => lt_finish hK _ _ D
  | m + 1, L, τ, v, box, mem, bound, clock, bad => by
    obtain ⟨⟨d, Y⟩, hp, hv⟩ := mem 0 m.succ_pos
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have tail (L' : List (ℕ × Set α)) (box' : ∀ p ∈ L', p.1 ≤ D ∧ Box r size p.1 p.2)
        (mem' : ∀ i < m, ∃ p ∈ L', v (i + 1) ∈ p.2) :=
      clock_lt_finish hK m L' (fun i => τ (i + 1)) (fun i => v (i + 1)) box' mem'
        (fun i hi => bound _ (by omega)) (fun i hi => clock _ (by omega))
        fun i j hij hj => bad _ _ (by omega) (by omega)
    have old {i : ℕ} (hi : i < m) (out : v (i + 1) ∉ Y) : ∃ p ∈ A ++ B, v (i + 1) ∈ p.2 := by
      obtain ⟨p, hp, hvp⟩ := mem (i + 1) (by omega)
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨p, List.mem_append_left _ hp, hvp⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd hvp out
      · exact ⟨p, List.mem_append_right _ hp, hvp⟩
    have boxAB : ∀ p ∈ A ++ B, p.1 ≤ D ∧ Box r size p.1 p.2 := fun p hp =>
      box p (by simp only [List.mem_append, List.mem_cons] at hp ⊢; tauto)
    obtain ⟨hd, hY⟩ := box _ hp
    cases d with
    | zero =>
      refine (tail (A ++ B) boxAB fun i hi => old hi fun h =>
        bad 0 (i + 1) (by omega) (by omega) (hY _ hv _ h)).trans
        (finish_move_zero hK (clock 0 (by omega)) ?_ (fun i hi => ?_) D)
      · simp [boxes]; omega
      · simp [boxes, hi.symm]
    | succ d =>
      obtain ⟨C, hC, boxC, cover⟩ := hY _ hv
      refine (tail (A ++ B ++ C.map (Prod.mk d)) (fun p hp => ?_) fun i hi => ?_).trans
        (finish_move hK (clock 0 (by omega)) (hC.trans (bound 0 (by omega))) hd ?_ ?_
          fun i h1 h2 => ?_)
      · rcases List.mem_append.mp hp with hp | hp
        · exact boxAB p hp
        · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hp
          exact ⟨by dsimp only at hd ⊢; omega, boxC Z hZ⟩
      · by_cases h : v (i + 1) ∈ Y
        · obtain ⟨Z, hZ, hz⟩ := cover _ h (bad 0 (i + 1) (by omega) (by omega))
          exact ⟨(d, Z), List.mem_append_right _ (List.mem_map_of_mem hZ), hz⟩
        · obtain ⟨p, hp, h⟩ := old hi h
          exact ⟨p, List.mem_append_left _ hp, h⟩
      · simp [boxes, List.map_const', List.count_replicate, Function.comp_def]; omega
      · simp [boxes, List.map_const', Function.comp_def]; omega
      · simp [boxes, List.map_const', List.count_replicate, Function.comp_def,
          h1.symm, h2.symm]

end Googology.ResidualBox
