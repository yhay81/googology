import Googology.Notation.FishThree
import Googology.Notation.LinearArrayOrder

/-!
# Fish's constructions against linear arrays

The Ackermann diagonal and the second control of a linear array do the same work. Raising the first
control of an array iterates it, as one more row does, and raising the second control feeds a value
back into the first one, as the diagonal does. The transformation `star (diagonal^[E])` in Fish's
second construction corresponds in the same way to one more unit of the third control. All arrays
here have base three, and the controls are stored less one as in `LinearArray.Order.run`.

* `Above g rest` says that the rows over `g` are above the arrays whose controls after the first are
  `rest`, with 3 to spare. A diagonal raises the second control (`Above.diagonal`) and a star raises
  the third (`Above.star`).
* `Under s f cs` says that `f` is below the array with controls `cs` after the argument and the
  value are both shifted by `s`. The same two steps preserve it (`Under.diagonal`, `Under.star`).
  The shift grows with the number `E` in the star, so that the third control still rises by only
  one.
* The transformation `sRow i` of the third construction corresponds to one unit of control `i`, for
  arrays of any length (`run_le_sRow_tower`).
-/

namespace Googology.FishArray

open Fish LinearArray.Order

/-! ## Arrays of base three -/

theorem three_pow_le_run (cs : List ℕ) {b : ℕ} (hb : 1 ≤ b) : 3 ^ b ≤ run 3 cs b := by
  rw [← run_zeros 3 cs.length b]
  exact run_controls_le le_rfl hb le_rfl (zeros_le cs)

theorem run_mono (cs : List ℕ) {b d : ℕ} (hb : 1 ≤ b) (h : b ≤ d) : run 3 cs b ≤ run 3 cs d :=
  run_controls_le le_rfl hb h (controls_le_refl cs)

theorem two_mul_lt_three_pow (n : ℕ) : 2 * n < 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem two_mul_lt_run (cs : List ℕ) {b : ℕ} (hb : 1 ≤ b) : 2 * b < run 3 cs b :=
  (two_mul_lt_three_pow b).trans_le (three_pow_le_run cs hb)

/-- Each unit of the prime adds at least one to the value. -/
theorem run_add_le (cs : List ℕ) {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    run 3 cs b + i ≤ run 3 cs (b + i) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have := run_strict le_rfl (by omega : 1 ≤ b + i) (Nat.lt_succ_self _) cs
    rw [Nat.succ_eq_add_one, add_assoc] at this
    omega

theorem run_first_succ (c : ℕ) (rest : List ℕ) {b : ℕ} (hb : 1 ≤ b) :
    run 3 ((c + 1) :: rest) (b + 1) = run 3 (c :: rest) (run 3 ((c + 1) :: rest) b) :=
  run_pivot_succ 3 0 c rest hb

theorem run_second_succ (d : ℕ) (rest : List ℕ) {b : ℕ} (hb : 1 ≤ b) :
    run 3 (0 :: (d + 1) :: rest) (b + 1) =
      run 3 ((run 3 (0 :: (d + 1) :: rest) b - 1) :: d :: rest) 3 :=
  run_pivot_succ 3 1 d rest hb

theorem run_third_succ (e : ℕ) (rest : List ℕ) {b : ℕ} (hb : 1 ≤ b) :
    run 3 (0 :: 0 :: (e + 1) :: rest) (b + 1) =
      run 3 (2 :: (run 3 (0 :: 0 :: (e + 1) :: rest) b - 1) :: e :: rest) 3 :=
  run_pivot_succ 3 2 e rest hb

/-- Units of the prime can be moved to the first control. -/
theorem run_shift_first (c i : ℕ) (rest : List ℕ) {b : ℕ} (hb : 2 ≤ b) :
    run 3 (c :: rest) (b + i) ≤ run 3 ((c + i) :: rest) b := by
  induction i generalizing b with
  | zero => exact le_rfl
  | succ i ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have := two_mul_lt_run ((c + i + 1) :: rest) (show 1 ≤ b by omega)
    rw [show b + 1 + (i + 1) = b + 2 + i by omega, ← add_assoc c,
      run_first_succ (c + i) rest (by omega)]
    exact (ih (by omega)).trans (run_mono _ (by omega) (by omega))

/-- Units of the prime can be moved to the second control. -/
theorem run_shift_second (d i : ℕ) (rest : List ℕ) {b : ℕ} (hb : 2 ≤ b) :
    run 3 (0 :: d :: rest) (b + i) ≤ run 3 (0 :: (d + i) :: rest) b := by
  induction i generalizing b with
  | zero => exact le_rfl
  | succ i ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have := two_mul_lt_run (0 :: (d + i + 1) :: rest) (show 1 ≤ b by omega)
    rw [show b + 1 + (i + 1) = b + 2 + i by omega, ← add_assoc d,
      run_second_succ (d + i) rest (by omega)]
    calc run 3 (0 :: d :: rest) (b + 2 + i)
        ≤ run 3 (0 :: (d + i) :: rest) (b + 2) := ih (by omega)
      _ ≤ run 3 (0 :: (d + i) :: rest) (3 + b) := run_mono _ (by omega) (by omega)
      _ ≤ run 3 ((0 + b) :: (d + i) :: rest) 3 := run_shift_first 0 b _ (by decide)
      _ ≤ _ := run_controls_le le_rfl (by decide) le_rfl
        (.cons (by omega) (controls_le_refl _))

/-! ## Rows above arrays -/

/-- The rows over `g` are above the arrays that end in `rest`, with 3 to spare. -/
def Above (g : NatFn) (rest : List ℕ) : Prop :=
  ∀ c b, 1 ≤ b → run 3 (c :: rest) b + 3 ≤ rows g (c + 4) b

/-- Rows and first controls iterate in the same way, so the smallest first control is enough. -/
theorem above_of_first {g : NatFn} (hg : GoodFn g) {rest : List ℕ}
    (first : ∀ b, 1 ≤ b → run 3 (0 :: rest) b + 3 ≤ rows g 4 b) : Above g rest := by
  intro c
  induction c with
  | zero => exact first
  | succ c ih =>
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have := add_lt_rows hg.1 (c + 1 + 4) 1
      rw [run_one]
      omega
    | succ b hb ihb =>
      have pos := run_pos (by decide : 0 < 3) ((c + 1) :: rest) hb
      rw [run_first_succ c rest hb, show c + 1 + 4 = c + 4 + 1 by omega, rows]
      rw [show c + 1 + 4 = c + 4 + 1 by omega] at ihb
      exact (ih _ pos).trans (rows_mono hg.1 hg.2 _ (by omega))

/-- Over the successor these are the up-arrows with base three. -/
theorem above_succ (k : ℕ) : Above Nat.succ (List.replicate k 0) := by
  intro c b _
  rw [← List.singleton_append, run_append_zeros]
  change LinearArray.value 3 b [c + 1] + 3 ≤ _
  rw [LinearArray.three_entries]
  exact arrow3_add_three_le_rows (c + 1) b

/-- The diagonal raises the second control. -/
theorem Above.diagonal {g : NatFn} (hg : GoodFn g) {d : ℕ} {rest : List ℕ}
    (h : Above g (d :: rest)) : Above (diagonal g) ((d + 1) :: rest) := by
  refine above_of_first hg.diagonal fun b hb => ?_
  induction b, hb using Nat.le_induction with
  | base =>
    have := add_lt_rows hg.diagonal.1 4 1
    rw [run_one]
    omega
  | succ b hb ih =>
    have pos := two_mul_lt_run (0 :: (d + 1) :: rest) hb
    rw [run_second_succ d rest hb, rows]
    generalize run 3 (0 :: (d + 1) :: rest) b = r at ih pos ⊢
    generalize rows (Fish.diagonal g) 4 b = y at ih ⊢
    calc run 3 ((r - 1) :: d :: rest) 3 + 3 ≤ rows g (r - 1 + 4) 3 := h _ 3 (by decide)
      _ ≤ rows g y 3 := rows_level_mono hg.1 hg.2 (by omega) 3
      _ ≤ rows g y y := rows_mono hg.1 hg.2 y (by omega)
      _ = rows (Fish.diagonal g) 0 y := by rw [rows]; rfl
      _ ≤ rows (Fish.diagonal g) 3 y :=
        rows_level_mono hg.diagonal.1 hg.diagonal.2 (Nat.zero_le 3) y

theorem Above.iterate {g : NatFn} (hg : GoodFn g) {d : ℕ} {rest : List ℕ}
    (h : Above g (d :: rest)) : ∀ n, Above (Fish.diagonal^[n] g) ((d + n) :: rest)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (h.iterate hg n).diagonal (hg.iterate n)

/-- The star of any positive number of diagonals raises the third control. -/
theorem Above.star {g : NatFn} (hg : GoodFn g) {e E : ℕ} {rest : List ℕ} (hE : 1 ≤ E)
    (h : Above g (0 :: e :: rest)) :
    Above (star (Fish.diagonal^[E]) g) (0 :: (e + 1) :: rest) := by
  have hs := goodFn_star hg E
  refine above_of_first hs fun b hb => ?_
  induction b, hb using Nat.le_induction with
  | base =>
    have := add_lt_rows hs.1 4 1
    rw [run_one]
    omega
  | succ b hb ih =>
    have pos := two_mul_lt_run (0 :: 0 :: (e + 1) :: rest) hb
    rw [run_third_succ e rest hb, rows]
    generalize run 3 (0 :: 0 :: (e + 1) :: rest) b = r at ih pos ⊢
    generalize rows (Fish.star (Fish.diagonal^[E]) g) 4 b = y at ih ⊢
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    have hr := hg.iterate r
    have level := h.iterate hg r 2 3 (by decide)
    rw [Nat.zero_add] at level
    calc run 3 (2 :: r :: e :: rest) 3 + 3 ≤ rows (Fish.diagonal^[r] g) 6 3 := level
      _ ≤ rows (Fish.diagonal^[r] g) y 3 := rows_level_mono hr.1 hr.2 (by omega) 3
      _ ≤ rows (Fish.diagonal^[r] g) y y := rows_mono hr.1 hr.2 y (by omega)
      _ = Fish.diagonal^[r + 1] g y := by rw [Function.iterate_succ_apply']; rfl
      _ ≤ Fish.diagonal^[E * y] g y := iterate_diagonal_level_mono hg (by nlinarith) y
      _ = Fish.star (Fish.diagonal^[E]) g y := by rw [Fish.star, ← Function.iterate_mul]
      _ = rows (Fish.star (Fish.diagonal^[E]) g) 0 y := by rw [rows]
      _ ≤ rows (Fish.star (Fish.diagonal^[E]) g) 3 y :=
        rows_level_mono hs.1 hs.2 (Nat.zero_le 3) y

/-- One diagonal at a number from four on is above the array at prime three. -/
theorem Above.lt_diagonal {g : NatFn} (hg : GoodFn g) {rest : List ℕ} (h : Above g rest) {x : ℕ}
    (hx : 4 ≤ x) : run 3 (0 :: rest) 3 < Fish.diagonal g x := by
  have h₁ : _ ≤ rows g 4 3 := h 0 3 (by decide)
  have h₂ := rows_level_mono hg.1 hg.2 hx 3
  have h₃ := rows_mono hg.1 hg.2 x (show 3 ≤ x by omega)
  rw [Fish.diagonal]
  omega

/-! ## Rows below arrays -/

/-- The function `f` is below the array with controls `cs`, up to a shift by `s` on both sides. -/
def Under (s : ℕ) (f : NatFn) (cs : List ℕ) : Prop := ∀ x, f x + s ≤ run 3 cs (x + s)

theorem under_succ (k : ℕ) : Under 2 Nat.succ (List.replicate k 0) := by
  intro x
  have := two_mul_lt_run (List.replicate k 0) (show 1 ≤ x + 2 by omega)
  omega

/-- Row `m` over `f` raises the first control by `m`. -/
theorem Under.rows {s c : ℕ} {f : NatFn} {rest : List ℕ} (hs : 2 ≤ s) (h : Under s f (c :: rest)) :
    ∀ m, Under s (rows f m) ((c + m) :: rest)
  | 0 => fun x => by rw [Fish.rows]; exact h x
  | m + 1 => by
    have ih := h.rows hs m
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
    intro x
    induction x with
    | zero =>
      have := two_mul_lt_run ((c + m + 1) :: rest) (show 1 ≤ t by omega)
      rw [Fish.rows, Nat.zero_add, ← add_assoc c, run_first_succ _ _ (by omega)]
      exact (ih 1).trans (run_mono _ (by omega) (by omega))
    | succ x ihx =>
      rw [Fish.rows, show x + 1 + (t + 1) = x + (t + 1) + 1 by omega, ← add_assoc c,
        run_first_succ _ _ (by omega)]
      exact (ih _).trans (run_mono _ (by omega) ihx)

/-- The diagonal raises the second control by one, without any loss. -/
theorem Under.diagonal {s d : ℕ} {f : NatFn} {rest : List ℕ} (hs : 2 ≤ s)
    (h : Under s f (0 :: d :: rest)) : Under s (diagonal f) (0 :: (d + 1) :: rest) := by
  intro x
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
  have big := two_mul_lt_run (0 :: (d + 1) :: rest) (show 1 ≤ x + t by omega)
  rw [← add_assoc x, run_second_succ d rest (by omega)]
  calc Fish.diagonal f x + (t + 1) ≤ run 3 ((0 + x) :: d :: rest) (x + (t + 1)) := h.rows hs x x
    _ ≤ run 3 ((0 + x) :: d :: rest) (3 + (x + t - 2)) := run_mono _ (by omega) (by omega)
    _ ≤ run 3 ((0 + x + (x + t - 2)) :: d :: rest) 3 := run_shift_first _ _ _ (by decide)
    _ ≤ _ := run_controls_le le_rfl (by decide) le_rfl (.cons (by omega) (controls_le_refl _))

theorem Under.iterate {s d : ℕ} {f : NatFn} {rest : List ℕ} (hs : 2 ≤ s)
    (h : Under s f (0 :: d :: rest)) : ∀ n, Under s (Fish.diagonal^[n] f) (0 :: (d + n) :: rest)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (h.iterate hs n).diagonal hs

/-- The star of `E` diagonals raises the third control by one, at the price of a larger shift. -/
theorem Under.star {s e : ℕ} {f : NatFn} {rest : List ℕ} (hs : 2 ≤ s) (E : ℕ)
    (h : Under s f (0 :: 0 :: e :: rest)) :
    Under (E + s + 2) (star (Fish.diagonal^[E]) f) (0 :: 0 :: (e + 1) :: rest) := by
  intro x
  have big : E * x + (x + s) + (E + s + 2) + 1 ≤ 3 ^ (x + (E + s + 1)) := by
    have h₁ := two_mul_lt_three_pow x
    have h₂ := two_mul_lt_three_pow (E + s + 1)
    rw [pow_add]
    calc E * x + (x + s) + (E + s + 2) + 1 ≤ (2 * x + 1) * (2 * (E + s + 1) + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul h₁ h₂
  replace big := big.trans (three_pow_le_run (0 :: 0 :: (e + 1) :: rest) (by omega))
  have level := h.iterate hs (E * x) x
  rw [Nat.zero_add] at level
  rw [Fish.star, ← Function.iterate_mul, show x + (E + s + 2) = x + (E + s + 1) + 1 by omega,
    run_third_succ e rest (by omega)]
  calc Fish.diagonal^[E * x] f x + (E + s + 2)
      ≤ run 3 (0 :: (E * x) :: e :: rest) (x + s) + (E + s + 2) := by omega
    _ ≤ run 3 (0 :: (E * x) :: e :: rest) (x + s + (E + s + 2)) := run_add_le _ (by omega) _
    _ ≤ run 3 (0 :: (E * x) :: e :: rest) (3 + (x + s + (E + s + 2))) :=
      run_mono _ (by omega) (by omega)
    _ ≤ run 3 (0 :: (E * x + (x + s + (E + s + 2))) :: e :: rest) 3 :=
      run_shift_second _ _ _ (by decide)
    _ ≤ _ := run_controls_le le_rfl (by decide) le_rfl
      (.cons (by decide) (.cons (by omega) (controls_le_refl _)))

/-! ## The first construction

After `n` inner steps the function is `diagonal^[n] succ` and the number is at most
`diagonal^[n + 1] succ 3`. One outer step multiplies `n` by at most the value of that function,
which one more unit of the prime does for the array `{3, b, 1, 1, 2}`.
-/

theorem mul_self_le_three_pow (n : ℕ) : n * n ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => have := two_mul_lt_three_pow n; rw [pow_succ]; nlinarith

theorem iterate_diagonal_succ_le (n : ℕ) :
    diagonal^[n] Nat.succ 3 ≤ run 3 [0, n + 2] 3 := by
  have h : diagonal^[n] Nat.succ 3 + 2 ≤ run 3 [0, 0 + n] (3 + 2) :=
    (under_succ 2).iterate le_rfl n 3
  have := run_shift_second (0 + n) 2 [] (by decide : 2 ≤ 3)
  rw [Nat.zero_add] at h this
  omega

theorem next₁_eq (n e : ℕ) : next₁ (step^[n] (3, Nat.succ), step^[e]) =
    (step^[e * diagonal^[n] Nat.succ (step^[n] (3, Nat.succ)).1 + n] (3, Nat.succ),
      step^[e * diagonal^[n] Nat.succ (step^[n] (3, Nat.succ)).1]) := by
  simp only [next₁, ← Function.iterate_mul, iterate_step_snd, Function.iterate_add_apply]

/-- The state of the first construction after `k + 1` outer steps, with bounds on the number of
inner steps. -/
theorem iterate_next₁ : ∀ k, ∃ n e, next₁^[k + 1] ((3, Nat.succ), step) =
    (step^[n] (3, Nat.succ), step^[e]) ∧ 2 ^ k ≤ e ∧ e ≤ n ∧ n + 8 ≤ run 3 [0, 0, 1] (k + 3)
  | 0 => ⟨4, 4, rfl, by decide, le_rfl,
      (by decide : 4 + 8 ≤ 3 ^ 3).trans (three_pow_le_run _ (by decide))⟩
  | k + 1 => by
    obtain ⟨n, e, hs, he, hen, hn⟩ := iterate_next₁ k
    refine ⟨_, _, by rw [Function.iterate_succ_apply', hs, next₁_eq], ?_, Nat.le_add_right _ _, ?_⟩
    all_goals
      have good := goodFn_succ.iterate n
      have good' := goodFn_succ.iterate (n + 1)
      have low := good.1 (step^[n] (3, Nat.succ)).1
      have high : diagonal^[n] Nat.succ (step^[n] (3, Nat.succ)).1 ≤
          diagonal^[n + 2] Nat.succ 3 := by
        refine (good.2 (iterate_step_fst_le n)).trans ?_
        refine (iterate_diagonal_level_mono goodFn_succ (Nat.le_succ n) _).trans ?_
        rw [Function.iterate_succ_apply' _ (n + 1)]
        exact apply_apply_three_le_diagonal good'
      have start : 3 ≤ (step^[n] (3, Nat.succ)).1 :=
        (step_climbs.iterate n (3, Nat.succ) goodFn_succ).2
      generalize diagonal^[n] Nat.succ (step^[n] (3, Nat.succ)).1 = X at low high ⊢
    · rw [pow_succ]
      exact Nat.mul_le_mul he (by omega)
    · rw [show k + 1 + 3 = k + 3 + 1 by omega, run_third_succ 0 [] (by omega)]
      generalize run 3 [0, 0, 1] (k + 3) = r at hn ⊢
      have hr : run 3 [0, n + 4] 3 ≤ run 3 [0, r - 1] 3 :=
        run_controls_le le_rfl (by decide) le_rfl (.cons le_rfl (.cons (by omega) .nil))
      have hX := high.trans ((iterate_diagonal_succ_le (n + 2)).trans hr)
      have hn' : n + 8 ≤ run 3 [0, r - 1] 3 := by
        have h₁ := run_shift_second 0 (n + 4) [] (by decide : 2 ≤ 3)
        have h₂ := two_mul_lt_run [0, 0] (show 1 ≤ 3 + (n + 4) by omega)
        rw [Nat.zero_add] at h₁
        omega
      have two : run 3 [1, r - 1] 2 = run 3 [0, r - 1] 3 := by
        rw [run_first_succ 0 [r - 1] le_rfl, run_one]
      have three := run_first_succ 0 [r - 1] (show 1 ≤ 2 by decide)
      rw [two] at three
      generalize run 3 [0, r - 1] 3 = Y at hX hn' three
      have grow := (mul_self_le_three_pow Y).trans (three_pow_le_run [0, r - 1] (by omega))
      calc e * X + n + 8 ≤ Y * Y := by nlinarith [Nat.mul_le_mul hen hX]
        _ ≤ run 3 [1, r - 1] 3 := grow.trans_eq three.symm
        _ ≤ run 3 (2 :: (r - 1) :: 0 :: []) 3 := by
          rw [← run_append_zeros 3 1 [1, r - 1]]
          exact run_controls_le le_rfl (by decide) le_rfl (.cons (by decide) (controls_le_refl _))

/-- The first construction passes an array once it has made more inner steps than the second
control. -/
theorem lt_iterate_next₁ {k d : ℕ} (h : d + 2 ≤ 2 ^ k) :
    run 3 [0, d] 3 < (next₁^[k + 1] ((3, Nat.succ), step)).1.1 := by
  obtain ⟨n, e, hs, he, hen, -⟩ := iterate_next₁ k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [hs, Function.iterate_succ_apply']
  change _ < diagonal (step^[m] (3, Nat.succ)).2 (step^[m] (3, Nat.succ)).1
  have start : 4 ≤ (step^[m] (3, Nat.succ)).1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    rw [Function.iterate_succ_apply]
    have h₀ : Good (3, Nat.succ) := goodFn_succ
    exact (lt_diagonal goodFn_succ.1 3).trans_le (step_climbs.iterate i _ (step_climbs _ h₀).1).2
  rw [iterate_step_snd]
  have h₁ := ((above_succ 1).iterate goodFn_succ m).lt_diagonal (goodFn_succ.iterate m) start
  exact (run_controls_le le_rfl (by decide) le_rfl
    (.cons le_rfl (.cons (by omega) .nil))).trans_lt h₁

theorem iterate_next₁_le (k : ℕ) :
    (next₁^[k + 1] ((3, Nat.succ), step)).1.1 ≤ run 3 [0, 0, 1] (k + 4) := by
  obtain ⟨n, e, hs, -, -, hn⟩ := iterate_next₁ k
  rw [hs, run_third_succ 0 [] (by omega), show [2, run 3 [0, 0, 1] (k + 3) - 1, 0] =
    [2, run 3 [0, 0, 1] (k + 3) - 1] ++ List.replicate 1 0 from rfl, run_append_zeros]
  exact ((iterate_step_fst_le n).trans (iterate_diagonal_succ_le (n + 1))).trans
    (run_controls_le le_rfl (by decide) le_rfl (.cons (by decide) (.cons (by omega) .nil)))

/-! ## The second construction

After `k` outer steps the function in the state is a `k`-fold star over the successor, so the third
control is exactly `k`. The number, the exponent and the shift are bounded together by iterates of a
single array whose third control is at least the number of steps.
-/

theorem iterate_next₂_above : ∀ k, ∃ m f E, next₂^[k] ((3, Nat.succ), diagonal) =
    ((m, f), diagonal^[E]) ∧ GoodFn f ∧ 1 ≤ E ∧ k + 3 ≤ m ∧ Above f [0, k]
  | 0 => ⟨3, Nat.succ, 1, rfl, goodFn_succ, le_rfl, le_rfl, above_succ 2⟩
  | k + 1 => by
    obtain ⟨m, f, E, hs, hf, hE, hm, h⟩ := iterate_next₂_above k
    have hE' : 1 ≤ E * f m := Nat.mul_pos hE (by have := hf.1 m; omega)
    refine ⟨_, _, _, by rw [Function.iterate_succ_apply', hs, next₂_eq], goodFn_star hf _, hE', ?_,
      h.star hf hE'⟩
    have := (hf.iterate (E * f m)).1 m
    omega

/-- The second construction passes the array whose third control is the number of steps before. -/
theorem lt_iterate_next₂ {k : ℕ} (hk : 1 ≤ k) :
    run 3 [0, 0, k] 3 < (next₂^[k + 1] ((3, Nat.succ), diagonal)).1.1 := by
  obtain ⟨m, f, E, hs, hf, hE, hm, h⟩ := iterate_next₂_above k
  have hE' : 1 ≤ E * f m := Nat.mul_pos hE (by have := hf.1 m; omega)
  rw [Function.iterate_succ_apply', hs, next₂_eq]
  exact (h.lt_diagonal hf (by omega)).trans_le (iterate_diagonal_level_mono hf hE' m)

theorem iterate_next₂_under (K : ℕ) : ∀ k ≤ K, ∃ m f E s, next₂^[k] ((3, Nat.succ), diagonal) =
    ((m, f), diagonal^[E]) ∧ 2 ≤ s ∧ Under s f [0, 0, k] ∧
      m ≤ (run 3 [0, 0, K])^[4 * k] 3 ∧ E ≤ (run 3 [0, 0, K])^[4 * k] 3 ∧
      s ≤ (run 3 [0, 0, K])^[4 * k] 3
  | 0, _ => ⟨3, Nat.succ, 1, 2, rfl, le_rfl, under_succ 3, le_rfl,
      (by decide : 1 ≤ 3), (by decide : 2 ≤ 3)⟩
  | k + 1, hk => by
    obtain ⟨m, f, E, s, hs, h2, h, hm, hE, hsN⟩ := iterate_next₂_under K k (by omega)
    refine ⟨_, _, _, _, by rw [Function.iterate_succ_apply', hs, next₂_eq], by omega,
      h.star h2 _, ?_⟩
    have apply_le (j : ℕ) (hj : j ≤ K) {b d : ℕ} (hb : 1 ≤ b) (hd : b ≤ d) :
        run 3 [0, 0, j] b ≤ run 3 [0, 0, K] d :=
      run_controls_le le_rfl hb hd (.cons le_rfl (.cons le_rfl (.cons hj .nil)))
    have big {b : ℕ} (hb : 1 ≤ b) := two_mul_lt_run [0, 0, K] hb
    have square {b : ℕ} (hb : 1 ≤ b) : b * b ≤ run 3 [0, 0, K] b :=
      (mul_self_le_three_pow b).trans (three_pow_le_run _ hb)
    have start : 2 ≤ (run 3 [0, 0, K])^[4 * k] 3 := h2.trans hsN
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, Function.iterate_add_apply]
    generalize (run 3 [0, 0, K])^[4 * k] 3 = N at hm hE hsN start ⊢
    change _ ≤ run 3 _ (run 3 _ (run 3 _ (run 3 _ N))) ∧
      _ ≤ run 3 _ (run 3 _ (run 3 _ (run 3 _ N))) ∧ _ ≤ run 3 _ (run 3 _ (run 3 _ (run 3 _ N)))
    have value : f m ≤ run 3 [0, 0, K] (run 3 [0, 0, K] N) := by
      have h₁ := h m
      have h₂ := apply_le k (by omega) (show 1 ≤ m + s by omega)
        (show m + s ≤ run 3 [0, 0, K] N by have := big (show 1 ≤ N by omega); omega)
      omega
    have b₁ := big (show 1 ≤ N by omega)
    have b₂ := big (show 1 ≤ run 3 [0, 0, K] N by omega)
    have s₃ := square (show 1 ≤ run 3 [0, 0, K] (run 3 [0, 0, K] N) by omega)
    generalize run 3 [0, 0, K] (run 3 [0, 0, K] N) = v at value b₂ s₃ ⊢
    have exponent : E * f m + 2 * N + 3 ≤ run 3 [0, 0, K] v := by
      have := Nat.mul_le_mul hE value
      nlinarith
    have b₄ := big (show 1 ≤ run 3 [0, 0, K] v by omega)
    refine ⟨?_, by omega, by omega⟩
    have level := h.iterate h2 (E * f m) m
    rw [Nat.zero_add] at level
    have b₅ := two_mul_lt_run [0, 0, k + 1] (show 1 ≤ E * f m + 2 * N + 2 by omega)
    calc diagonal^[E * f m] f m ≤ run 3 [0, E * f m, k] (m + s) := by omega
      _ ≤ run 3 [0, E * f m, k] (3 + (m + s)) := run_mono _ (by omega) (by omega)
      _ ≤ run 3 [0, E * f m + (m + s), k] 3 := run_shift_second _ _ _ (by decide)
      _ ≤ run 3 [0, 0, k + 1] (E * f m + 2 * N + 2 + 1) := by
        rw [run_third_succ k [] (by omega)]
        exact run_controls_le le_rfl (by decide) le_rfl
          (.cons (by decide) (.cons (by omega) (controls_le_refl _)))
      _ ≤ _ := apply_le (k + 1) hk (by omega) exponent

theorem iterate_next₂_le (K : ℕ) :
    (next₂^[K] ((3, Nat.succ), diagonal)).1.1 ≤ run 3 [1, 0, K] (4 * K + 1) := by
  obtain ⟨m, f, E, s, hs, -, -, hm, -⟩ := iterate_next₂_under K K le_rfl
  rw [hs]
  exact hm.trans_eq (run_pivot 3 0 0 (4 * K) [0, K]).symm

/-! ## The third construction

Read the controls from the last one to the first and apply `sRow i` as often as control `i` says.
The result, applied as often as its argument says, is above the array.
-/

/-- Control `c` in place `i` stands for `c` applications of `sRow i`, later controls first. -/
def tower (g : NatFn) : ℕ → List ℕ → NatFn
  | _, [] => g
  | i, c :: cs => (sRow i)^[c] (tower g (i + 1) cs)

theorem tower_good {g : NatFn} (hg : GoodPos g) : ∀ i cs, GoodPos (tower g i cs)
  | _, [] => hg
  | i, c :: cs => ((nice_sRow i).iterate c).good _ (tower_good hg (i + 1) cs)

theorem tower_zeros (g : NatFn) (rest : List ℕ) :
    ∀ k i, tower g i (List.replicate k 0 ++ rest) = tower g (i + k) rest
  | 0, _ => rfl
  | k + 1, i => by
    rw [List.replicate_succ, List.cons_append, show i + (k + 1) = i + 1 + k by omega]
    exact tower_zeros g rest k (i + 1)

theorem tower_succ (g : NatFn) (i c : ℕ) (cs : List ℕ) :
    tower g i ((c + 1) :: cs) = sRow i (tower g i (c :: cs)) :=
  Function.iterate_succ_apply' _ _ _

/-- Stored controls of two (printed threes), with one more application of the first row, are
absorbed by the next place. -/
theorem sRow_tower_twos_le {g : NatFn} (hg : GoodPos g) (rest : List ℕ) {x : ℕ} (hx : 3 ≤ x) :
    ∀ k i, sRow i (tower g i (List.replicate k 2 ++ rest)) x ≤ sRow (i + k) (tower g (i + k) rest) x
  | 0, _ => le_rfl
  | k + 1, i => by
    rw [List.replicate_succ, List.cons_append, show i + (k + 1) = i + 1 + k by omega]
    exact (iterate_sRow_le (k := 3) (tower_good hg _ _) hx (by omega)).trans
      (sRow_tower_twos_le hg rest hx k (i + 1))

/-- The tower of transformations given by the controls is above the array. -/
theorem run_le_sRow_tower {g : NatFn} (hg : GoodPos g) (h : ∀ x, 3 ≤ x → 3 * x ≤ g x)
    (cs : List ℕ) : ∀ b, 3 ≤ b → run 3 cs b ≤ sRow 0 (tower g 0 cs) b := by
  induction cs using controls_induction with
  | zeros k =>
    intro b hb
    have base : tower g 0 (List.replicate k 0) = g := by
      simpa [tower] using tower_zeros g [] k 0
    have power : ∀ m, 3 ^ m * b ≤ g^[m] b := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := h (g^[m] b) (by have := hg.add_le_iterate (show 1 ≤ b by omega) m; omega)
        rw [Function.iterate_succ_apply', pow_succ]
        nlinarith
    rw [run_zeros, base]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (power b)
  | pivot k n rest ih =>
    intro b hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    set F := tower g k ((n + 1) :: rest) with hF
    have good : GoodPos F := tower_good hg _ _
    have one (x : ℕ) (hx : 3 ≤ x) : step 3 k n rest x ≤ F x := by
      cases k with
      | zero =>
        rw [hF, tower_succ]
        exact ih [] rfl x hx
      | succ k =>
        have h₁ := ih (List.replicate k 2 ++ [x - 1]) (by simp) 3 le_rfl
        rw [List.append_assoc] at h₁
        have h₂ := sRow_tower_twos_le hg ((x - 1) :: n :: rest) (le_refl 3) k 0
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ x by omega)
        rw [Nat.zero_add, ← tower_succ] at h₂
        refine (h₁.trans h₂).trans ?_
        rw [hF, tower_succ g (k + 1), Nat.add_sub_cancel]
        exact (((nice_sRow k).iterate (y + 1)).good _
          (tower_good hg (k + 1) (n :: rest))).2 _ _ (by decide) hx
    have all : ∀ i, (step 3 k n rest)^[i] 3 ≤ F^[i] 3 := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i ihi =>
        have grow : 3 ≤ (step 3 k n rest)^[i] 3 := by
          rw [← run_pivot]
          exact (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i + 1)).trans
            (three_pow_le_run _ (by omega))
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (one _ grow).trans (good.2 _ _ (by omega) ihi)
    rw [run_pivot, tower_zeros, Nat.zero_add]
    calc (step 3 k n rest)^[m] 3 ≤ F^[m] 3 := all m
      _ ≤ F^[m] (m + 1) := good.iterate_mono (by decide) hb m
      _ ≤ F^[m + 1] (m + 1) := good.iterate_level_mono (by omega) (Nat.le_succ m)

/-- An array with `L` printed ones between the prime and a last entry of two is below one
application of `ssOne`. -/
theorem run_long_le_ssOne {g : NatFn} (hg : GoodPos g) (h : ∀ x, 3 ≤ x → 3 * x ≤ g x) {L x : ℕ}
    (hx : L + 2 ≤ x) (hx' : 3 ≤ x) :
    run 3 (List.replicate L 0 ++ [1]) 3 ≤ ssOne g x := by
  have good := (nice_sRow L).good g hg
  have h₁ := run_le_sRow_tower hg h (List.replicate L 0 ++ [1]) 3 le_rfl
  rw [tower_zeros, Nat.zero_add] at h₁
  calc run 3 (List.replicate L 0 ++ [1]) 3 ≤ sRow 0 (sRow L g) 3 := h₁
    _ ≤ sRow 0 (sRow L g) x := (nice_sRow_zero.good _ good).2 _ _ (by decide) hx'
    _ ≤ sRow L (sRow L g) x := sRow_level_mono good 0 L x (Nat.zero_le L) (by omega)
    _ ≤ sRow (L + 1) g x := iterate_sRow_le (k := 2) hg (by omega) (by omega)
    _ ≤ ssOne g x := sRow_level_mono hg _ _ x (by omega) (by omega)

/-- The third construction with at least one star and seven applications passes an array
whose length is itself the value of an array of one hundred entries. -/
theorem run_long_long_lt (N k : ℕ) {L : ℕ}
    (hL : L + 2 ≤ run 3 (List.replicate 98 0 ++ [1]) 3) :
    run 3 (List.replicate L 0 ++ [1]) 3 < ((star ssOne)^[N + 1] Nat.succ)^[k + 7] 3 := by
  set g := sRow 0 (sRow 0 Nat.succ) with hgdef
  have hsucc := goodFn_succ.pos
  have hS := nice_ssOne.good _ hsucc
  have hg : GoodPos g := ((nice_sRow_zero.iterate 2).good _ hsucc)
  have h3 : ∀ x, 3 ≤ x → 3 * x ≤ g x := fun x hx => by
    have h₁ := two_pow_mul_le_iterate hsucc (x := x) (by omega) x
    have h₂ : 3 ≤ 2 ^ x := hx.trans Nat.lt_two_pow_self.le
    exact (Nat.mul_le_mul_right x h₂).trans h₁
  set G := (star ssOne)^[N + 1] Nat.succ with hG
  have hT := nice_ssOne.star
  have good : GoodPos G := (hT.iterate _).good _ hsucc
  have above : ∀ x, 3 ≤ x → ssOne g x ≤ G x := by
    intro x hx
    have inner : ∀ y, 3 ≤ y → g y ≤ ssOne (ssOne Nat.succ) y := by
      have low {f : NatFn} (hf : GoodPos f) (y : ℕ) (hy : 3 ≤ y) : sRow 0 f y ≤ ssOne f y :=
        sRow_level_mono hf 0 (y - 1) y (by omega) (by omega)
      exact fun y hy => (nice_sRow_zero.mono _ _ (nice_sRow_zero.good _ hsucc) hS 3 (by decide)
        (low hsucc) y hy).trans (low hS y hy)
    calc ssOne g x ≤ ssOne^[3] Nat.succ x :=
          nice_ssOne.mono _ _ hg (nice_ssOne.good _ hS) 3 (by decide) inner x hx
      _ ≤ star ssOne Nat.succ x := nice_ssOne.iterate_level_mono hsucc hx (by omega)
      _ ≤ G x := hT.iterate_level_mono hsucc (k := 1) (by omega) (by omega)
  have triple (x : ℕ) (hx : 3 ≤ x) : 3 * x ≤ G x :=
    ((h3 x hx).trans (nice_ssOne.le _ hg x (by omega))).trans (above x hx)
  have first := triple 3 le_rfl
  have second := triple (G 3) (by omega)
  have third := triple (G (G 3)) (by omega)
  have fourth := triple (G (G (G 3))) (by omega)
  have length := (run_long_le_ssOne hg h3 (L := 98) (x := G (G (G (G 3)))) (by omega)
    (by omega)).trans (above _ (by omega))
  have fifth := triple (G (G (G (G 3)))) (by omega)
  have value := (run_long_le_ssOne hg h3 (L := L) (x := G (G (G (G (G 3))))) (by omega)
    (by omega)).trans (above _ (by omega))
  calc run 3 (List.replicate L 0 ++ [1]) 3 ≤ G^[6] 3 := value
    _ < G^[7] 3 := by
      rw [Function.iterate_succ_apply' G 6]
      exact good.1 _ (by have := good.add_le_iterate (show 1 ≤ 3 by decide) 6; omega)
    _ ≤ G^[k + 7] 3 := good.iterate_level_mono (by decide) (by omega)

end Googology.FishArray
