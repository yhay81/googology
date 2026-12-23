import Mathlib.Order.Iterate
import Googology.Notation.Arrow
import Googology.Notation.Fish

/-!
# Fish's rows: how they grow

`rows f` is the Ackermann recursion over a first row `f`. The first part collects its order
properties for a monotone `f` above the identity. The second part compares the rows over the
successor with up-arrows, and the diagonal of those rows with one step of Graham's sequence.
The last two parts follow the number in the state through Fish's first construction, and compare
the first construction with the second.
-/

namespace Googology.Fish

/-! ## Order properties of the rows -/

theorem succ_mono : Monotone Nat.succ := fun _ _ => Nat.succ_le_succ

/-- Row `m` exceeds its argument by more than `m`. -/
theorem add_lt_rows {f : NatFn} (hf : ∀ n, n < f n) : ∀ m n, n + m < rows f m n
  | 0, n => by simpa only [rows, Nat.add_zero] using hf n
  | m + 1, 0 => by
    have := add_lt_rows hf m 1
    rw [rows]
    omega
  | m + 1, n + 1 => by
    have h₁ := add_lt_rows hf (m + 1) n
    have h₂ := add_lt_rows hf m (rows f (m + 1) n)
    rw [rows]
    omega

/-- Every row is monotone. -/
theorem rows_mono {f : NatFn} (hf : ∀ n, n < f n) (hm : Monotone f) : ∀ m, Monotone (rows f m)
  | 0 => fun a b h => by simpa only [rows] using hm h
  | m + 1 => by
    apply monotone_nat_of_le_succ
    intro n
    have := add_lt_rows hf m (rows f (m + 1) n)
    rw [rows]
    omega

/-- The next row is at least as large at every argument. -/
theorem rows_le_succ {f : NatFn} (hf : ∀ n, n < f n) (hm : Monotone f) (m : ℕ) :
    ∀ n, rows f m n ≤ rows f (m + 1) n
  | 0 => by
    rw [rows]
    exact rows_mono hf hm m (Nat.zero_le 1)
  | n + 1 => by
    have := add_lt_rows hf (m + 1) n
    rw [rows]
    exact rows_mono hf hm m (by omega)

theorem rows_level_mono {f : NatFn} (hf : ∀ n, n < f n) (hm : Monotone f) {m m' : ℕ}
    (h : m ≤ m') (n : ℕ) : rows f m n ≤ rows f m' n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rows_le_succ hf hm _ n)

theorem lt_diagonal {f : NatFn} (hf : ∀ n, n < f n) (x : ℕ) : x < diagonal f x := by
  have := add_lt_rows hf x x
  rw [diagonal]
  omega

theorem diagonal_mono {f : NatFn} (hf : ∀ n, n < f n) (hm : Monotone f) :
    Monotone (diagonal f) := fun a b h =>
  (rows_mono hf hm a h).trans (rows_level_mono hf hm h b)

/-- The first row above `f` iterates `f`, starting from 1. -/
theorem rows_one (f : NatFn) : ∀ n, rows f 1 n = f^[n + 1] 1
  | 0 => by simp [rows]
  | n + 1 => by
    rw [rows, rows_one f n, rows, ← Function.iterate_succ_apply' f]

/-! ## Rows over the successor and Graham's sequence -/

theorem rows_succ_one : ∀ n, rows Nat.succ 1 n = n + 2
  | 0 => by simp [rows]
  | n + 1 => by rw [rows, rows_succ_one n, rows]

theorem rows_succ_two : ∀ n, rows Nat.succ 2 n = 2 * n + 3
  | 0 => by rw [rows, rows_succ_one]
  | n + 1 => by rw [rows, rows_succ_two n, rows_succ_one]; ring

theorem three_mul_add_three_le_rows : ∀ n, 3 * n + 3 ≤ rows Nat.succ 3 n
  | 0 => by rw [rows, rows_succ_two]; omega
  | n + 1 => by
    have := three_mul_add_three_le_rows n
    rw [rows, rows_succ_two]
    change 3 * n + 3 ≤ rows Nat.succ (2 + 1) n at this
    omega

/-- Three rows are enough to pass from the successor to multiplication by three, so row `k + 3`
is above `3 ↑ᵏ n`, with 3 to spare. -/
theorem arrow3_add_three_le_rows : ∀ k n, arrow3 k n + 3 ≤ rows Nat.succ (k + 3) n
  | 0, n => by
    rw [arrow3_zero]
    exact three_mul_add_three_le_rows n
  | k + 1, 0 => by
    have := add_lt_rows Nat.lt_succ_self (k + 1 + 3) 0
    rw [arrow3_succ_zero]
    omega
  | k + 1, n + 1 => by
    have h₁ := arrow3_add_three_le_rows (k + 1) n
    have h₂ := arrow3_add_three_le_rows k (rows Nat.succ (k + 1 + 3) n)
    have h₃ : arrow3 k (arrow3 (k + 1) n) ≤ arrow3 k (rows Nat.succ (k + 1 + 3) n) :=
      arrow3_mono k (by omega)
    rw [arrow3_succ_succ, show k + 1 + 3 = k + 3 + 1 by omega, rows]
    rw [show k + 1 + 3 = k + 3 + 1 by omega] at h₂ h₃
    omega

/-- One application of the Ackermann diagonal makes at least one step of Graham's sequence. -/
theorem grahamSeq_succ_le_diagonal (k : ℕ) :
    grahamSeq (k + 1) + 3 ≤ diagonal Nat.succ (grahamSeq k + 3) := by
  rw [grahamSeq_succ, diagonal]
  exact (arrow3_add_three_le_rows _ 3).trans
    (rows_mono Nat.lt_succ_self succ_mono _ (by omega))

theorem grahamSeq_le_iterate {n : ℕ} (hn : 7 ≤ n) :
    ∀ k, grahamSeq k + 3 ≤ (diagonal Nat.succ)^[k] n
  | 0 => by rw [grahamSeq_zero]; exact hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (grahamSeq_succ_le_diagonal k).trans
      (diagonal_mono Nat.lt_succ_self succ_mono (grahamSeq_le_iterate hn k))

theorem diagonal_succ_one : diagonal Nat.succ 1 = 3 := by rw [diagonal, rows_succ_one]

theorem diagonal_succ_three : diagonal Nat.succ 3 = 61 := by
  simp only [diagonal, rows, rows_succ_two]

/-- The first row above the Ackermann diagonal passes `g_k` at argument `k + 1`. -/
theorem grahamSeq_lt_rows_one (k : ℕ) :
    grahamSeq k < rows (diagonal Nat.succ) 1 (k + 1) := by
  have h : (7 : ℕ) ≤ (diagonal Nat.succ)^[2] 1 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, diagonal_succ_one, diagonal_succ_three]
    decide
  have := grahamSeq_le_iterate h k
  rw [rows_one, show k + 1 + 1 = k + 2 by omega, Function.iterate_add_apply]
  omega

/-- After two inner steps from `(3, successor)` the number is above `g₆₄`. -/
theorem grahamSeq_lt_step_step : grahamSeq 64 < (step (step (3, Nat.succ))).1 := by
  have hf := lt_diagonal Nat.lt_succ_self
  have hm := diagonal_mono Nat.lt_succ_self succ_mono
  have harg := add_lt_rows hf (60 + 1) 60
  show grahamSeq 64 < diagonal (diagonal Nat.succ) (diagonal Nat.succ 3)
  rw [diagonal_succ_three]
  show grahamSeq 64 < rows (diagonal Nat.succ) (60 + 1) (60 + 1)
  rw [rows]
  calc grahamSeq 64 < rows (diagonal Nat.succ) 1 (64 + 1) := grahamSeq_lt_rows_one 64
    _ ≤ rows (diagonal Nat.succ) 1 (rows (diagonal Nat.succ) (60 + 1) 60) :=
      rows_mono hf hm 1 (by omega)
    _ ≤ rows (diagonal Nat.succ) 60 (rows (diagonal Nat.succ) (60 + 1) 60) :=
      rows_level_mono hf hm (by decide) _

/-! ## The number in the state never decreases -/

/-- The function in the pair is monotone and above the identity. -/
def Good (p : Pair) : Prop := (∀ n, n < p.2 n) ∧ Monotone p.2

/-- A transformation of pairs that keeps `Good` and never decreases the number. -/
def Climbs (s : Pair → Pair) : Prop := ∀ p, Good p → Good (s p) ∧ p.1 ≤ (s p).1

theorem step_climbs : Climbs step := fun p h =>
  ⟨⟨lt_diagonal h.1, diagonal_mono h.1 h.2⟩, (lt_diagonal h.1 p.1).le⟩

theorem Climbs.iterate {s : Pair → Pair} (hs : Climbs s) : ∀ k, Climbs s^[k]
  | 0 => fun _ h => ⟨h, le_rfl⟩
  | k + 1 => fun p h => by
    have h₁ := hs p h
    have h₂ := hs.iterate k (s p) h₁.1
    rw [Function.iterate_succ_apply]
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩

theorem le_iterate_next₁ : ∀ (k : ℕ) (p : Pair) (s : Pair → Pair), Good p → Climbs s →
    p.1 ≤ (next₁^[k] (p, s)).1.1
  | 0, _, _, _, _ => le_rfl
  | k + 1, p, s, hp, hs => by
    have ht := hs.iterate (p.2 p.1)
    have h := ht p hp
    rw [Function.iterate_succ_apply]
    exact h.2.trans (le_iterate_next₁ k _ _ h.1 ht)

/-- `g₆₄` is below the number that Fish's first construction reaches after any positive number of
outer steps. The first outer step already makes four inner steps, and two are enough. -/
theorem grahamSeq_lt_iterate_next₁ (k : ℕ) :
    grahamSeq 64 < (next₁^[k + 1] ((3, Nat.succ), step)).1.1 := by
  have h₀ : Good (3, Nat.succ) := ⟨Nat.lt_succ_self, succ_mono⟩
  have h₂ : Good (step (step (3, Nat.succ))) := (step_climbs _ (step_climbs _ h₀).1).1
  have h₄ := step_climbs.iterate 2 _ h₂
  have h₅ := le_iterate_next₁ k (step^[2] (step (step (3, Nat.succ)))) step^[4] h₄.1
    (step_climbs.iterate 4)
  rw [Function.iterate_succ_apply]
  exact grahamSeq_lt_step_step.trans_le (h₄.2.trans h₅)

/-! ## Repeated diagonals -/

/-- A monotone function above the identity. -/
def GoodFn (f : NatFn) : Prop := (∀ n, n < f n) ∧ Monotone f

theorem goodFn_succ : GoodFn Nat.succ := ⟨Nat.lt_succ_self, succ_mono⟩

theorem GoodFn.diagonal {f : NatFn} (h : GoodFn f) : GoodFn (diagonal f) :=
  ⟨lt_diagonal h.1, diagonal_mono h.1 h.2⟩

theorem GoodFn.iterate {f : NatFn} (h : GoodFn f) : ∀ k, GoodFn (Fish.diagonal^[k] f)
  | 0 => h
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (h.iterate k).diagonal

/-- The rows are monotone in the first row. -/
theorem rows_le_rows {f g : NatFn} (hg : GoodFn g) (h : ∀ n, f n ≤ g n) :
    ∀ m n, rows f m n ≤ rows g m n
  | 0, n => by simpa only [rows] using h n
  | m + 1, 0 => by
    rw [rows, rows]
    exact rows_le_rows hg h m 1
  | m + 1, n + 1 => by
    rw [rows, rows]
    exact (rows_le_rows hg h m _).trans (rows_mono hg.1 hg.2 m (rows_le_rows hg h (m + 1) n))

theorem iterate_diagonal_le {f g : NatFn} (hg : GoodFn g) (h : ∀ n, f n ≤ g n) :
    ∀ k n, diagonal^[k] f n ≤ diagonal^[k] g n
  | 0, n => h n
  | k + 1, n => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rows_le_rows (hg.iterate k) (iterate_diagonal_le hg h k) n n

theorem le_diagonal {f : NatFn} (h : GoodFn f) (x : ℕ) : f x ≤ diagonal f x := by
  simpa only [rows, diagonal] using rows_level_mono h.1 h.2 (Nat.zero_le x) x

/-- From 2 on, the diagonal is strictly above the first row. -/
theorem lt_diagonal_self {f : NatFn} (h : GoodFn f) : ∀ x, 2 ≤ x → f x < diagonal f x
  | 0, hx => by omega
  | 1, hx => by omega
  | x + 2, _ => by
    have h₁ := add_lt_rows h.1 (x + 1) (rows f (x + 1 + 1) (x + 1))
    have h₂ := add_lt_rows h.1 (x + 1 + 1) x
    have h₃ : f (x + 2) ≤ f (rows f (x + 1 + 1) x) := h.2 (by omega)
    have h₄ := rows_level_mono h.1 h.2 (Nat.zero_le (x + 1)) (rows f (x + 1 + 1) x)
    have h₅ : rows f (x + 1 + 1) (x + 1) = rows f (x + 1) (rows f (x + 1 + 1) x) := by rw [rows]
    have h₆ : diagonal f (x + 2) = rows f (x + 1) (rows f (x + 1 + 1) (x + 1)) := by
      rw [diagonal, rows]
    rw [rows] at h₄
    omega

/-- Each further diagonal adds at least one, from 2 on. -/
theorem iterate_diagonal_add_le {f : NatFn} (h : GoodFn f) (k : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    ∀ i, diagonal^[k] f x + i ≤ diagonal^[k + i] f x
  | 0 => le_rfl
  | i + 1 => by
    have h₁ := iterate_diagonal_add_le h k hx i
    have h₂ := lt_diagonal_self (h.iterate (k + i)) x hx
    rw [show k + (i + 1) = k + i + 1 by omega, Function.iterate_succ_apply']
    omega

theorem iterate_diagonal_level_mono {f : NatFn} (h : GoodFn f) {k k' : ℕ} (hk : k ≤ k') (x : ℕ) :
    diagonal^[k] f x ≤ diagonal^[k'] f x := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_diagonal (h.iterate _) x)

/-- At 3 the diagonal is above two applications of the first row. -/
theorem apply_apply_three_le_diagonal {f : NatFn} (h : GoodFn f) : f (f 3) ≤ diagonal f 3 := by
  have h₁ := h.1 1
  have h₂ := h.1 (f 1)
  have h₃ : f (f 3) ≤ f (f (f (f 1))) := h.2 (h.2 (by omega))
  exact h₃.trans ((rows_one f 3).symm.le.trans (rows_level_mono h.1 h.2 (by decide) 3))

/-! ## The first two constructions side by side -/

theorem iterate_step_snd : ∀ n, (step^[n] (3, Nat.succ)).2 = diagonal^[n] Nat.succ
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← iterate_step_snd n]
    rfl

/-- The number carried through `n` inner steps is at most the next diagonal at 3. -/
theorem iterate_step_fst_le : ∀ n, (step^[n] (3, Nat.succ)).1 ≤ diagonal^[n + 1] Nat.succ 3
  | 0 => (lt_diagonal Nat.lt_succ_self 3).le
  | n + 1 => by
    have h := goodFn_succ.iterate (n + 1)
    have h₁ : (step^[n + 1] (3, Nat.succ)).1 =
        diagonal^[n + 1] Nat.succ (step^[n] (3, Nat.succ)).1 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← iterate_step_snd n]
      rfl
    rw [h₁, Function.iterate_succ_apply' _ (n + 1)]
    exact (h.2 (iterate_step_fst_le n)).trans (apply_apply_three_le_diagonal h)

/-- The two constructions after the same number of outer steps. The first has made `n` inner steps,
the last `e` of them in one outer step; the second has the transformer `diagonal^[E]`, and its
function is well above the function `diagonal^[n] succ` of the first. The first may still
carry the larger number. -/
def Ahead (a : Pair × (Pair → Pair)) (b : Pair × Transform) : Prop :=
  ∃ n e E, a = (step^[n] (3, Nat.succ), step^[e]) ∧ b.2 = diagonal^[E] ∧ 1 ≤ e ∧ e ≤ E ∧
    3 ≤ b.1.1 ∧ GoodFn b.1.2 ∧ ∀ x, 3 ≤ x → diagonal^[2 * n + 4] Nat.succ x ≤ b.1.2 x

theorem next₂_eq (m E : ℕ) (f : NatFn) : next₂ ((m, f), diagonal^[E]) =
    ((diagonal^[E * f m] f m, star (diagonal^[E * f m]) f), diagonal^[E * f m]) := by
  simp only [next₂, ← Function.iterate_mul]

theorem goodFn_star {f : NatFn} (h : GoodFn f) (E : ℕ) : GoodFn (star (diagonal^[E]) f) := by
  constructor
  · intro x
    rw [star, ← Function.iterate_mul]
    exact (h.iterate _).1 x
  · intro x y hxy
    simp only [star, ← Function.iterate_mul]
    exact ((h.iterate _).2 hxy).trans
      (iterate_diagonal_level_mono h (Nat.mul_le_mul_left E hxy) y)

/-- One more outer step keeps the second construction ahead, and now its number is larger too. -/
theorem Ahead.next {a : Pair × (Pair → Pair)} {b : Pair × Transform} (h : Ahead a b) :
    Ahead (next₁ a) (next₂ b) ∧ (next₁ a).1.1 < (next₂ b).1.1 := by
  obtain ⟨⟨M, F⟩, S⟩ := b
  obtain ⟨n, e, E, rfl, hS, he, heE, hM, hF, hFx⟩ := h
  dsimp only at hS hM hF hFx
  subst hS
  set X := (step^[n] (3, Nat.succ)).2 (step^[n] (3, Nat.succ)).1 with hX
  have ha : next₁ (step^[n] (3, Nat.succ), step^[e]) =
      (step^[e * X + n] (3, Nat.succ), step^[e * X]) := by
    simp only [next₁, ← Function.iterate_mul, ← hX, Function.iterate_add_apply]
  -- the exponent of the first construction, bounded by a diagonal at 3
  have hX₁ : X ≤ diagonal^[n + 2] Nat.succ 3 := by
    have h₁ := goodFn_succ.iterate (n + 1)
    rw [hX, iterate_step_snd]
    refine ((goodFn_succ.iterate n).2 (iterate_step_fst_le n)).trans ?_
    refine (iterate_diagonal_level_mono goodFn_succ (Nat.le_succ n) _).trans ?_
    rw [Function.iterate_succ_apply' _ (n + 1)]
    exact apply_apply_three_le_diagonal h₁
  have hX₀ : 1 ≤ X := by
    have := (goodFn_succ.iterate n).1 (step^[n] (3, Nat.succ)).1
    rw [hX, iterate_step_snd]
    omega
  have hFM : X + (n + 2) ≤ F M := by
    have h₁ := iterate_diagonal_add_le goodFn_succ (n + 2) (x := 3) (by decide) (n + 2)
    rw [show n + 2 + (n + 2) = 2 * n + 4 by omega] at h₁
    exact (Nat.add_le_add_right hX₁ _).trans (h₁.trans ((hFx 3 le_rfl).trans (hF.2 hM)))
  have hE : e * X + n + 2 ≤ E * F M :=
    calc e * X + n + 2 ≤ e * X + e * (n + 2) := by nlinarith
      _ = e * (X + (n + 2)) := by ring
      _ ≤ E * F M := Nat.mul_le_mul heE hFM
  have hsucc : ∀ x, Nat.succ x ≤ F x := fun x => hF.1 x
  rw [ha, next₂_eq]
  refine ⟨⟨e * X + n, e * X, E * F M, rfl, rfl, Nat.mul_pos he hX₀, by omega, ?_,
    goodFn_star hF _, ?_⟩, ?_⟩
  · exact hM.trans ((hF.iterate _).1 M).le
  · intro x hx
    show _ ≤ star (diagonal^[E * F M]) F x
    rw [star, ← Function.iterate_mul]
    refine (iterate_diagonal_level_mono goodFn_succ ?_ x).trans (iterate_diagonal_le hF hsucc _ x)
    calc 2 * (e * X + n) + 4 ≤ E * F M * 3 := by omega
      _ ≤ E * F M * x := Nat.mul_le_mul_left _ hx
  · show (step^[e * X + n] (3, Nat.succ)).1 < diagonal^[E * F M] F M
    have h₁ := iterate_diagonal_add_le goodFn_succ (e * X + n + 1) (x := 3) (by decide) 1
    calc (step^[e * X + n] (3, Nat.succ)).1
        ≤ diagonal^[e * X + n + 1] Nat.succ 3 := iterate_step_fst_le _
      _ < diagonal^[e * X + n + 1 + 1] Nat.succ 3 := h₁
      _ ≤ diagonal^[E * F M] Nat.succ 3 := iterate_diagonal_level_mono goodFn_succ (by omega) 3
      _ ≤ diagonal^[E * F M] F 3 := iterate_diagonal_le hF hsucc _ 3
      _ ≤ diagonal^[E * F M] F M := (hF.iterate _).2 hM

/-- After the first outer step both transformers are fourth iterates. -/
theorem ahead_one : Ahead (next₁ ((3, Nat.succ), step)) (next₂ ((3, Nat.succ), diagonal)) := by
  refine ⟨4, 4, 4, rfl, rfl, by decide, le_rfl, ?_, goodFn_star goodFn_succ 4, ?_⟩
  · exact ((goodFn_succ.iterate 4).1 3).le
  · intro x hx
    show _ ≤ star (diagonal^[4]) Nat.succ x
    rw [star, ← Function.iterate_mul]
    exact iterate_diagonal_level_mono goodFn_succ (by omega) x

theorem ahead_iterate (k : ℕ) : Ahead (next₁^[k + 1] ((3, Nat.succ), step))
    (next₂^[k + 1] ((3, Nat.succ), diagonal)) := by
  induction k with
  | zero => exact ahead_one
  | succ k ih =>
    rw [Function.iterate_succ_apply' next₁, Function.iterate_succ_apply' next₂]
    exact ih.next.1

/-- From the second outer step on, the second construction has the larger number. -/
theorem iterate_next₁_lt_iterate_next₂ (k : ℕ) :
    (next₁^[k + 2] ((3, Nat.succ), step)).1.1 <
      (next₂^[k + 2] ((3, Nat.succ), diagonal)).1.1 := by
  rw [Function.iterate_succ_apply' next₁, Function.iterate_succ_apply' next₂]
  exact (ahead_iterate k).next.2

end Googology.Fish
