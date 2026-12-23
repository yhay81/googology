import Mathlib.Order.Iterate
import Googology.Notation.Arrow
import Googology.Notation.Fish

/-!
# Fish's rows: how they grow

`rows f` is the Ackermann recursion over a first row `f`. The first part collects its order
properties for a monotone `f` above the identity. The second part compares the rows over the
successor with up-arrows, and the diagonal of those rows with one step of Graham's sequence.
The last part follows the number in the state through Fish's first construction.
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

end Googology.Fish
