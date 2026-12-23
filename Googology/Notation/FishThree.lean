import Mathlib.Tactic.Linarith
import Googology.Notation.FishBounds

/-!
# Fish's third construction and the second

The transformations `sRow n` behind the third construction evaluate a function only at arguments
that are at least the given one. An inequality `f x ≤ g x` for `x ≥ c` therefore survives
them. The Ackermann diagonal of the second construction is below two applications of `sRow 1`, one
outer step of the second construction is below two applications of `sRow 2`, and one application of
the star of `ssOne` is above that.
-/

namespace Googology.Fish

/-- Above the identity and monotone on the positive numbers. -/
def GoodPos (f : NatFn) : Prop := (∀ x, 1 ≤ x → x < f x) ∧ ∀ x y, 1 ≤ x → x ≤ y → f x ≤ f y

theorem GoodFn.pos {f : NatFn} (h : GoodFn f) : GoodPos f :=
  ⟨fun x _ => h.1 x, fun _ _ _ hxy => h.2 hxy⟩

theorem GoodPos.add_le_iterate {f : NatFn} (h : GoodPos f) {x : ℕ} (hx : 1 ≤ x) :
    ∀ k, x + k ≤ f^[k] x
  | 0 => le_rfl
  | k + 1 => by
    have h₁ := h.add_le_iterate hx k
    have h₂ := h.1 (f^[k] x) (by omega)
    rw [Function.iterate_succ_apply']
    omega

theorem GoodPos.iterate_mono {f : NatFn} (h : GoodPos f) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∀ k, f^[k] x ≤ f^[k] y
  | 0 => hxy
  | k + 1 => by
    have h₁ := h.add_le_iterate hx k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.2 _ _ (by omega) (h.iterate_mono hx hxy k)

theorem GoodPos.iterate_level_mono {f : NatFn} (h : GoodPos f) {x k k' : ℕ} (hx : 1 ≤ x)
    (hk : k ≤ k') : f^[k] x ≤ f^[k'] x := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₁ := h.add_le_iterate hx k
  have h₂ := h.add_le_iterate (x := f^[k] x) (by omega) i
  rw [Nat.add_comm k i, Function.iterate_add_apply]
  omega

theorem iterate_le_iterate {f g : NatFn} (hf : GoodPos f) (hg : GoodPos g) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x, c ≤ x → f x ≤ g x) {x : ℕ} (hx : c ≤ x) : ∀ k, f^[k] x ≤ g^[k] x
  | 0 => le_rfl
  | k + 1 => by
    have h₁ := hf.add_le_iterate (hc.trans hx) k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _ (by omega)).trans (hg.2 _ _ (by omega) (iterate_le_iterate hf hg hc h hx k))

/-! ## Transformations that look only upwards -/

/-- A transformation that keeps `GoodPos`, never makes a function smaller, and respects an
inequality that holds from some positive argument on. -/
structure Nice (t : Transform) : Prop where
  good : ∀ f, GoodPos f → GoodPos (t f)
  le : ∀ f, GoodPos f → ∀ x, 1 ≤ x → f x ≤ t f x
  mono : ∀ f g, GoodPos f → GoodPos g → ∀ c, 1 ≤ c → (∀ x, c ≤ x → f x ≤ g x) →
    ∀ x, c ≤ x → t f x ≤ t g x

theorem Nice.iterate {t : Transform} (h : Nice t) : ∀ k, Nice t^[k]
  | 0 => ⟨fun _ hf => hf, fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ hfg => hfg⟩
  | k + 1 => by
    have ih := h.iterate k
    rw [Function.iterate_succ']
    exact ⟨fun f hf => h.good _ (ih.good f hf),
      fun f hf x hx => (ih.le f hf x hx).trans (h.le _ (ih.good f hf) x hx),
      fun f g hf hg c hc hfg =>
        h.mono _ _ (ih.good f hf) (ih.good g hg) c hc (ih.mono f g hf hg c hc hfg)⟩

theorem Nice.iterate_level_mono {t : Transform} (h : Nice t) {f : NatFn} (hf : GoodPos f)
    {k k' x : ℕ} (hk : k ≤ k') (hx : 1 ≤ x) : t^[k] f x ≤ t^[k'] f x := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h.le _ ((h.iterate _).good f hf) x hx)

/-- Taking the level from the argument keeps a rising family of transformations nice. -/
theorem nice_diagonal {s : ℕ → Transform} (hs : ∀ n, Nice (s n))
    (hle : ∀ f, GoodPos f → ∀ m n x, m ≤ n → 1 ≤ x → s m f x ≤ s n f x)
    {φ : ℕ → ℕ} (hφ : Monotone φ) : Nice fun f x => s (φ x) f x where
  good f hf := ⟨fun x hx => ((hs (φ x)).good f hf).1 x hx, fun x y hx hxy =>
    (((hs (φ x)).good f hf).2 x y hx hxy).trans (hle f hf _ _ y (hφ hxy) (hx.trans hxy))⟩
  le f hf x hx := (hs (φ x)).le f hf x hx
  mono f g hf hg c hc hfg x hx := (hs (φ x)).mono f g hf hg c hc hfg x hx

theorem Nice.star {t : Transform} (h : Nice t) : Nice (star t) :=
  nice_diagonal h.iterate (fun _ hf _ _ _ hmn hx => h.iterate_level_mono hf hmn hx) monotone_id

theorem nice_sRow_zero : Nice (sRow 0) where
  good f hf := by
    refine ⟨fun x hx => ?_, fun x y hx hxy => ?_⟩
    · have := hf.add_le_iterate hx x
      show x < f^[x] x
      omega
    · exact (hf.iterate_mono hx hxy x).trans (hf.iterate_level_mono (hx.trans hxy) hxy)
  le f hf x hx := hf.iterate_level_mono (k := 1) hx hx
  mono f g hf hg c hc hfg x hx := iterate_le_iterate hf hg hc hfg hx x

theorem nice_sRow : ∀ n, Nice (sRow n)
  | 0 => nice_sRow_zero
  | n + 1 => (nice_sRow n).star

theorem iterate_sRow_le {n k x : ℕ} {f : NatFn} (hf : GoodPos f) (hk : k ≤ x) (hx : 1 ≤ x) :
    (sRow n)^[k] f x ≤ sRow (n + 1) f x :=
  (nice_sRow n).iterate_level_mono hf hk hx

theorem sRow_level_mono {f : NatFn} (hf : GoodPos f) (m n x : ℕ) (h : m ≤ n) (hx : 1 ≤ x) :
    sRow m f x ≤ sRow n f x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iterate_sRow_le (k := 1) hf hx hx)

theorem nice_ssOne : Nice ssOne :=
  nice_diagonal nice_sRow (fun _ hf m n x h hx => sRow_level_mono hf m n x h hx)
    (φ := fun x => x - 1) fun _ _ h => Nat.sub_le_sub_right h 1

/-- Every row applies the function at least twice, from 2 on. -/
theorem apply_apply_le_sRow (n : ℕ) {f : NatFn} (hf : GoodPos f) {x : ℕ} (hx : 2 ≤ x) :
    f (f x) ≤ sRow n f x :=
  (hf.iterate_level_mono (k := 2) (by omega) hx).trans
    (sRow_level_mono hf 0 n x (Nat.zero_le n) (by omega))

theorem lt_sRow (n : ℕ) {f : NatFn} (hf : GoodPos f) {x : ℕ} (hx : 2 ≤ x) : f x < sRow n f x := by
  have h₁ := hf.1 x (by omega)
  exact (hf.1 (f x) (by omega)).trans_le (apply_apply_le_sRow n hf hx)

/-! ## The Ackermann diagonal is below two applications of `sRow 1` -/

theorem two_mul_le_sRow_zero {f : NatFn} (hf : GoodPos f) {x : ℕ} (hx : 1 ≤ x) :
    2 * x ≤ sRow 0 f x := by
  have := hf.add_le_iterate hx x
  show 2 * x ≤ f^[x] x
  omega

theorem rows_succ_eq (f : NatFn) (m : ℕ) : ∀ n, rows f (m + 1) n = (rows f m)^[n + 1] 1
  | 0 => by rw [rows]; rfl
  | n + 1 => by rw [rows, rows_succ_eq f m n, ← Function.iterate_succ_apply' (rows f m)]

theorem rows_le_iterate_sRow {f : NatFn} (hf : GoodFn f) :
    ∀ m n, 2 ≤ n → rows f m n ≤ (sRow 0)^[2 * m] f n
  | 0, n, _ => by rw [rows]; exact le_rfl
  | m + 1, n, hn => by
    have hr : GoodPos (rows f m) :=
      ⟨fun x _ => by have := add_lt_rows hf.1 m x; omega,
        fun _ _ _ hxy => rows_mono hf.1 hf.2 m hxy⟩
    have hG := (nice_sRow_zero.iterate (2 * m)).good f hf.pos
    have hI := nice_sRow_zero.good _ hG
    set G := (sRow 0)^[2 * m] f with hGdef
    have hy : n ≤ sRow 0 G n := (hI.1 n (by omega)).le
    rw [rows_succ_eq, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Function.iterate_succ_apply' (sRow 0), Function.iterate_succ_apply' (sRow 0), ← hGdef]
    calc (rows f m)^[n + 1] 1 ≤ (rows f m)^[n + 1] n := hr.iterate_mono le_rfl (by omega) _
      _ ≤ G^[n + 1] n :=
        iterate_le_iterate hr hG (by decide) (fun x hx => rows_le_iterate_sRow hf m x hx) hn _
      _ ≤ G^[n + n] n := hG.iterate_level_mono (by omega) (by omega)
      _ = G^[n] (sRow 0 G n) := Function.iterate_add_apply G n n n
      _ ≤ G^[sRow 0 G n] (sRow 0 G n) := hG.iterate_level_mono (by omega) hy
      _ ≤ sRow 0 (sRow 0 G) n := apply_apply_le_sRow 0 hI hn

theorem diagonal_le_sRow_one {f : NatFn} (hf : GoodFn f) (x : ℕ) (hx : 2 ≤ x) :
    diagonal f x ≤ (sRow 1)^[2] f x := by
  have hR := (nice_sRow 1).good f hf.pos
  have hy : 2 * x ≤ sRow 1 f x := (two_mul_le_sRow_zero hf.pos (by omega)).trans
    (sRow_level_mono hf.pos 0 1 x (by decide) (by omega))
  calc diagonal f x ≤ (sRow 0)^[2 * x] f x := rows_le_iterate_sRow hf x x hx
    _ ≤ (sRow 0)^[2 * x] f (sRow 1 f x) :=
      ((nice_sRow_zero.iterate _).good f hf.pos).2 _ _ (by omega) (by omega)
    _ ≤ sRow 1 f (sRow 1 f x) := iterate_sRow_le hf.pos hy (by omega)
    _ ≤ sRow 1 (sRow 1 f) x := apply_apply_le_sRow 1 hR hx

theorem iterate_diagonal_le_sRow_one {f : NatFn} (hf : GoodFn f) :
    ∀ j x, 2 ≤ x → diagonal^[j] f x ≤ (sRow 1)^[2 * j] f x
  | 0, _, _ => le_rfl
  | j + 1, x, hx => by
    rw [Function.iterate_succ_apply', show 2 * (j + 1) = 2 + 2 * j by omega,
      Function.iterate_add_apply]
    exact (diagonal_le_sRow_one (hf.iterate j) x hx).trans
      (((nice_sRow 1).iterate 2).mono _ _ (hf.iterate j).pos
        (((nice_sRow 1).iterate _).good f hf.pos) 2 (by decide)
        (iterate_diagonal_le_sRow_one hf j) x hx)

/-! ## One outer step of the second construction is below two applications of `sRow 2` -/

theorem two_pow_mul_le_iterate {f : NatFn} (hf : GoodPos f) {x : ℕ} (hx : 1 ≤ x) :
    ∀ k, 2 ^ k * x ≤ (sRow 0 f)^[k] x
  | 0 => by simp
  | k + 1 => by
    have h₁ := two_pow_mul_le_iterate hf hx k
    have h₂ := (nice_sRow_zero.good f hf).add_le_iterate hx k
    have h₃ := two_mul_le_sRow_zero hf (x := (sRow 0 f)^[k] x) (by omega)
    rw [Function.iterate_succ_apply', pow_succ]
    linarith

theorem two_mul_mul_le_sRow_two {f : NatFn} (hf : GoodPos f) {x : ℕ} (hx : 3 ≤ x) :
    2 * (x * f x) ≤ sRow 2 f x := by
  have h₁ := nice_sRow_zero.good f hf
  have h₂ := nice_sRow_zero.good _ h₁
  set w := sRow 0 (sRow 0 f) x with hw
  have hw₁ : 2 * x ≤ w := two_mul_le_sRow_zero h₁ (by omega)
  have hw₂ : f x ≤ w :=
    (nice_sRow_zero.le f hf x (by omega)).trans (nice_sRow_zero.le _ h₁ x (by omega))
  calc 2 * (x * f x) = 2 * x * f x := by ring
    _ ≤ w * w := Nat.mul_le_mul hw₁ hw₂
    _ ≤ 2 ^ w * w := Nat.mul_le_mul_right w Nat.lt_two_pow_self.le
    _ ≤ sRow 0 (sRow 0 f) w := two_pow_mul_le_iterate hf (by omega) w
    _ ≤ (sRow 0)^[3] f x := apply_apply_le_sRow 0 h₂ (by omega)
    _ ≤ sRow 1 f x := iterate_sRow_le hf hx (by omega)
    _ ≤ sRow 2 f x := sRow_level_mono hf 1 2 x (by decide) (by omega)

/-- The state of the second construction, bounded by a number `c` and a function `H`. -/
def Below (b : Pair × Transform) (c : ℕ) (H : NatFn) : Prop :=
  ∃ E, b.2 = diagonal^[E] ∧ E ≤ c ∧ b.1.1 ≤ c ∧ 3 ≤ c ∧ GoodFn b.1.2 ∧ GoodPos H ∧
    ∀ x, c ≤ x → b.1.2 x ≤ H x

theorem Below.next {b : Pair × Transform} {c : ℕ} {H : NatFn} (h : Below b c H) :
    Below (next₂ b) (sRow 2 (sRow 2 H) c) (sRow 2 (sRow 2 H)) := by
  obtain ⟨⟨m, f⟩, S⟩ := b
  obtain ⟨E, hS, hE, hm, hc, hf, hH, hfH⟩ := h
  dsimp only at hS hm hf hfH
  subst hS
  have hQ := (nice_sRow 2).good H hH
  have hQQ := (nice_sRow 2).good _ hQ
  have hE' : E * f m ≤ c * H c := Nat.mul_le_mul hE ((hf.2 hm).trans (hfH c le_rfl))
  have hy : 2 * (c * H c) ≤ sRow 2 H c := two_mul_mul_le_sRow_two hH hc
  have hcQ : c < sRow 2 H c := hQ.1 c (by omega)
  have hc' : sRow 2 H (sRow 2 H c) ≤ sRow 2 (sRow 2 H) c := apply_apply_le_sRow 2 hQ (by omega)
  have hQc : sRow 2 H c < sRow 2 H (sRow 2 H c) := hQ.1 _ (by omega)
  -- iterated diagonals at `x`, once the number of iterations is below `sRow 2 H x`
  have key : ∀ j x, c ≤ x → 2 * j ≤ sRow 2 H x → diagonal^[j] f x ≤ sRow 2 (sRow 2 H) x := by
    intro j x hx hj
    have hxQ : x < sRow 2 H x := hQ.1 x (by omega)
    calc diagonal^[j] f x ≤ (sRow 1)^[2 * j] f x := iterate_diagonal_le_sRow_one hf j x (by omega)
      _ ≤ (sRow 1)^[2 * j] H x :=
        ((nice_sRow 1).iterate _).mono f H hf.pos hH c (by omega) hfH x hx
      _ ≤ (sRow 1)^[2 * j] H (sRow 2 H x) :=
        (((nice_sRow 1).iterate _).good H hH).2 _ _ (by omega) hxQ.le
      _ ≤ sRow 2 H (sRow 2 H x) := iterate_sRow_le hH hj (by omega)
      _ ≤ sRow 2 (sRow 2 H) x := apply_apply_le_sRow 2 hQ (by omega)
  rw [next₂_eq]
  refine ⟨E * f m, rfl, by omega, ?_, by omega, goodFn_star hf _, hQQ, ?_⟩
  · exact ((hf.iterate _).2 hm).trans (key _ c le_rfl (by omega))
  · intro x hx
    show star (diagonal^[E * f m]) f x ≤ _
    rw [star, ← Function.iterate_mul]
    refine key _ x (by omega) ?_
    calc 2 * (E * f m * x) = 2 * (E * f m) * x := by ring
      _ ≤ x * H x := Nat.mul_le_mul (by omega) (hH.1 x (by omega)).le
      _ ≤ 2 * (x * H x) := by omega
      _ ≤ sRow 2 H x := two_mul_mul_le_sRow_two hH (by omega)

/-! ## The third construction -/

/-- One application of the star of `ssOne` is above two applications of `sRow 2`, from 3 on. -/
theorem sRow_two_two_lt_star {f : NatFn} (hf : GoodPos f) {x : ℕ} (hx : 3 ≤ x) :
    sRow 2 (sRow 2 f) x < star ssOne f x := by
  have hle : ∀ g, GoodPos g → ∀ y, 3 ≤ y → sRow 2 g y ≤ ssOne g y := fun g hg y hy =>
    sRow_level_mono hg 2 (y - 1) y (by omega) (by omega)
  have hQ := (nice_sRow 2).good f hf
  have hS := nice_ssOne.good f hf
  have hSS := nice_ssOne.good _ hS
  calc sRow 2 (sRow 2 f) x ≤ sRow 2 (ssOne f) x :=
        (nice_sRow 2).mono _ _ hQ hS 3 (by decide) (hle f hf) x hx
    _ ≤ ssOne (ssOne f) x := hle _ hS x hx
    _ < sRow 2 (ssOne (ssOne f)) x := lt_sRow 2 hSS (by omega)
    _ ≤ ssOne^[3] f x := hle _ hSS x hx
    _ ≤ star ssOne f x := nice_ssOne.iterate_level_mono hf hx (by omega)

/-- After `k + 1` steps of each kind, with `N ≥ k + 1` applications of the star of `ssOne` to the
successor, the third construction bounds the second. -/
theorem below_iterate (N : ℕ) : ∀ k, k ≤ N → ∃ c H,
    Below (next₂^[k] ((3, Nat.succ), diagonal)) c H ∧
    (∀ x, 3 ≤ x → H x ≤ (star ssOne)^[k] Nat.succ x) ∧
    c ≤ ((star ssOne)^[N] Nat.succ)^[k] 3 ∧
    (1 ≤ k → c < ((star ssOne)^[N] Nat.succ)^[k] 3)
  | 0, _ => ⟨3, Nat.succ, ⟨1, rfl, by decide, le_rfl, le_rfl, goodFn_succ, goodFn_succ.pos,
      fun _ _ => le_rfl⟩, fun _ _ => le_rfl, le_rfl, fun h => absurd h (by decide)⟩
  | k + 1, hk => by
    obtain ⟨c, H, hb, hH, hc, -⟩ := below_iterate N k (by omega)
    have hT := nice_ssOne.star
    have hgood := (hT.iterate k).good _ goodFn_succ.pos
    have hN := (hT.iterate N).good _ goodFn_succ.pos
    obtain ⟨-, -, -, -, hc3, -, hHgood, -⟩ := id hb
    have hstep : ∀ x, 3 ≤ x →
        sRow 2 (sRow 2 H) x < (star ssOne)^[k + 1] Nat.succ x := by
      intro x hx
      rw [Function.iterate_succ_apply']
      exact (((nice_sRow 2).iterate 2).mono _ _ hHgood hgood 3 (by decide) hH x hx).trans_lt
        (sRow_two_two_lt_star hgood hx)
    have hlt : sRow 2 (sRow 2 H) c < ((star ssOne)^[N] Nat.succ)^[k + 1] 3 := by
      rw [Function.iterate_succ_apply' ((star ssOne)^[N] Nat.succ)]
      exact ((hstep c hc3).trans_le
        (hT.iterate_level_mono goodFn_succ.pos hk (by omega))).trans_le
          (hN.2 _ _ (by omega) hc)
    refine ⟨_, _, ?_, fun x hx => (hstep x hx).le, hlt.le, fun _ => hlt⟩
    rw [Function.iterate_succ_apply' next₂]
    exact hb.next

/-- The second construction after `N ≥ 1` outer steps is below the third with the same `N`. -/
theorem iterate_next₂_lt_iterate_star (N : ℕ) (hN : 1 ≤ N) :
    (next₂^[N] ((3, Nat.succ), diagonal)).1.1 < ((star ssOne)^[N] Nat.succ)^[N] 3 := by
  obtain ⟨c, H, ⟨_, _, _, hm, _⟩, _, _, hlt⟩ := below_iterate N N le_rfl
  exact hm.trans_lt (hlt hN)

end Googology.Fish
