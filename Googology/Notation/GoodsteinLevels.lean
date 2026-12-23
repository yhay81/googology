import Googology.Notation.DiagonalScale
import Googology.Notation.FirstWitness
import Googology.Notation.Goodstein

/-!
# Goodstein sequences pass the levels of the Löb–Wainer hierarchy

A Goodstein sequence that stands at b ^ (b q + r) in base b goes on at least until its base is
level ω·q + r of the hierarchy at b. The proof follows the definition of the levels. Write c for
b + 1. The next term is one less than a power of c, so it is at least b copies of the next lower
power. The copies are used up one after the other. While the last copy runs down, the others only
change their base, and each copy applies the level below once to the base. A power b ^ (b (q + 1))
is above b ^ (b q + b - 1) in the same way, and this is the step to the next limit level.

Hence b ^ (b ^ 2) reaches level ω² at b. In base two, numbers from 2 ^ (2 ^ 2) = 16 on have a
leading power whose exponent is at least the square of the base as soon as the base is three. The
rest of the number is enough to raise the base above the start.
-/

namespace Googology.GoodsteinLevels

open Goodstein DiagonalScale

/-! ### Hereditary base change -/

theorem rebase_zero {b c : ℕ} (hb : 2 ≤ b) : rebase b c 0 hb = 0 := by
  rw [rebase]
  simp

/-- The base change treats the leading digit separately. -/
theorem rebase_lead {b c k d r : ℕ} (hb : 2 ≤ b) (hd : d < b) (hr : r < b ^ k) :
    rebase b c (d * b ^ k + r) hb = d * c ^ rebase b c k hb + rebase b c r hb := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · simp
  have hpos : 0 < b ^ k := Nat.pow_pos (by omega)
  have low : b ^ k ≤ d * b ^ k + r :=
    (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_right _ _)
  have high : d * b ^ k + r < b ^ (k + 1) := by
    have := Nat.mul_le_mul_right (b ^ k) (Nat.succ_le_of_lt hd)
    rw [Nat.succ_mul] at this
    rw [pow_succ']
    omega
  have hlog : Nat.log b (d * b ^ k + r) = k :=
    (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨low, high⟩
  have hdiv : (d * b ^ k + r) / b ^ k = d := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (d * b ^ k + r) % b ^ k = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [rebase, dite_eq_right (by omega)]
  simp only [hlog, hdiv, hmod]

theorem rebase_small {b c d : ℕ} (hb : 2 ≤ b) (hd : d < b) : rebase b c d hb = d := by
  simpa [rebase_zero] using rebase_lead (c := c) (k := 0) (r := 0) hb hd (by simp)

theorem rebase_pow {b c : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    rebase b c (b ^ k) hb = c ^ rebase b c k hb := by
  simpa [rebase_zero] using rebase_lead (c := c) (k := k) (d := 1) (r := 0) hb (by omega)
    (Nat.pow_pos (by omega))

/-- Base change keeps the order. -/
theorem rebase_strict {b c : ℕ} (hb : 2 ≤ b) (hc : b ≤ c) :
    StrictMono (fun n => rebase b c n hb) := by
  suffices ∀ m n, n < m → rebase b c n hb < rebase b c m hb from fun n m h => this m n h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- Both numbers split at the leading power b ^ k of m.
  have split (x k : ℕ) (hx : x < b ^ (k + 1)) :
      rebase b c x hb = x / b ^ k * c ^ rebase b c k hb + rebase b c (x % b ^ k) hb := by
    have pos : 0 < b ^ k := Nat.pow_pos (by omega)
    have hd : x / b ^ k < b := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← pow_succ'])
    have h := rebase_lead (c := c) hb hd (Nat.mod_lt x pos)
    rwa [Nat.div_add_mod' x (b ^ k)] at h
  intro n hn
  obtain ⟨k, low, high⟩ : ∃ k, b ^ k ≤ m ∧ m < b ^ (k + 1) :=
    ⟨Nat.log b m, Nat.pow_log_le_self b (by omega), Nat.lt_pow_succ_log_self (by omega) m⟩
  have pos : 0 < b ^ k := Nat.pow_pos (by omega)
  have rest (x : ℕ) : rebase b c (x % b ^ k) hb < c ^ rebase b c k hb := by
    have hx := Nat.mod_lt x pos
    generalize x % b ^ k = y at hx
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [rebase_zero]
      exact Nat.pow_pos (by omega)
    obtain ⟨j, hj, hj'⟩ : ∃ j, b ^ j ≤ y ∧ y < b ^ (j + 1) :=
      ⟨Nat.log b y, Nat.pow_log_le_self b (by omega), Nat.lt_pow_succ_log_self (by omega) y⟩
    have posj : 0 < b ^ j := Nat.pow_pos (by omega)
    have digit : y / b ^ j < b := (Nat.div_lt_iff_lt_mul posj).mpr (by rwa [← pow_succ'])
    have below := ih (b ^ j) (by omega) (y % b ^ j) (Nat.mod_lt y posj)
    have level := ih k ((Nat.lt_pow_self (by omega)).trans_le low) j
      ((Nat.pow_lt_pow_iff_right (by omega)).mp (hj.trans_lt hx))
    rw [rebase_pow] at below
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt level))
    rw [split y j hj', Nat.succ_eq_add_one, pow_succ']
    have := Nat.mul_le_mul_right (c ^ rebase b c j hb) (Nat.succ_le_of_lt (digit.trans_le hc))
    rw [Nat.succ_mul] at this
    omega
  rw [split n k (hn.trans high), split m k high]
  rcases (Nat.div_le_div_right (c := b ^ k) hn.le).lt_or_eq with lt | same
  · have := Nat.mul_le_mul_right (c ^ rebase b c k hb) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    have := rest n
    omega
  · have h1 := Nat.div_add_mod' n (b ^ k)
    have h2 := Nat.div_add_mod' m (b ^ k)
    rw [same] at *
    have := ih (m % b ^ k) ((Nat.mod_lt m pos).trans_le low) (n % b ^ k) (by omega)
    omega

/-! ### How long a sequence lasts -/

/-- The sequence that stands at v in base b does not reach zero before its base is B. -/
inductive Lasts : ℕ → ℕ → ℕ → Prop
  | now {b v B : ℕ} : B ≤ b → Lasts b v B
  | step {b v B : ℕ} (hb : 2 ≤ b) :
      0 < v → Lasts (b + 1) (rebase b (b + 1) v hb - 1) B → Lasts b v B

theorem Lasts.mono {b v B : ℕ} (h : Lasts b v B) :
    ∀ {v' B' : ℕ}, v ≤ v' → B' ≤ B → Lasts b v' B' := by
  induction h with
  | now h => exact fun _ hB => .now (hB.trans h)
  | step hb pos _ ih =>
    exact fun hv hB => .step hb (pos.trans_le hv)
      (ih (Nat.sub_le_sub_right ((rebase_strict hb (Nat.le_add_right _ 1)).monotone hv) 1) hB)

/-- Each step takes away at most one. -/
theorem lasts_add : ∀ v {b : ℕ}, 2 ≤ b → Lasts b v (b + v)
  | 0, _, _ => .now le_rfl
  | v + 1, b, hb => .step hb v.succ_pos <| (lasts_add v (b := b + 1) (by omega)).mono
      (Nat.le_sub_one_of_lt ((rebase_strict hb (Nat.le_add_right _ 1)).le_apply (x := v + 1)))
      (by omega)

/-- While w runs down, the d copies of a power above it only change their base. The property P
holds for the exponent and its base, and it survives the base change. -/
theorem Lasts.above {P : ℕ → ℕ → Prop}
    (hP : ∀ b e (hb : 2 ≤ b), P b e → P (b + 1) (rebase b (b + 1) e hb)) {b w B : ℕ}
    (h : Lasts b w B) : ∀ {d e C : ℕ}, d + 1 < b → w ≤ b ^ e → P b e →
      (∀ b' e', b ≤ b' → B ≤ b' → P b' e' → Lasts b' (d * b' ^ e') C) →
      Lasts b (d * b ^ e + w) C := by
  induction h with
  | now h => exact fun _ _ hp next => (next _ _ le_rfl h hp).mono (Nat.le_add_right _ _) le_rfl
  | @step b w B hb pos _ ih =>
    intro d e C hd hw hp next
    have mono := (rebase_strict hb (Nat.le_add_right _ 1)).monotone hw
    have one := (rebase_strict hb (Nat.le_add_right _ 1)) pos
    simp only [rebase_pow, rebase_zero] at mono one
    have value : rebase b (b + 1) (d * b ^ e + w) hb =
        d * (b + 1) ^ rebase b (b + 1) e hb + rebase b (b + 1) w hb := by
      rcases hw.lt_or_eq with lt | rfl
      · exact rebase_lead hb (by omega) lt
      · have h := rebase_lead (c := b + 1) (r := 0) (k := e) hb hd (Nat.pow_pos (by omega))
        simpa [rebase_zero, rebase_pow, Nat.succ_mul] using h
    refine .step hb (by omega) ?_
    rw [value, Nat.add_sub_assoc (by omega)]
    exact ih (by omega) (by omega) (hP _ _ hb hp) fun b' e' h => next b' e' (by omega)

/-- If one copy of a power applies g to the base, then d copies apply it d times. -/
theorem lasts_copies {P : ℕ → ℕ → Prop}
    (hP : ∀ b e (hb : 2 ≤ b), P b e → P (b + 1) (rebase b (b + 1) e hb)) {g : ℕ → ℕ}
    (hg : Monotone g) (le : ∀ x, x ≤ g x)
    (one : ∀ b e, 2 ≤ b → P b e → Lasts b (b ^ e) (g b)) :
    ∀ d {b e : ℕ}, 2 ≤ b → d < b → P b e → Lasts b (d * b ^ e) (g^[d] b)
  | 0, _, _, _, _, _ => .now le_rfl
  | d + 1, b, e, hb, hd, hp => by
    rw [Nat.succ_mul]
    refine (one b e hb hp).above hP hd le_rfl hp fun b' e' h hB hp' => ?_
    exact (lasts_copies hP hg le one d (by omega) (by omega) hp').mono le_rfl (hg.iterate d hB)

/-! ### The levels -/

/-- The exponent b q + r, whose digits q and r stay the same. -/
def Linear (q r b e : ℕ) : Prop := q < b ∧ r < b ∧ e = q * b ^ 1 + r

theorem Linear.rebase {q r : ℕ} (b e : ℕ) (hb : 2 ≤ b) :
    Linear q r b e → Linear q r (b + 1) (rebase b (b + 1) e hb) := by
  rintro ⟨hq, hr, rfl⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [rebase_lead hb hq (by simpa using hr), rebase_small hb hr, rebase_small hb (by omega)]

/-- An exponent above b q + r leaves b copies with the exponent b q + r, at the next base. -/
theorem lasts_drop {q r : ℕ}
    (level : ∀ b e, 2 ≤ b → Linear q r b e → Lasts b (b ^ e) (Wainer.rise (Wainer.block q) r b))
    {b e : ℕ} (hb : 2 ≤ b) (hq : q < b) (hr : r < b) (he : q * b ^ 1 + r < e) :
    Lasts b (b ^ e) (Wainer.rise (Wainer.block q) (r + 1) b) := by
  have strict := ((inflating_block q).rise r).strict
  have linear : Linear q r b (q * b ^ 1 + r) := ⟨hq, hr, rfl⟩
  have up := rebase_strict hb (Nat.le_add_right _ 1) he
  dsimp only at up
  refine .step hb (Nat.pow_pos (by omega)) ?_
  rw [rebase_pow]
  refine (lasts_copies Linear.rebase strict.monotone (fun _ => strict.le_apply) level b
    (b := b + 1) (by omega) (Nat.lt_succ_self b) (linear.rebase b _ hb)).mono ?_
    (strict.monotone.iterate b (Nat.le_add_right b 1))
  refine Nat.le_sub_one_of_lt (lt_of_lt_of_le ?_
    (Nat.pow_le_pow_right (Nat.succ_pos b) (Nat.succ_le_of_lt up)))
  rw [Nat.succ_eq_add_one, pow_succ' (b + 1)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) (Nat.pow_pos (Nat.succ_pos b))

theorem lasts_level : ∀ q r b e, 2 ≤ b → Linear q r b e →
    Lasts b (b ^ e) (Wainer.rise (Wainer.block q) r b)
  | 0, 0, b, _, hb, ⟨_, _, he⟩ => .step hb (Nat.pow_pos (by omega)) (.now le_rfl)
  | q, r + 1, b, e, hb, ⟨hq, hr, he⟩ =>
    lasts_drop (lasts_level q r) hb hq (by omega) (by omega)
  | q + 1, 0, b, e, hb, ⟨hq, _, he⟩ => by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b)
    exact lasts_drop (lasts_level q a) hb (by omega) (by omega)
      (by rw [he, Nat.succ_mul, pow_one]; omega)

/-- The exponent b² gives level ω². -/
theorem lasts_square {b e : ℕ} (hb : 2 ≤ b) (he : b ^ 2 ≤ e) :
    Lasts b (b ^ e) (Wainer.block b b) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b)
  exact lasts_drop (lasts_level a a) hb (by omega) (by omega)
    (lt_of_lt_of_le (by ring_nf; omega) he)

/-! ### The sequences from the start -/

theorem term_mono {n m : ℕ} (h : n ≤ m) : ∀ t, term n t ≤ term m t
  | 0 => h
  | t + 1 => Nat.sub_le_sub_right
      ((rebase_strict (by omega) (Nat.le_add_right _ 1)).monotone (term_mono h t)) 1

theorem Lasts.le_zero {n : ℕ} {b v B : ℕ} (h : Lasts b v B) :
    ∀ {t s : ℕ}, b = t + 2 → v = term n t → t ≤ s → term n s = 0 → B ≤ s + 2 := by
  induction h with
  | now h => intro t s hb _ hs _; omega
  | step hb pos _ ih =>
    rintro t s rfl rfl hs zero
    have : t ≠ s := by rintro rfl; omega
    exact ih (t := t + 1) rfl rfl (by omega) zero

/-- From 16 on, the sequence of n lasts for f_{ω²}(n) steps. -/
theorem block_le_of_term_eq_zero {n s : ℕ} (hn : 16 ≤ n) (zero : term n s = 0) :
    Wainer.block n n ≤ s := by
  obtain ⟨k, low, high⟩ : ∃ k, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) :=
    ⟨Nat.log 2 n, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) n⟩
  have hk : 4 ≤ k := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ 4)
    omega
  have strict := rebase_strict (b := 2) (c := 2 + 1) le_rfl (by decide)
  have exponent : k + 22 + 1 ≤ rebase 2 (2 + 1) k le_rfl := by
    have four : rebase 2 (2 + 1) 4 le_rfl = 27 := by decide +kernel
    have := strict.add_le_nat (k - 4) 4
    simp only [Nat.sub_add_cancel hk, four] at this
    omega
  have start : 3 ^ (k + 22 + 1) ≤ rebase 2 (2 + 1) n le_rfl :=
    ((Nat.pow_le_pow_right (by decide) exponent).trans_eq (rebase_pow le_rfl k).symm).trans
      (strict.monotone low)
  rw [pow_succ 3 (k + 22)] at start
  have room : n < 3 ^ (k + 22) :=
    high.trans_le ((Nat.pow_le_pow_left (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have square (b e : ℕ) (hb : 2 ≤ b) : (3 ≤ b ∧ b ^ 2 ≤ e) →
      3 ≤ b + 1 ∧ (b + 1) ^ 2 ≤ rebase b (b + 1) e hb := by
    rintro ⟨h3, he⟩
    refine ⟨by omega, ?_⟩
    have := (rebase_strict hb (Nat.le_add_right _ 1)).monotone he
    rwa [rebase_pow, rebase_small hb (by omega)] at this
  -- The value n below the leading power raises the base to n + 3.
  have long : Lasts 3 (1 * 3 ^ (k + 22) + n) (Wainer.block (3 + n) (3 + n)) :=
    (lasts_add n (b := 3) (by decide)).above square (by decide) room.le ⟨le_rfl, by omega⟩
      fun b e _ hB h => by
        rw [Nat.one_mul]
        exact (lasts_square (by omega) h.2).mono le_rfl (block_diagonal_strict.monotone hB)
  have all : Lasts 2 n (Wainer.block (3 + n) (3 + n)) :=
    .step le_rfl (by omega) (long.mono (by omega) le_rfl)
  have := all.le_zero (t := 0) rfl rfl (Nat.zero_le s) zero
  have : 3 + Wainer.block n n ≤ Wainer.block (3 + n) (3 + n) :=
    block_diagonal_strict.add_le_nat 3 n
  omega

/-! ### From steps to values -/

theorem le_firstWitness {P : ℕ → Prop} {x : Num} (h : ∀ s, P s → x ≤ (s : ℕ)) :
    x ≤ firstWitness P := by
  classical
  unfold firstWitness
  split
  · next hex => exact h _ (Nat.find_spec hex)
  · exact le_top

end Googology.GoodsteinLevels
