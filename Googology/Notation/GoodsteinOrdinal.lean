import Googology.Notation.Goodstein
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Ordinal descent for Goodstein sequences

The same comparison of leading exponents, digits and remainders works both
for changing to a larger natural base and for reading the base as ω. The place
bounds ensure that re-expanding a rebased number recovers the same digits.
Thus the ordinal is unchanged by base change and decreases upon subtraction.
-/

namespace Googology.Goodstein

private theorem digit_lt {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    n / b ^ Nat.log b n < b := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < b)), ← Nat.pow_succ']
  exact Nat.lt_pow_succ_log_self hb n

/-- Evaluate hereditary base-b expressions in an ordered type. The leading
place has weight w x, with x the evaluated exponent. Prove simultaneously
that evaluation is strictly increasing and that lower places stay below
the next weight. The latter ensures there is no carry from the remainder. -/
private theorem eval_order {α : Type*} [LinearOrder α] {b : ℕ} (hb : 2 ≤ b)
    (E : ℕ → α) (w : α → α) (join : α → ℕ → α → α)
    (expand : ∀ n, n ≠ 0 → E n = join (E (Nat.log b n)) (n / b ^ Nat.log b n)
      (E (n % b ^ Nat.log b n)))
    (pos : ∀ x, E 0 < w x)
    (lead : ∀ x d r, 0 < d → w x ≤ join x d r)
    (small : ∀ x y d r, x < y → d < b → r < w x → join x d r < w y)
    (sep : ∀ x d e r s, d < e → r < w x → join x d r < join x e s)
    (mono : ∀ x d r s, r < s → join x d r < join x d s) :
    StrictMono E ∧ ∀ k m, m < b ^ k → E m < w (E k) := by
  have h (n : ℕ) : (∀ m < n, E m < E n) ∧ ∀ m < b ^ n, E m < w (E n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have inc (m : ℕ) (hm : m < n) : E m < E n := by
        have hn : n ≠ 0 := by omega
        let k := Nat.log b n
        have hk : k < n := Nat.log_lt_self b hn
        have hp : 0 < b ^ k := Nat.pow_pos (by omega)
        have tail := (ih k hk).2
        rw [expand n hn]
        by_cases lower : m < b ^ k
        · exact (tail m lower).trans_le
            (lead _ _ _ (Nat.div_pos (Nat.pow_log_le_self b hn) hp))
        have eq : Nat.log b m = k := Nat.log_eq_of_pow_le_of_lt_pow (le_of_not_gt lower)
          (hm.trans (Nat.lt_pow_succ_log_self hb n))
        rw [expand m (by omega), eq]
        rcases (Nat.div_le_div_right hm.le : m / b ^ k ≤ n / b ^ k).lt_or_eq with hd | hd
        · exact sep _ _ _ _ _ hd (tail _ (Nat.mod_lt m hp))
        rw [hd]
        apply mono
        apply (ih (n % b ^ k) ((Nat.mod_lt n hp).trans_le (Nat.pow_log_le_self b hn))).1
        have hm' := Nat.mod_add_div m (b ^ k)
        rw [hd] at hm'
        have hn' := Nat.mod_add_div n (b ^ k)
        omega
      refine ⟨inc, ?_⟩
      intro m hm
      by_cases h0 : m = 0
      · subst m
        exact pos _
      have hj := Nat.log_lt_of_lt_pow h0 hm
      rw [expand m h0]
      exact small _ _ _ _ (inc _ hj) (digit_lt hb m)
        ((ih _ hj).2 _ (Nat.mod_lt m (Nat.pow_pos (by omega))))
  exact ⟨fun _ _ hmn => (h _).1 _ hmn, fun k => (h k).2⟩

variable {b c : ℕ}

private theorem rebase_zero (c : ℕ) (hb : 2 ≤ b) : rebase b c 0 hb = 0 := by
  rw [rebase, dite_eq_left rfl]

private theorem rebase_expand (c : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    rebase b c n hb = n / b ^ Nat.log b n * c ^ rebase b c (Nat.log b n) hb +
      rebase b c (n % b ^ Nat.log b n) hb := by
  rw [rebase, dite_eq_right hn]

private theorem nat_block_lt {p r d e : ℕ} (h : d < e) (hr : r < p) :
    d * p + r < e * p := by
  calc
    _ < d * p + p := Nat.add_lt_add_left hr _
    _ = (d + 1) * p := (Nat.succ_mul d p).symm
    _ ≤ e * p := Nat.mul_le_mul_right p h

/-- The hereditary change to any larger base preserves order and place bounds. -/
private theorem rebase_order (hb : 2 ≤ b) (hc : b ≤ c) :
    StrictMono (fun n => rebase b c n hb) ∧
      ∀ k m, m < b ^ k → rebase b c m hb < c ^ rebase b c k hb := by
  refine eval_order hb (fun n => rebase b c n hb) (fun x => c ^ x)
    (fun x d r => d * c ^ x + r) (fun _ => rebase_expand c hb) ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [rebase_zero]
    exact Nat.pow_pos (by omega)
  · exact fun _ _ _ hd => (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)
  · intro x y d r h hd hr
    apply (nat_block_lt (hd.trans_le hc) hr).trans_le
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by omega) h
  · exact fun _ _ _ _ _ hd hr => (nat_block_lt hd hr).trans_le (Nat.le_add_right _ _)
  · exact fun _ _ _ _ h => Nat.add_lt_add_left h _

/-- The leading exponent, digit and remainder after hereditary base change. -/
private theorem rebase_parts (hb : 2 ≤ b) (hc : b ≤ c) {n : ℕ} (hn : n ≠ 0) :
    let k := Nat.log b n
    let K := rebase b c k hb
    let N := rebase b c n hb
    Nat.log c N = K ∧ N / c ^ K = n / b ^ k ∧
      N % c ^ K = rebase b c (n % b ^ k) hb := by
  intro k K N
  have pos : 0 < c ^ K := Nat.pow_pos (by omega)
  have digit : 0 < n / b ^ k := Nat.div_pos (Nat.pow_log_le_self b hn) (Nat.pow_pos (by omega))
  have rem : rebase b c (n % b ^ k) hb < c ^ K :=
    (rebase_order hb hc).2 _ _ (Nat.mod_lt _ (Nat.pow_pos (by omega)))
  have eq : N = n / b ^ k * c ^ K + rebase b c (n % b ^ k) hb := rebase_expand c hb hn
  constructor
  · apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [eq]
      exact (Nat.le_mul_of_pos_left _ digit).trans (Nat.le_add_right _ _)
    · rw [eq, Nat.pow_succ']
      exact nat_block_lt ((digit_lt hb n).trans_le hc) rem
  · apply (Nat.div_mod_unique pos).mpr
    exact ⟨by rw [eq, Nat.add_comm, Nat.mul_comm], rem⟩

open Ordinal

/-- Read the hereditary digits as an ordinal. In each term the finite coefficient
is on the right of the power of ω. -/
noncomputable def ordinalValue (b n : ℕ) (hb : 2 ≤ b) : Ordinal.{0} :=
  if _hn : n = 0 then 0 else
    let k := Nat.log b n
    ω ^ ordinalValue b k hb * (↑(n / b ^ k) : Ordinal) + ordinalValue b (n % b ^ k) hb
termination_by n
decreasing_by
  · exact Nat.log_lt_self _ _hn
  · exact (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ _hn)

private theorem value_zero (hb : 2 ≤ b) : ordinalValue b 0 hb = 0 := by
  rw [ordinalValue, dite_eq_left rfl]

private theorem value_expand (hb : 2 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ordinalValue b n hb = ω ^ ordinalValue b (Nat.log b n) hb *
      (↑(n / b ^ Nat.log b n) : Ordinal) + ordinalValue b (n % b ^ Nat.log b n) hb := by
  rw [ordinalValue, dite_eq_right hn]

/-- Every finite hereditary expression denotes an ordinal below ε₀. -/
theorem ordinalValue_lt_epsilon (hb : 2 ≤ b) (n : ℕ) : ordinalValue b n hb < ε₀ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [value_zero]
      exact omega0_pos.trans (omega0_lt_epsilon 0)
    rw [value_expand hb hn]
    have hk := ih _ (Nat.log_lt_self b hn)
    have hr := ih _ ((Nat.mod_lt n (Nat.pow_pos (by omega : 0 < b))).trans_le
      (Nat.pow_log_le_self b hn))
    have h : IsPrincipal (· + ·) ε₀ := by
      simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow ε₀
    exact h (h.mul_natCast_lt (isPrincipal_opow_epsilon 0 (omega0_lt_epsilon 0) hk) _) hr

/-- At a fixed base the ordinal reading preserves strict order. -/
theorem ordinalValue_strictMono (hb : 2 ≤ b) :
    StrictMono (fun n => ordinalValue b n hb) := by
  refine (eval_order hb (fun n => ordinalValue b n hb) (fun x => ω ^ x)
    (fun x d r => ω ^ x * (d : Ordinal) + r) (fun _ => value_expand hb) ?_ ?_ ?_ ?_ ?_).1
  · intro x
    rw [value_zero]
    exact opow_pos x omega0_pos
  · intro x d r hd
    exact (Ordinal.le_mul_left _ (show 0 < (d : Ordinal) by exact_mod_cast hd)).trans le_self_add
  · exact fun _ _ d _ h _ hr => opow_mul_add_lt_opow (natCast_lt_omega0 d) hr h
  · exact fun _ _ _ _ _ hd hr =>
      (opow_mul_add_lt_opow_mul hr (Nat.cast_lt.mpr hd)).trans_le le_self_add
  · exact fun _ _ _ _ h => (add_lt_add_iff_left _).mpr h

private theorem rebase_pos (hb : 2 ≤ b) (hc : b ≤ c) {n : ℕ} (hn : n ≠ 0) :
    0 < rebase b c n hb := by
  have ht := (rebase_order hb hc).1 (Nat.pos_of_ne_zero hn)
  simpa only [rebase_zero] using ht

/-- Hereditary base change from b to c ≥ b preserves the ordinal. -/
theorem ordinalValue_rebase (hb : 2 ≤ b) (hc : b ≤ c) (n : ℕ) :
    ordinalValue c (rebase b c n hb) (hb.trans hc) = ordinalValue b n hb := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [rebase_zero, value_zero, value_zero]
    obtain ⟨hlog, hd, hr⟩ := rebase_parts hb hc hn
    rw [value_expand _ (rebase_pos hb hc hn).ne', hlog, hd, hr, ih _ (Nat.log_lt_self b hn),
      ih _ ((Nat.mod_lt n (Nat.pow_pos (by omega : 0 < b))).trans_le (Nat.pow_log_le_self b hn)),
      value_expand hb hn]

/-- The subtraction after base change strictly decreases the ordinal at each nonzero term. -/
theorem term_decreases (start t : ℕ) (h : term start t ≠ 0) :
    ordinalValue (t + 3) (term start (t + 1)) (by omega) <
      ordinalValue (t + 2) (term start t) (by omega) := by
  have hb : 2 ≤ t + 2 := by omega
  have hc : t + 2 ≤ t + 3 := by omega
  rw [term, ← ordinalValue_rebase hb hc]
  exact ordinalValue_strictMono (hb.trans hc) (Nat.sub_lt (rebase_pos hb hc h) Nat.zero_lt_one)

/-- A term whose ordinal is least among the terms must be zero. -/
theorem reaches_zero (start : ℕ) : ∃ t, term start t = 0 := by
  let f (t : ℕ) := ordinalValue (t + 2) (term start t) (by omega)
  obtain ⟨_, ⟨t, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range f) ⟨_, 0, rfl⟩
  refine ⟨t, ?_⟩
  by_contra h
  exact hmin _ ⟨t + 1, rfl⟩ (term_decreases start t h)

end Googology.Goodstein
