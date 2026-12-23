import Googology.Notation.Goodstein
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic.Linarith

/-!
# Goodstein sequences reach zero

Write a number in hereditary base b and read every b as an ordinal β ≥ b. With β = ω this gives
Goodstein's ordinal. With β = c it is the hereditary base change from b to c. So one induction
shows that both are strictly increasing in the number.

Changing the base therefore preserves the normal form, and with it the ordinal for β = ω. The
subtraction that follows makes this ordinal smaller. Ordinals cannot decrease forever, so the
sequence reaches zero.
-/

namespace Googology.GoodsteinOrdinalValue

open Goodstein Ordinal

/-- The hereditary base b form of n, with β in place of b. -/
noncomputable def value (b : ℕ) (β : Ordinal.{0}) (hb : 2 ≤ b) (n : ℕ) : Ordinal.{0} :=
  if _hn : n = 0 then 0 else
    β ^ value b β hb (Nat.log b n) * (n / b ^ Nat.log b n : ℕ) + value b β hb (n % b ^ Nat.log b n)
termination_by n
decreasing_by
  · exact Nat.log_lt_self _ _hn
  · exact (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ _hn)

variable {b c : ℕ} {β : Ordinal.{0}} (hb : 2 ≤ b)

theorem value_zero : value b β hb 0 = 0 := by rw [value]; simp

theorem value_of_ne_zero {n : ℕ} (hn : n ≠ 0) : value b β hb n =
    β ^ value b β hb (Nat.log b n) * (n / b ^ Nat.log b n : ℕ) +
      value b β hb (n % b ^ Nat.log b n) := by
  rw [value, dite_eq_right hn]

include hb in
theorem leading_digit_pos {n : ℕ} (hn : n ≠ 0) : 0 < n / b ^ Nat.log b n :=
  Nat.div_pos (Nat.pow_log_le_self _ hn) (Nat.pow_pos (by omega))

include hb in
theorem leading_digit_lt (n : ℕ) : n / b ^ Nat.log b n < b := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_succ']
  exact Nat.lt_pow_succ_log_self (by omega) n

/-- If the values up to k are strictly increasing, a number below b^k has a value below the value
of b^k. -/
theorem value_lt_opow (hβ : b ≤ β) {k : ℕ}
    (mono : ∀ j ≤ k, ∀ i < j, value b β hb i < value b β hb j) {r : ℕ} (hr : r < b ^ k) :
    value b β hb r < β ^ value b β hb k := by
  have hβ₀ : 0 < β := lt_of_lt_of_le (by exact_mod_cast (show 0 < b by omega)) hβ
  induction r using Nat.strong_induction_on generalizing k with
  | _ r ih =>
    by_cases h₀ : r = 0
    · rw [h₀, value_zero]
      exact opow_pos _ hβ₀
    have hlog : Nat.log b r < k := Nat.log_lt_of_lt_pow h₀ hr
    have hmod : r % b ^ Nat.log b r < b ^ Nat.log b r := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have rest := ih _ (hmod.trans_le (Nat.pow_log_le_self _ h₀))
      (fun j hj => mono j (hj.trans hlog.le)) hmod
    rw [value_of_ne_zero hb h₀]
    calc _ < β ^ value b β hb (Nat.log b r) * (r / b ^ Nat.log b r : ℕ) +
          β ^ value b β hb (Nat.log b r) := by gcongr
      _ = β ^ value b β hb (Nat.log b r) * (r / b ^ Nat.log b r + 1 : ℕ) := by
        rw [Nat.cast_succ, mul_add_one]
      _ ≤ β ^ value b β hb (Nat.log b r) * β := by
        gcongr
        exact (Nat.cast_le.mpr (leading_digit_lt hb r)).trans hβ
      _ = β ^ (value b β hb (Nat.log b r) + 1) := (opow_add_one _ _).symm
      _ ≤ _ := opow_le_opow_right hβ₀ (Order.add_one_le_of_lt (mono k le_rfl _ hlog))

theorem value_strictMono (hβ : b ≤ β) : StrictMono (value b β hb) := by
  have hβ₀ : 0 < β := lt_of_lt_of_le (by exact_mod_cast (show 0 < b by omega)) hβ
  intro m n
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    intro hmn
    have hn : n ≠ 0 := by omega
    have hk : Nat.log b n < n := Nat.log_lt_self _ hn
    have bound {r} (hr : r < b ^ Nat.log b n) :=
      value_lt_opow hb hβ (fun j hj i hij => ih j (hj.trans_lt hk) hij) hr
    have hmod (x : ℕ) : x % b ^ Nat.log b n < b ^ Nat.log b n := Nat.mod_lt _ (Nat.pow_pos (by omega))
    rw [value_of_ne_zero hb hn]
    rcases lt_or_ge m (b ^ Nat.log b n) with small | large
    · calc _ < β ^ value b β hb (Nat.log b n) * 1 := by rw [mul_one]; exact bound small
        _ ≤ β ^ value b β hb (Nat.log b n) * (n / b ^ Nat.log b n : ℕ) := by
          gcongr
          exact_mod_cast leading_digit_pos hb hn
        _ ≤ _ := le_self_add
    have hm : m ≠ 0 := by have := Nat.pow_pos (n := Nat.log b n) (show 0 < b by omega); omega
    have hlog : Nat.log b m = Nat.log b n :=
      le_antisymm (Nat.log_mono_right hmn.le) (Nat.le_log_of_pow_le (by omega) large)
    rw [value_of_ne_zero hb hm, hlog]
    rcases (Nat.div_le_div_right (c := b ^ Nat.log b n) hmn.le).lt_or_eq with digit | digit
    · calc _ < β ^ value b β hb (Nat.log b n) * (m / b ^ Nat.log b n : ℕ) +
            β ^ value b β hb (Nat.log b n) := by gcongr; exact bound (hmod m)
        _ = β ^ value b β hb (Nat.log b n) * (m / b ^ Nat.log b n + 1 : ℕ) := by
          rw [Nat.cast_succ, mul_add_one]
        _ ≤ β ^ value b β hb (Nat.log b n) * (n / b ^ Nat.log b n : ℕ) := by
          gcongr
          exact digit
        _ ≤ _ := le_self_add
    · rw [digit]
      gcongr
      refine ih _ ((hmod n).trans_le (Nat.pow_log_le_self _ hn)) ?_
      have := Nat.div_add_mod m (b ^ Nat.log b n)
      have := Nat.div_add_mod n (b ^ Nat.log b n)
      rw [digit] at *
      omega

/-- Reading the base as a natural number c is the hereditary base change from b to c. -/
theorem value_natCast (c n : ℕ) : value b c hb n = rebase b c n hb := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · rw [hn, value_zero, rebase]
      simp
    · rw [value_of_ne_zero hb hn, rebase, dite_eq_right hn, ih _ (Nat.log_lt_self _ hn),
        ih _ ((Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ hn)),
        opow_natCast, ← natCast_pow, ← natCast_mul, ← Nat.cast_add, mul_comm]

/-- Base change does not affect the ordinal of a number. -/
theorem value_rebase (hbc : b ≤ c) (n : ℕ) :
    value c ω (hb.trans hbc) (rebase b c n hb) = value b ω hb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · rw [hn, value_zero, rebase]
      simp [value_zero]
    have hmod : n % b ^ Nat.log b n < b ^ Nat.log b n := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have ihk := ih _ (Nat.log_lt_self b hn)
    have ihr := ih _ (hmod.trans_le (Nat.pow_log_le_self _ hn))
    have hr : rebase b c (n % b ^ Nat.log b n) hb < c ^ rebase b c (Nat.log b n) hb := by
      have hc : (b : Ordinal) ≤ c := Nat.cast_le.mpr hbc
      have := value_lt_opow hb hc (fun j _ i hij => value_strictMono hb hc hij) hmod
      rw [value_natCast, value_natCast, opow_natCast, ← natCast_pow] at this
      exact_mod_cast this
    have hd := leading_digit_pos hb hn
    have hd' := leading_digit_lt hb n
    rw [value_of_ne_zero hb hn, ← ihk, ← ihr]
    have hN : rebase b c n hb = n / b ^ Nat.log b n * c ^ rebase b c (Nat.log b n) hb +
        rebase b c (n % b ^ Nat.log b n) hb := by rw [rebase, dite_eq_right hn]
    rw [hN]
    generalize rebase b c (n % b ^ Nat.log b n) hb = r at hr
    generalize rebase b c (Nat.log b n) hb = k at hr
    generalize n / b ^ Nat.log b n = d at hd hd'
    have hc : 0 < c ^ k := by omega
    have hlog : Nat.log c (d * c ^ k + r) = k := by
      refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
      · nlinarith
      · rw [pow_succ']
        nlinarith
    rw [value_of_ne_zero _ (by positivity), hlog, mul_comm d, Nat.mul_add_div hc,
      Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Every Goodstein sequence reaches zero. -/
theorem exists_term_eq_zero (n : ℕ) : ∃ t, term n t = 0 := by
  by_contra! h
  refine not_strictAnti_of_wellFoundedLT (fun t => value (t + 2) ω (by omega) (term n t))
    (strictAnti_nat_of_succ_lt fun t => ?_)
  rw [← value_rebase (c := t + 3) (by omega) (by omega) (term n t)]
  apply value_strictMono _ (natCast_lt_omega0 _).le
  have := h (t + 1)
  rw [term] at this ⊢
  omega

end Googology.GoodsteinOrdinalValue
