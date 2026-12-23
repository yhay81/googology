import Googology.Notation.DigitCode
import Googology.Notation.Goodstein

/-!
# Goodstein sequences are primitive recursive

The hereditary base change of n uses only its values at the logarithm and at the remainder of n,
which are both smaller than n. So it is a recursion on the list of all earlier values, and a
Goodstein sequence iterates it.
-/

namespace Googology.GoodsteinPrimrec

open Primrec Goodstein DigitCode

/-- The logarithm is the largest exponent whose power still fits. -/
theorem primrec_log : Primrec₂ fun b n => Nat.log (b + 2) n := by
  have rel : PrimrecRel fun (x : ℕ × ℕ) k => (x.1 + 2) ^ k ≤ x.2 :=
    nat_le.comp (primrec_pow.comp (nat_add.comp (fst.comp fst) (const 2)) snd) (snd.comp fst)
  refine (nat_findGreatest snd rel).of_eq (g := fun x => Nat.log (x.1 + 2) x.2) fun ⟨b, n⟩ => ?_
  change Nat.findGreatest (fun k => (b + 2) ^ k ≤ n) n = Nat.log (b + 2) n
  by_cases hn : n = 0
  · simp [hn]
  refine Nat.findGreatest_eq_iff.mpr ⟨(Nat.log_lt_self _ hn).le,
    fun _ => Nat.pow_log_le_self _ hn, fun k hk _ => ?_⟩
  exact not_le.mpr (Nat.lt_pow_of_log_lt (by omega) hk)

/-- Base change by one, as a function of the smaller base minus two. -/
theorem primrec_rebase :
    Primrec₂ fun b n => rebase (b + 2) (b + 3) n (by omega) := by
  let g (b : ℕ) (l : List ℕ) : ℕ :=
    if l.length = 0 then 0 else
      l.length / (b + 2) ^ Nat.log (b + 2) l.length *
          (b + 3) ^ l.getD (Nat.log (b + 2) l.length) 0 +
        l.getD (l.length % (b + 2) ^ Nat.log (b + 2) l.length) 0
  refine nat_strong_rec _ (g := fun b l => some (g b l)) ?_ fun b n => ?_
  · have length : Primrec fun x : ℕ × List ℕ => x.2.length := list_length.comp snd
    have log : Primrec fun x : ℕ × List ℕ => Nat.log (x.1 + 2) x.2.length :=
      primrec_log.comp fst length
    have power := primrec_pow.comp (nat_add.comp fst (const 2)) log
    have entry {i : ℕ × List ℕ → ℕ} (hi : Primrec i) := (list_getD 0).comp snd hi
    exact option_some.comp <| ite (Primrec.eq.comp length (const 0)) (const 0) <|
      nat_add.comp (nat_mul.comp (nat_div.comp length power)
        (primrec_pow.comp (nat_add.comp fst (const 3)) (entry log)))
        (entry (nat_mod.comp length power))
  · rw [rebase]
    by_cases hn : n = 0
    · simp [g, hn]
    have hk : Nat.log (b + 2) n < n := Nat.log_lt_self _ hn
    have hr : n % (b + 2) ^ Nat.log (b + 2) n < n :=
      (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ hn)
    simp only [g, List.length_map, List.length_range, hn, ite_false, dite_false]
    generalize Nat.log (b + 2) n = k at *
    simp [hk, hr, List.getD_eq_getElem?_getD]

theorem primrec_term : Primrec₂ term := by
  refine (nat_rec (f := fun n : ℕ => n) (g := fun _ (x : ℕ × ℕ) =>
    rebase (x.1 + 2) (x.1 + 3) x.2 (by omega) - 1) Primrec.id ?_).of_eq fun n t => ?_
  · exact (pred.comp (primrec_rebase.comp (fst.comp snd) (snd.comp snd))).to₂
  · induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun x => rebase (t + 2) (t + 3) x (by omega) - 1) ih

end Googology.GoodsteinPrimrec
