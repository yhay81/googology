import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive searches through finite functions

A function from the numbers below N to the numbers below b is a number below b^N, written in base
b. So a search through all such functions is a bounded search through numbers, and bounded searches
are primitive recursive.
-/

namespace Googology.DigitCode

open Primrec

variable {α : Type*} [Primcodable α]

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- A search below a primitive recursive bound. -/
theorem primrecPred_exists_lt {b : α → ℕ} (hb : Primrec b) {p : α → ℕ → Prop}
    (hp : PrimrecRel p) : PrimrecPred fun a => ∃ x < b a, p a x :=
  (hp.swap.exists_mem_list.comp (list_range.comp hb) Primrec.id).of_eq (by simp)

/-- A test of all numbers below a primitive recursive bound. -/
theorem primrecPred_forall_lt {b : α → ℕ} (hb : Primrec b) {p : α → ℕ → Prop}
    (hp : PrimrecRel p) : PrimrecPred fun a => ∀ x < b a, p a x :=
  (hp.swap.forall_mem_list.comp (list_range.comp hb) Primrec.id).of_eq (by simp)

/-- The digit of a at place i in base b. -/
def digit (b a i : ℕ) : ℕ := a / b ^ i % b

theorem primrec_digit {b a i : α → ℕ} (hb : Primrec b) (ha : Primrec a) (hi : Primrec i) :
    Primrec fun x => digit (b x) (a x) (i x) :=
  nat_mod.comp (nat_div.comp ha (primrec_pow.comp hb hi)) hb

/-- Every function into the digits is written by some number of the right length. -/
theorem exists_digit_eq {b N : ℕ} (g : ℕ → ℕ) (hg : ∀ i < N, g i < b) :
    ∃ a < b ^ N, ∀ i < N, digit b a i = g i := by
  let d : Fin N → Fin b := fun i => ⟨g i, hg i i.isLt⟩
  refine ⟨finFunctionFinEquiv d, Fin.isLt _, fun i hi => ?_⟩
  have := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply d) ⟨i, hi⟩)
  simpa [digit, finFunctionFinEquiv, d] using this

end Googology.DigitCode
