import Googology.Graph.Attr
import Googology.Catalog.Bowers
import Googology.Notation.BusyBeaver
import Googology.Notation.KropitzMachine
import Googology.Notation.MarxenBuntrock

/-!
# Radó's busy beaver

A contestant is a binary Turing machine started on an all-zero tape. Radó scores it by how
many ones remain when it halts. His other function S(n) measures elapsed steps.
-/

namespace Googology

/-- Σ(n) is the largest number of ones left on an initially blank, two-way infinite tape by a
halting n-state, two-symbol Turing machine. The halt state is separate from the n active states.
Each transition writes, moves one square, and selects a state or halts. Every input has a finite
maximum, though no algorithm computes all of them. We set Σ(0) = 0 for the empty competition.
Tibor Radó, *On Non-Computable Functions* (1962), §III. -/
@[googol_node "Busy beaver Σ({})"]
noncomputable def busyBeaver : Fn
  | 0 => 0
  | n + 1 => ((Finset.univ.sup (fun M : Beaver.Machine (n + 1) => Beaver.score M 0) : ℕ) : ℕ∞)

/-- A fixed number of states admits only finitely many transition tables. Each contributes one
natural-number score, so their maximum is a natural number. -/
@[googol_edge]
theorem busyBeaver_allFinite : Fn.AllFinite busyBeaver := by
  intro n
  cases n with
  | zero => exact ENat.natCast_ne_top 0
  | succ n => exact ENat.natCast_ne_top _

private theorem max_eq_one {α : Type*} [Fintype α] (f : α → ℕ) (winner : α)
    (upper : ∀ x, f x ≤ 1) (wins : f winner = 1) : Finset.univ.sup f = 1 :=
  le_antisymm (Finset.sup_le fun x _ => upper x)
    (wins.ge.trans (Finset.le_sup (f := f) (Finset.mem_univ winner)))

/-- A one-state machine can print one and halt. Continuing on a blank would run forever. -/
@[googol_edge]
theorem busyBeaver_one : busyBeaver 1 = 1 := by
  change ((Finset.univ.sup (fun M : Beaver.Machine 1 => Beaver.score M 0) : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞)
  apply Nat.cast_inj.mpr
  let printAndHalt : Beaver.Machine 1 := fun _ _ => (true, true, none)
  exact max_eq_one (fun M : Beaver.Machine 1 => Beaver.score M 0) printAndHalt Beaver.score_one_le
    (Beaver.score_immediate (mark := true) (dir := true) rfl)

/-- The five-state machine of Marxen and Buntrock halts with 4098 ones. Fourteen rounds of a
map like Collatz's turn the blank tape into a block of 12,284 ones, from which the machine halts. -/
@[googol_edge]
theorem le_busyBeaver_five : 4098 ≤ busyBeaver 5 := by
  have score : Beaver.score Beaver.Marxen.machine 0 ≤ _ :=
    Finset.le_sup (f := fun M : Beaver.Machine 5 => Beaver.score M 0) (Finset.mem_univ _)
  rw [Beaver.Marxen.score_eq] at score
  rw [← Nat.cast_ofNat]
  exact Nat.cast_le.mpr score

/-- Kropitz's six-state machine of May 2022 halts with at least `12 * 10↑↑15` ones, more than the
decker, 10↑↑10. Fifteen rounds each replace the length `n` of a counter by about `3 ^ (n / 4 + 3) / 2`,
and the sixteenth meets a multiple of four and halts. -/
@[googol_edge]
theorem decker_lt_busyBeaver_six : decker < busyBeaver 6 := by
  apply Nat.cast_lt.mpr
  have tower : StrictMono (arrow 10 2) := strictMono_nat_of_lt_succ fun w => by
    rw [arrow_ten_two_succ]
    exact Nat.lt_pow_self (by decide)
  have small : arrow 10 2 10 < arrow 10 2 15 := tower (by decide)
  have large := Beaver.Kropitz.score_large
  have score : Beaver.score Beaver.Kropitz.machine 0 ≤ _ :=
    Finset.le_sup (f := fun M : Beaver.Machine 6 => Beaver.score M 0) (Finset.mem_univ _)
  exact lt_of_lt_of_le (by omega) (large.trans score)

end Googology
