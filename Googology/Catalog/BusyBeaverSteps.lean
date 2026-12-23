import Googology.Catalog.BusyBeaver
import Googology.Notation.BeaverThree

/-!
# Busy beaver running times

The same halting machines compete on elapsed steps and on the number of ones they leave on the tape.
-/

namespace Googology.Beaver

/-- Count the transitions through and including the first one that enters halt. -/
noncomputable def steps (M : Machine n) (start : Fin n) : ℕ := by
  classical exact if h : ∃ t, (run M start t).state = none then Nat.find h else 0

private theorem ones_step_le (M : Machine n) (c : Config n) : ones (step M c) ≤ ones c + 1 := by
  rcases c with ⟨state, l, scan, r⟩
  cases state with
  | none => simp [step]
  | some q =>
    obtain ⟨mark, dir, next, h⟩ : ∃ m d s, M q scan = (m,d,s) := ⟨_, _, _, rfl⟩
    cases dir
    · cases l with
      | nil =>
        cases scan <;> cases mark <;> simp [step, ones, h]
        omega
      | cons a l => cases a <;> cases scan <;> cases mark <;> simp [step, ones, h] <;> omega
    · cases r with
      | nil =>
        cases scan <;> cases mark <;> simp [step, ones, h]
        omega
      | cons a r => cases a <;> cases scan <;> cases mark <;> simp [step, ones, h] <;> omega

theorem score_le_steps (M : Machine n) (start : Fin n) : score M start ≤ steps M start := by
  classical
  have bound (t : ℕ) : ones (run M start t) ≤ t := by
    induction t with
    | zero => simp [ones, run]
    | succ t ih => exact (ones_step_le _ _).trans (Nat.succ_le_succ ih)
  by_cases h : ∃ t, (run M start t).state = none
  · simp [score, steps, h, bound]
  · simp [score, steps, h]

private theorem steps_le {M : Machine n} {start : Fin n}
    (h : Search.Bounded M t S (Search.blank start)) : steps M start ≤ t := by
  classical
  unfold steps
  split
  · next halt =>
    rcases h with h | ⟨u, hu, halted, -⟩
    · exact absurd (Search.run_eq_after M start _ ▸ Nat.find_spec halt) (h _)
    · exact (Nat.find_min' halt (Search.run_eq_after M start u ▸ halted)).trans hu
  · exact Nat.zero_le _

private theorem steps_eq {M : Machine n} {start : Fin n} (halted : (run M start t).state = none)
    (active : ∀ u < t, (run M start u).state ≠ none) : steps M start = t := by
  classical
  rw [steps, dite_eq_left ⟨t, halted⟩]
  exact (Nat.find_eq_iff _).2 ⟨halted, active⟩

/-- A three-state machine that halts at its 21st move. -/
private def longRun : Machine 3
  | 0, false => (true, true, some 1)
  | 0, true => (true, true, none)
  | 1, false => (true, false, some 1)
  | 1, true => (false, true, some 2)
  | 2, false => (true, false, some 2)
  | 2, true => (true, false, some 0)

private theorem steps_longRun : steps longRun 0 = 21 := steps_eq (by decide) (by decide)

end Googology.Beaver

namespace Googology

/-- S(n), also written BB(n) or BB₀(n), is the longest halting time of a binary n-state Turing machine
started on a blank, two-way infinite tape. Count the transition entering the separate halt
state. A nonhalting table contributes zero. Radó's other function Σ(n) counts final ones. -/
@[googol_node "Busy beaver time S({})"]
noncomputable def busyBeaverSteps : Fn
  | 0 => 0
  | n + 1 => ((Finset.univ.sup (fun M : Beaver.Machine (n + 1) => Beaver.steps M 0) : ℕ) : ℕ∞)

@[googol_edge] theorem busyBeaverSteps_finite : Fn.AllFinite busyBeaverSteps := by
  intro n
  cases n <;> exact ENat.natCast_ne_top _

/-- Each transition writes at most one new mark, even if it continues into the halt state. -/
@[googol_edge] theorem busyBeaver_le_steps : Fn.LeFrom 0 busyBeaver busyBeaverSteps := by
  intro n _
  cases n with
  | zero => rfl
  | succ n =>
    apply Nat.cast_le.mpr
    exact Finset.sup_le fun M _ => (Beaver.score_le_steps M 0).trans
      (Finset.le_sup (f := fun T : Beaver.Machine (n + 1) => Beaver.steps T 0) (Finset.mem_univ M))

/-- At input three the ordinary time record is 21 transitions. A verified search simulates the
three-state machines, choosing a table entry only when it is read. Every machine still running after
21 steps is shown to run forever by a finite set of shadows of its configurations that no move
leaves. -/
@[googol_edge] theorem busyBeaverSteps_three : busyBeaverSteps 3 = 21 :=
  congrArg (Nat.cast (R := ℕ∞)) (Beaver.Search.sup_eq_of_winner
    (fun M : Beaver.Machine 3 => Beaver.steps_le (Beaver.Search.bounded_three M)) _
    Beaver.steps_longRun)

end Googology
