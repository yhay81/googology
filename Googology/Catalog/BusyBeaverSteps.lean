import Googology.Catalog.BusyBeaver
import Googology.Catalog.CubeRamsey
import Googology.Notation.ChampionMachine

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

/-- The six-state champion of June 2025 halts with more than `2↑↑↑5 = 2↑↑(2↑↑65536)` ones. Its nested
binary counters make three towers of twos in a row, each as high as a number that the one before it
has produced. -/
@[googol_edge]
theorem pentation_five_lt_score_six : binaryPentation 5 < busyBeaver 6 := by
  apply Nat.cast_lt.mpr
  have score : Beaver.score Beaver.Champion.machine 0 ≤ _ :=
    Finset.le_sup (f := fun M : Beaver.Machine 6 => Beaver.score M 0) (Finset.mem_univ _)
  exact lt_of_lt_of_le Beaver.Champion.score_large score

/-- A machine that leaves more than `2↑↑↑5` ones has made more steps than that. -/
@[googol_edge]
theorem pentation_five_lt_beaver_six : binaryPentation 5 < busyBeaverSteps 6 :=
  pentation_five_lt_score_six.trans_le (busyBeaver_le_steps 6 (Nat.zero_le _))

end Googology
