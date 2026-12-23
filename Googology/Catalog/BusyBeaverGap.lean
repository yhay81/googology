import Googology.Catalog.BusyBeaverSteps
import Googology.Notation.BlankRun

/-!
# More steps than ones

From two states on, the longest halting run has more steps than the best final tape has ones.
-/

namespace Googology

namespace Beaver

/-- A machine whose score is its number of steps halts within as many steps as it has states. -/
theorem score_lt_steps_or_le (M : Machine n) (start : Fin n) :
    score M start < steps M start ∨ score M start ≤ n := by
  classical
  by_cases h : ∃ t, (run M start t).state = none
  · have score_eq : score M start = ones (run M start (Nat.find h)) := dite_eq_left h
    have steps_eq : steps M start = Nat.find h := dite_eq_left h
    rcases (score_le_steps M start).lt_or_eq with lt | eq
    · exact .inl lt
    · refine .inr ((score_le_steps M start).trans ?_)
      rw [steps_eq]
      exact le_of_ones (Nat.find_spec h) (fun u hu => Nat.find_min h hu)
        (score_eq.symm.trans (eq.trans steps_eq))
  · refine .inr ?_
    rw [show score M start = 0 from dite_eq_right h]
    exact Nat.zero_le n

theorem steps_walk (n : ℕ) : steps (walk n) 0 = n + 3 :=
  Marxen.steps_eq_of_run (walk_active (Nat.lt_succ_self _)) run_walk_end

end Beaver

/-- If the best machine leaves as many ones as it makes steps, it has read a blank at every step.
Then no state occurs twice, so it has made at most n steps, and another machine makes n + 1. -/
theorem busyBeaver_lt_steps {n : ℕ} (h : 2 ≤ n) : busyBeaver n < busyBeaverSteps n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply Nat.cast_lt.mpr
  have le (M : Beaver.Machine (n + 2)) : Beaver.steps M 0 ≤ _ :=
    Finset.le_sup (f := fun M : Beaver.Machine (n + 1 + 1) => Beaver.steps M 0) (Finset.mem_univ M)
  have long := (Beaver.steps_walk n).symm.trans_le (le _)
  refine (Finset.sup_lt_iff (Nat.zero_lt_of_lt long)).mpr fun M _ => ?_
  rcases Beaver.score_lt_steps_or_le M 0 with lt | small
  · exact lt.trans_le (le M)
  · exact (Nat.lt_succ_of_le small).trans_le long

/-- The inequality holds from two states on. With one state both records are 1. -/
@[googol_edge] theorem busyBeaver_eventuallyLT_steps :
    Fn.EventuallyLT busyBeaver busyBeaverSteps := ⟨2, fun _ => busyBeaver_lt_steps⟩

@[googol_edge] theorem busyBeaver_five_lt_steps : busyBeaver 5 < busyBeaverSteps 5 :=
  busyBeaver_lt_steps (by decide)

@[googol_edge] theorem busyBeaver_six_lt_steps : busyBeaver 6 < busyBeaverSteps 6 :=
  busyBeaver_lt_steps (by decide)

end Googology
