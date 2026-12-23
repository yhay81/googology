import Googology.Catalog.BusyBeaverSteps
import Googology.Notation.HaltingSurvey
import Googology.Notation.OracleMachine
import Googology.Notation.OracleSurvey

/-!
# Oracle Busy Beaver functions

The ordinary Busy Beaver BB₀ is the longest halting time S(n) on a blank tape. Each oracle
level gives the contestants a stronger question they can ask in one step. At level one they
can decide ordinary halting. At level two they can decide halting for level-one machines.
At ω a single machine can choose a different finite level for each question.

At three states ordinary BB has value 21, while TREE(3) exceeds Graham's number. At all
sufficiently large inputs ordinary BB exceeds TREE, whose finite search eventually finishes.
The higher Busy Beaver functions repeat this jump in growth for machines with stronger oracles.

Scott Aaronson's *The Busy Beaver Frontier*, §3, describes these growth rates and leaves the
query convention open. Here queries read a binary integer to the right starting at the head,
least significant bit first. A yes/no answer selects the next state without moving the head.
Program codes use natural-number pairing. These choices fix the values at particular inputs.
Each value is finite because a fixed state count allows only finitely many transition tables.
-/

namespace Googology

private noncomputable def oracleTime (oracle : OracleBeaver.Oracle) : Fn :=
  fun n => (OracleBeaver.longest oracle n : ℕ∞)

private theorem oracleTime_finite (oracle : OracleBeaver.Oracle) : Fn.AllFinite (oracleTime oracle) :=
  fun _ => ENat.natCast_ne_top _

/-- Ordinary machines keep their states and running times when they ignore the oracle. -/
private theorem steps_le_oracleTime (oracle : OracleBeaver.Oracle) :
    Fn.LeFrom 0 busyBeaverSteps (oracleTime oracle) := by
  intro n _
  cases n with
  | zero => rfl
  | succ n =>
    apply Nat.cast_le.mpr
    apply Finset.sup_le
    intro M _
    have h := OracleBeaver.steps_le_longest oracle (OracleBeaver.lift M)
    classical
    simpa [OracleBeaver.steps, OracleBeaver.Halts, OracleBeaver.run_lift, Beaver.steps] using h

/-- BB₁(n) is the longest halting time of an n-state binary machine that can ask whether a
program halts on a blank tape. For example, knowing ordinary BB lets one answer that question
by running the program up to its time limit. Even with those answers, no algorithm computes
BB₁ at every input. Aaronson, The Busy Beaver Frontier (2020), §3. -/
@[googol_node "Super Busy Beaver BB₁({})"]
noncomputable def busyBeaverOneJump : Fn := oracleTime (OracleBeaver.finiteJump 1)

/-- BB₂(n) gives an n-state machine an oracle for whether machines equipped with the ordinary
halting oracle will halt. This second jump is often called SUPERHALT. Take the maximum running
time over the tables that halt. Aaronson, The Busy Beaver Frontier (2020), §3. -/
@[googol_node "Oracle Busy Beaver BB₂({})"]
noncomputable def busyBeaverTwoJumps : Fn := oracleTime (OracleBeaver.finiteJump 2)

/-- BB₃(n) is the maximum halting time when a contestant can decide whether a machine with the
second-jump oracle halts. The same construction defines BBₖ for every finite level k ≥ 1.
Aaronson, The Busy Beaver Frontier (2020), §3. -/
@[googol_node "Oracle Busy Beaver BB₃({})"]
noncomputable def busyBeaverThreeJumps : Fn := oracleTime (OracleBeaver.finiteJump 3)

/-- BBω(n) takes the longest halting run with access to all finite jumps. Each question
encodes a pair (k, e) and receives the answer of jump k on program code e. The machine may
choose k during its run. The input n still counts active states. Aaronson, The Busy Beaver
Frontier (2020), §3. -/
@[googol_node "Limit Busy Beaver BB_{ω}({})"]
noncomputable def busyBeaverOmega : Fn := oracleTime OracleBeaver.omegaJump

@[googol_edge] theorem busyBeaverOneJump_finite : Fn.AllFinite busyBeaverOneJump :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverTwoJumps_finite : Fn.AllFinite busyBeaverTwoJumps :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverThreeJumps_finite : Fn.AllFinite busyBeaverThreeJumps :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverOmega_finite : Fn.AllFinite busyBeaverOmega :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverSteps_le_oneJump : Fn.LeFrom 0 busyBeaverSteps busyBeaverOneJump :=
  steps_le_oracleTime _

@[googol_edge] theorem busyBeaverSteps_le_twoJumps : Fn.LeFrom 0 busyBeaverSteps busyBeaverTwoJumps :=
  steps_le_oracleTime _

@[googol_edge] theorem busyBeaverSteps_le_threeJumps : Fn.LeFrom 0 busyBeaverSteps busyBeaverThreeJumps :=
  steps_le_oracleTime _

@[googol_edge] theorem busyBeaverSteps_le_omega : Fn.LeFrom 0 busyBeaverSteps busyBeaverOmega :=
  steps_le_oracleTime _

/-- For large n, an oracle machine with n states can ask which ordinary n-state machines halt, run
each of those and so outlast them all. Writing n takes only a fraction of the states. -/
@[googol_edge]
theorem busyBeaverSteps_eventuallyLT_oneJump : Fn.EventuallyLT busyBeaverSteps busyBeaverOneJump := by
  classical
  obtain ⟨N, hN⟩ := HaltingSurvey.exists_forall_lt_longest
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have beats := hN n (by omega)
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun M : Beaver.Machine (n + 1) => Beaver.steps M 0
  refine Nat.cast_lt.mpr (hM ▸ ?_)
  by_cases h : ∃ t, (Beaver.run M 0 t).state = none
  · rw [Beaver.steps, dite_eq_left h]
    exact beats M _ (Nat.find_spec h) fun t ht => Nat.find_min h ht
  · rw [Beaver.steps, dite_eq_right h]
    exact Nat.zero_lt_one.trans <| beats (fun _ _ => (false, false, none)) 1 rfl fun t ht => by
      obtain rfl : t = 0 := by omega
      exact Option.some_ne_none _

/-- Busy Beaver machines with the oracle O' eventually outlast those with the oracle O if O' can
answer the questions to O and the halting questions about machines with the oracle O. -/
private theorem oracleTime_eventuallyLT {O O' : OracleBeaver.Oracle}
    (weak : OracleReduction.Reduces O O') (halting : OracleReduction.Reduces (OracleBeaver.jump O) O') :
    Fn.EventuallyLT (oracleTime O) (oracleTime O') := by
  obtain ⟨N, hN⟩ := OracleSurvey.exists_forall_longest_lt weak halting
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Nat.cast_lt.mpr (hN n (by omega))

/-- With the second jump, a machine can ask which n-state machines with the halting oracle halt and
what that oracle answers them, so for large n it can run each of those and outlast them all. -/
@[googol_edge]
theorem busyBeaverOneJump_eventuallyLT_twoJumps :
    Fn.EventuallyLT busyBeaverOneJump busyBeaverTwoJumps :=
  oracleTime_eventuallyLT (OracleReduction.reduces_jump _) (OracleReduction.reduces_self _)

/-- With the third jump, a machine can in the same way find and run all n-state machines with the
second jump that halt. -/
@[googol_edge]
theorem busyBeaverTwoJumps_eventuallyLT_threeJumps :
    Fn.EventuallyLT busyBeaverTwoJumps busyBeaverThreeJumps :=
  oracleTime_eventuallyLT (OracleReduction.reduces_jump _) (OracleReduction.reduces_self _)

/-- The oracle at ω answers questions to the third and to the fourth jump, which is enough to find
and run all n-state machines with the third jump that halt. -/
@[googol_edge]
theorem busyBeaverThreeJumps_eventuallyLT_omega :
    Fn.EventuallyLT busyBeaverThreeJumps busyBeaverOmega :=
  oracleTime_eventuallyLT (OracleReduction.reduces_omega 2) (OracleReduction.reduces_omega 3)

end Googology
