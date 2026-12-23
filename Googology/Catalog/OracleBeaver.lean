import Googology.Catalog.BusyBeaverSteps
import Googology.Catalog.Goodstein
import Googology.Catalog.Trees
import Googology.Notation.BadSequence
import Googology.Notation.BeaverCompiler
import Googology.Notation.GoodsteinPrimrec
import Googology.Notation.GoodsteinOrdinalValue
import Googology.Notation.Kruskal
import Googology.Notation.OracleMachine
import Googology.Notation.TreeSearch
import Mathlib.Computability.RE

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

/-- The time function of ordinary Busy Beaver eventually exceeds every computable function f,
because machines with n states, for large n, can print n and then compute for more than f(n)
steps. -/
theorem eventuallyLT_busyBeaverSteps_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    Fn.EventuallyLT (fun n => (f n : ℕ∞)) busyBeaverSteps := by
  classical
  obtain ⟨N, hN⟩ := BeaverCompiler.exists_machine_of_computable hf
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨T, k, hk, halt, first⟩ := hN n (by omega)
  have h : ∃ t, (Beaver.run T 0 t).state = none := ⟨k, halt⟩
  have steps : Beaver.steps T 0 = k := by
    rw [Beaver.steps, dite_eq_left h]
    exact (Nat.find_eq_iff h).mpr ⟨halt, first⟩
  exact Nat.cast_lt.mpr <| (steps ▸ hk).trans_le <|
    Finset.le_sup (f := fun T : Beaver.Machine (n + 1) => Beaver.steps T 0) (Finset.mem_univ T)

/-- A function below a computable one is eventually below the time function. -/
private theorem eventuallyLT_busyBeaverSteps_of_bound {f : Fn}
    (h : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n) : Fn.EventuallyLT f busyBeaverSteps := by
  obtain ⟨g, hg, bound⟩ := h
  obtain ⟨N, hN⟩ := eventuallyLT_busyBeaverSteps_of_computable hg
  exact ⟨N, fun n hn => (bound n).trans_lt (hN n hn)⟩

/-- Suppose that a computable test of n and m succeeds for some m at every n, and that f(n) is at most
every such m. Then a program can search for m, so f has a computable bound. -/
private theorem exists_computable_bound_of_search {f : Fn} {P : ℕ → ℕ → Prop}
    (hP : ComputablePred fun x : ℕ × ℕ => P x.1 x.2) (total : ∀ n, ∃ m, P n m)
    (bound : ∀ n m, P n m → f n ≤ m) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n := by
  classical
  exact ⟨_, Computable.find hP total, fun n => bound n _ (Nat.find_spec (total n))⟩

/-- The first m for which no admissible sequence of m trees exists bounds TREE. -/
theorem exists_computable_tree_bound : ∃ g : ℕ → ℕ, Computable g ∧ ∀ k, tree k ≤ g k := by
  refine exists_computable_bound_of_search (P := fun k m => ¬ TreeSearch.Found k m)
    (PrimrecRel.not TreeSearch.primrecRel_found).computablePred (fun k => ?_) fun k m h => ?_
  · obtain ⟨N, hN⟩ := BadSequence.exists_length_bound
      (S := fun i => {T : LabelledTree k | T.size ≤ i + 1})
      Kruskal.wellQuasiOrdered_embeds fun _ => Kruskal.finite_size_le _
    refine ⟨N + 1, fun h => ?_⟩
    obtain ⟨T, hT⟩ := TreeSearch.admissible_of_found h
    exact (hN _ T hT).not_gt N.lt_succ_self
  · refine supOf_le fun l ⟨T, bound, bad⟩ => Nat.cast_le.mpr (not_lt.mp fun hl => h ?_)
    exact TreeSearch.found_of_admissible
      ⟨fun i => T (i.castLE hl.le), fun i => bound _, fun i j hij => bad _ _ hij⟩

/-- Running a Goodstein sequence until it reaches zero computes its length. -/
theorem exists_computable_goodstein_bound :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, goodstein n ≤ g n :=
  exists_computable_bound_of_search
    (Primrec.eq.comp GoodsteinPrimrec.primrec_term (Primrec.const 0)).computablePred
    GoodsteinOrdinalValue.exists_term_eq_zero fun n _ =>
      firstWitness_le (P := fun t => Goodstein.term n t = 0)

/-- A sequence of m trees is a finite table, so a program can test whether an admissible sequence of
length m exists. Kruskal's theorem guarantees that the test fails for some m, and TREE is below the
first such m. Ordinary Busy Beaver exceeds the result of this search at every sufficiently large
input. -/
@[googol_edge]
theorem tree_eventuallyLT_busyBeaverSteps : Fn.EventuallyLT tree busyBeaverSteps :=
  eventuallyLT_busyBeaverSteps_of_bound exists_computable_tree_bound

/-- Every Goodstein sequence reaches zero, because replacing each base by ω gives ordinals that
decrease at every step. The terms are primitive recursive, so running the sequence to zero computes
its length. Ordinary Busy Beaver therefore exceeds that length at every sufficiently large input. -/
@[googol_edge]
theorem goodstein_eventuallyLT_busyBeaverSteps : Fn.EventuallyLT goodstein busyBeaverSteps :=
  eventuallyLT_busyBeaverSteps_of_bound exists_computable_goodstein_bound

end Googology
