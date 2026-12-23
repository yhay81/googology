import Googology.Catalog.OracleBeaver
import Googology.Notation.ScoreTime

/-!
# Busy beaver scores against running times

A machine cannot leave more ones than it makes steps, so Σ(n) ≤ S(n). In the other direction, a
machine with eight times as many states can leave a mark for every step that it simulates.
So the scores, like the running times, outgrow every computable function.
-/

namespace Googology

/-- A machine with 8n states can simulate any machine with n states and add one mark to its tape for
every simulated step, and more states do no harm. So S(n) ≤ Σ(8n). -/
theorem busyBeaverSteps_le_busyBeaver {n m : ℕ} (h : 8 * n ≤ m) :
    busyBeaverSteps n ≤ busyBeaver m := by
  classical
  cases n with
  | zero => exact zero_le
  | succ n =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine Nat.cast_le.mpr (Finset.sup_le fun M _ => ?_)
    by_cases halts : ∃ t, (Beaver.run M 0 t).state = none
    · rw [Beaver.steps, dite_eq_left halts]
      obtain ⟨T, large⟩ := Beaver.ScoreTime.exists_score_ge_time M h
        (fun _ => Nat.find_min halts) (Nat.find_spec halts)
      exact large.trans
        (Finset.le_sup (f := fun T : Beaver.Machine (m + 1) => Beaver.score T 0) (Finset.mem_univ T))
    · rw [Beaver.steps, dite_eq_right halts]
      exact Nat.zero_le _

/-- The score function eventually exceeds every computable function f. Write n = 8m + r with r < 8. For
each r the running time S(m) eventually exceeds the computable function f(8m + r) of m, and
S(m) ≤ Σ(8m + r). -/
theorem eventuallyLT_busyBeaver_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    Fn.EventuallyLT (fun n => (f n : ℕ∞)) busyBeaver := by
  have residue (r : ℕ) : Computable fun m => f (8 * m + r) :=
    hf.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 8) .id) (.const r)).to_comp
  choose N hN using fun r => eventuallyLT_busyBeaverSteps_of_computable (residue r)
  refine ⟨8 * (Finset.range 8).sup N, fun n hn => ?_⟩
  have threshold : N (n % 8) ≤ n / 8 :=
    (Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt n (by decide)))).trans (by omega)
  have below := hN (n % 8) (n / 8) threshold
  simp only [Nat.div_add_mod] at below
  exact below.trans_le (busyBeaverSteps_le_busyBeaver (Nat.mul_div_le n 8))

/-- A program can search for a length that no admissible sequence of trees has, which bounds TREE by a
computable function. The largest score exceeds every computable function at all sufficiently large
inputs, because it keeps up with the running time of machines with an eighth of the states. -/
@[googol_edge]
theorem tree_eventuallyLT_busyBeaver : Fn.EventuallyLT tree busyBeaver := by
  obtain ⟨g, hg, bound⟩ := exists_computable_tree_bound
  obtain ⟨N, hN⟩ := eventuallyLT_busyBeaver_of_computable hg
  exact ⟨N, fun n hn => (bound n).trans_lt (hN n hn)⟩

end Googology
