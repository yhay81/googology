import Googology.Catalog.BusyBeaverSteps

/-!
# Three states leave at most six ones

The search that gives S(3) = 21 also bounds the number of ones on the final tape.
-/

namespace Googology

namespace Beaver

private theorem score_le {M : Machine n} {start : Fin n}
    (h : Search.Bounded M t S (Search.blank start)) : score M start ≤ S := by
  classical
  unfold score
  split
  · next halt =>
    rcases h with h | ⟨u, -, halted, le⟩
    · exact absurd (Search.run_eq_after M start _ ▸ Nat.find_spec halt) (h _)
    · rw [← Search.run_eq_after] at halted le
      have frozen (k : ℕ) : run M start (Nat.find halt + k) = run M start (Nat.find halt) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [← Nat.add_assoc, run, ih, step, Nat.find_spec halt]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' halt halted)
      rwa [hk, frozen] at le
  · exact Nat.zero_le _

/-- A three-state machine that halts at its 14th move with six ones. -/
private def sixOnes : Machine 3
  | 0, false => (true, true, some 1)
  | 0, true => (true, true, none)
  | 1, false => (false, true, some 2)
  | 1, true => (true, true, some 1)
  | 2, false => (true, false, some 2)
  | 2, true => (true, false, some 0)

private theorem score_sixOnes : score sixOnes 0 = 6 := by
  classical
  have halt : ∃ t, (run sixOnes 0 t).state = none := ⟨14, by decide⟩
  have first : Nat.find halt = 14 := (Nat.find_eq_iff _).2 ⟨by decide, by decide⟩
  rw [show score sixOnes 0 = _ from dite_eq_left halt, first]
  decide

end Beaver

/-- Lin and Radó's value. The verified search for S(3) = 21 shows that a three-state machine runs
forever or halts with at most six ones, and one machine leaves six after 14 moves. -/
@[googol_edge] theorem busyBeaver_three : busyBeaver 3 = 6 :=
  congrArg (Nat.cast (R := ℕ∞)) (Beaver.Search.sup_eq_of_winner
    (fun M : Beaver.Machine 3 => Beaver.score_le (Beaver.Search.bounded_three M)) _
    Beaver.score_sixOnes)

end Googology
