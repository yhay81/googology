import Googology.Notation.BusyBeaver
import Mathlib.Logic.Function.Iterate

/-!
# Following a Turing machine by macro steps

A run of astronomical length is followed by composing rules of the form "from this configuration the
machine gets to that one", without counting transitions. Once such a chain ends in the halt
state, the score of the machine is the number of ones on that last tape, since a halted
configuration never changes again.
-/

namespace Googology.Beaver.Macro

/-- `Reach M c d`: started from `c`, the machine is in the configuration `d` after some time. -/
def Reach (M : Machine n) (c d : Config n) : Prop := ∃ t, (step M)^[t] c = d

theorem Reach.trans {M : Machine n} {c d e : Config n} (h : Reach M c d) (h' : Reach M d e) :
    Reach M c e := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨u, rfl⟩ := h'
  exact ⟨u + t, Function.iterate_add_apply ..⟩

theorem run_eq_iterate (M : Machine n) (start : Fin n) (t : ℕ) :
    run M start t = (step M)^[t] ⟨some start, [], false, []⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih, run]

/-- The tape at any halted configuration reached from the blank start is the one that is scored. -/
theorem score_eq_of_reach {M : Machine n} {start : Fin n} {c : Config n}
    (h : Reach M ⟨some start, [], false, []⟩ c) (halted : c.state = none) :
    score M start = ones c := by
  classical
  obtain ⟨t, ht⟩ := h
  rw [← run_eq_iterate] at ht
  have halt : ∃ t, (run M start t).state = none := ⟨t, ht ▸ halted⟩
  have frozen (u : ℕ) : run M start (Nat.find halt + u) = run M start (Nat.find halt) := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [← Nat.add_assoc, run, ih, step, Nat.find_spec halt]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' halt (ht ▸ halted))
  rw [score, dite_eq_left halt, ← ht, frozen u]

/-- A state that reads `a`, writes `b` and stays in place while moving left crosses a block. -/
theorem sweep_left {M : Machine n} {q : Fin n} {a b : Bool} (h : M q a = (b, false, some q))
    (m : ℕ) (L R : List Bool) :
    Reach M ⟨some q, List.replicate m a ++ L, a, R⟩ ⟨some q, L, a, List.replicate m b ++ R⟩ := by
  induction m generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    have first : Reach M ⟨some q, List.replicate (m + 1) a ++ L, a, R⟩
        ⟨some q, List.replicate m a ++ L, a, b :: R⟩ := ⟨1, by simp [step, h, List.replicate_succ]⟩
    have shift : List.replicate m b ++ b :: R = List.replicate (m + 1) b ++ R := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    exact shift ▸ first.trans (ih (b :: R))

end Googology.Beaver.Macro
