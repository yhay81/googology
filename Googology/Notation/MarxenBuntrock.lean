import Googology.Notation.ChampionMachine

/-!
# The five-state champion of Marxen and Buntrock

The machine is `1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`, found by Heiner Marxen and Jürgen Buntrock.
The rules below follow the analysis at https://bbchallenge.org/~pascal.michel/beh.html .

Let `C n` be a block of `n` ones with state A on the blank square to its left. From there

* `C (3k)` leads to `C (5k + 6)` in `5k² + 19k + 15` steps,
* `C (3k + 1)` leads to `C (5k + 9)` in `5k² + 25k + 27` steps,
* `C (3k + 2)` halts after `6k + 12` steps with `k + 4` ones.

In each case the head first cuts the block into copies of `001`. Then every trip to the right and
back turns one copy, together with the two blanks that the trip uses on the left, into five more
ones of a new block. The blank tape is `C 0`, and fourteen rounds lead to `C 12284`, which halts.
Adding up the fifteen lengths gives 47,176,870 steps, so no part of the run has to be simulated.
-/

namespace Googology.Beaver.Marxen

open Champion (marks marks_marks marks_cons)

/-- `ReachIn M t c d`: started from `c`, the machine is in the configuration `d` after `t` steps. -/
def ReachIn (M : Machine n) (t : ℕ) (c d : Config n) : Prop := (step M)^[t] c = d

theorem ReachIn.trans {M : Machine n} {t u : ℕ} {c d e : Config n} (h : ReachIn M t c d)
    (h' : ReachIn M u d e) : ReachIn M (t + u) c e := by
  rw [ReachIn, Nat.add_comm, Function.iterate_add_apply, h, h']

theorem ReachIn.cast {M : Machine n} {t u : ℕ} {c d : Config n} (h : ReachIn M t c d)
    (e : t = u) : ReachIn M u c d := e ▸ h

/-- The transition table, with the states A to E numbered 0 to 4. -/
def machine : Machine 5
  | 0, false => (true, true, some 1)
  | 0, true => (true, false, some 2)
  | 1, false => (true, true, some 2)
  | 1, true => (true, true, some 1)
  | 2, false => (true, true, some 3)
  | 2, true => (false, false, some 4)
  | 3, false => (true, false, some 0)
  | 3, true => (true, false, some 3)
  | 4, false => (true, true, none)
  | 4, true => (false, false, some 0)

/-! ### Sweeps -/

/-- State `q`, about to read the nearest symbol of `L`, with `R` behind it. -/
abbrev leftward (q : Fin 5) (L R : List Bool) : Config 5 := ⟨some q, L.tail, L.headD false, R⟩

/-- State `q`, about to read the nearest symbol of `R`, with `L` behind it. -/
abbrev rightward (q : Fin 5) (L R : List Bool) : Config 5 := ⟨some q, L, R.headD false, R.tail⟩

/-- The configuration `C n`. -/
abbrev block (n : ℕ) : Config 5 := ⟨some 0, [], false, marks n []⟩

/-- `j` copies of `001`, followed by `R`. -/
def gaps : ℕ → List Bool → List Bool
  | 0, R => R
  | j + 1, R => false :: false :: true :: gaps j R

/-- State B runs to the right over a block of ones. -/
theorem run_right (n : ℕ) (L R : List Bool) :
    ReachIn machine n (rightward 1 L (marks n R)) (rightward 1 (marks n L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have first : ReachIn machine 1 (rightward 1 L (marks (n + 1) R))
        (rightward 1 (true :: L) (marks n R)) := by simp [ReachIn, step, machine, marks]
    have h := (first.trans (ih (true :: L))).cast (Nat.add_comm 1 n)
    rwa [marks_cons] at h

/-- State D runs to the left over a block of ones. -/
theorem run_left (n : ℕ) (L R : List Bool) :
    ReachIn machine n (leftward 3 (marks n L) R) (leftward 3 L (marks n R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have first : ReachIn machine 1 (leftward 3 (marks (n + 1) L) R)
        (leftward 3 (marks n L) (true :: R)) := by simp [ReachIn, step, machine, marks]
    have h := (first.trans (ih (true :: R))).cast (Nat.add_comm 1 n)
    rwa [marks_cons] at h

/-- States A, C, E in turn cut a block of ones into copies of `001`. -/
theorem cut (j : ℕ) (L R : List Bool) :
    ReachIn machine (3 * j) (leftward 0 (marks (3 * j) L) R) (leftward 0 L (gaps j R)) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have last : ReachIn machine 3 (leftward 0 (marks 3 L) (gaps j R))
        (leftward 0 L (gaps (j + 1) R)) := by simp [ReachIn, step, machine, marks, gaps]
    have h := ih (marks 3 L)
    rw [marks_marks] at h
    exact h.trans last

/-- One trip to the right and back turns a copy of `001` into five more ones. -/
theorem trip (a : ℕ) (R : List Bool) :
    ReachIn machine (2 * a + 8) ⟨some 0, [], false, marks a (gaps 1 R)⟩
      ⟨some 0, [], false, marks (a + 5) R⟩ := by
  have start : ReachIn machine 1 ⟨some 0, [], false, marks a (gaps 1 R)⟩
      (rightward 1 [true] (marks a (gaps 1 R))) := by simp [ReachIn, step, machine]
  have turn : ReachIn machine 2 (rightward 1 (marks a [true]) (gaps 1 R))
      (leftward 3 (marks (a + 4) []) R) := by
    simp [ReachIn, step, machine, marks, marks_cons, gaps]
  have last : ReachIn machine 1 (leftward 3 [] (marks (a + 4) R))
      ⟨some 0, [], false, marks (a + 5) R⟩ := by simp [ReachIn, step, machine, marks]
  exact (start.trans ((run_right a _ _).trans (turn.trans ((run_left (a + 4) _ _).trans last)))).cast
    (by ring)

/-- All `j` copies of `001` are used up, and the last one of the tape joins the new block. -/
theorem grow (j a : ℕ) :
    ReachIn machine (j * (5 * j + 2 * a + 3)) ⟨some 0, [], false, marks a (gaps j [true])⟩
      (block (a + 5 * j + 1)) := by
  induction j generalizing a with
  | zero => rw [Nat.zero_mul, gaps, marks_cons]; rfl
  | succ j ih =>
    have h := ((trip a (gaps j [true])).trans (ih (a + 5))).cast
      (show _ = (j + 1) * (5 * (j + 1) + 2 * a + 3) by ring)
    rwa [show a + 5 + 5 * j + 1 = a + 5 * (j + 1) + 1 by ring] at h

/-! ### The three rules -/

/-- The head crosses the block, adds three ones at its right end and turns back. -/
theorem cross (n : ℕ) :
    ReachIn machine (n + 4) (block n) (leftward 0 (marks (n + 3) []) [true]) := by
  have start : ReachIn machine 1 (block n) (rightward 1 [true] (marks n [])) := by
    simp [ReachIn, step, machine]
  have turn : ReachIn machine 3 (rightward 1 (marks n [true]) [])
      (leftward 0 (marks (n + 3) []) [true]) := by
    simp [ReachIn, step, machine, marks, marks_cons]
  exact (start.trans ((run_right n _ _).trans turn)).cast (by ring)

/-- After the cut, the `n % 3` ones at the left end are still there. -/
theorem cross_cut (k r : ℕ) : ReachIn machine (6 * k + r + 7) (block (3 * k + r))
    (leftward 0 (marks r []) (gaps (k + 1) [true])) := by
  have h := cross (3 * k + r)
  rw [show 3 * k + r + 3 = 3 * (k + 1) + r by ring, ← marks_marks] at h
  exact (h.trans (cut (k + 1) _ _)).cast (by ring)

theorem round_zero (k : ℕ) :
    ReachIn machine (5 * k ^ 2 + 19 * k + 15) (block (3 * k)) (block (5 * k + 6)) := by
  have h := ((cross_cut k 0).trans (grow (k + 1) 0)).cast
    (show _ = 5 * k ^ 2 + 19 * k + 15 by ring)
  rwa [show 0 + 5 * (k + 1) + 1 = 5 * k + 6 by ring] at h

theorem round_one (k : ℕ) :
    ReachIn machine (5 * k ^ 2 + 25 * k + 27) (block (3 * k + 1)) (block (5 * k + 9)) := by
  have edge : ReachIn machine 5 (leftward 0 (marks 1 []) (gaps (k + 1) [true]))
      ⟨some 0, [], false, marks 3 (gaps (k + 1) [true])⟩ := by
    simp [ReachIn, step, machine, marks]
  have h := ((cross_cut k 1).trans (edge.trans (grow (k + 1) 3))).cast
    (show _ = 5 * k ^ 2 + 25 * k + 27 by ring)
  rwa [show 3 + 5 * (k + 1) + 1 = 5 * k + 9 by ring] at h

/-- The last configuration before the halt. -/
abbrev final (k : ℕ) : Config 5 := ⟨some 4, [], false, false :: true :: gaps (k + 1) [true]⟩

theorem round_two (k : ℕ) : ReachIn machine (6 * k + 11) (block (3 * k + 2)) (final k) := by
  have edge : ReachIn machine 2 (leftward 0 (marks 2 []) (gaps (k + 1) [true])) (final k) := by
    simp [ReachIn, step, machine, marks]
  exact (cross_cut k 2).trans edge

theorem ones_final (k : ℕ) : ones (step machine (final k)) = k + 4 := by
  have count (j : ℕ) : (gaps j [true]).count true = j + 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [gaps, ih]
  simp [step, machine, ones, count]
  omega

/-! ### The run -/

/-- Fourteen rounds and the way to the halt. -/
theorem run_final : run machine 0 47176869 = final 4094 := by
  have h := (round_zero 0).trans <| (round_zero 2).trans <| (round_one 5).trans <|
    (round_one 11).trans <| (round_one 21).trans <| (round_zero 38).trans <|
    (round_one 65).trans <| (round_one 111).trans <| (round_zero 188).trans <|
    (round_one 315).trans <| (round_zero 528).trans <| (round_zero 882).trans <|
    (round_zero 1472).trans <| (round_one 2455).trans <| round_two 4094
  rw [Macro.run_eq_iterate]
  exact h.cast (by norm_num)

/-- The machine halts on the blank tape with 4098 ones. -/
theorem score_eq : score machine 0 = 4098 := by
  have halt : run machine 0 (47176869 + 1) = step machine (final 4094) := by rw [run, run_final]
  rw [Macro.run_eq_iterate] at halt
  rw [Macro.score_eq_of_reach ⟨_, halt⟩ rfl, ones_final]

end Googology.Beaver.Marxen
