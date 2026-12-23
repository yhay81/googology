import Googology.Notation.CodedOracleMachine
import Googology.Notation.HaltingSurvey
import Googology.Notation.OracleReduction

/-!
# A stronger oracle outlasts a weaker one

Suppose that an oracle O' can answer the questions to O and the halting questions about machines with
the oracle O. For large n, a machine with n states and the oracle O' then runs longer than all
machines with n states and the oracle O that halt. As in the survey for ordinary machines, it goes
through all codes below a bound and runs the coded machines that halt. Before each step of a coded
machine it finds out what O would say to the current question.

The questions to O' can be chosen as large as necessary, so the machine never has to lower its own
question.
-/

namespace Googology.OracleSurvey

open OracleBeaver OracleProgram CounterFunctions HaltingSurvey CodedOracleMachine OracleReduction

/-! ### The input -/

/-- The registers for the input K·q + s. -/
def input (K q s z : ℕ) : ℕ := if z = 0 then K else if z = 1 then q else if z = 2 then s else 0

/-- Writing the input takes only a fraction of the states, so for every program c and large n, a
machine with n + 1 states can write n + 1 and then run c. -/
theorem exists_input (c : Cmd) : ∃ K N, ∀ n ≥ N, ∃ q s, K * q + s = n + 1 ∧
    ∀ (O : Oracle) (t : ℕ) (r : Store), Exec O c t (input K q s, 0) r → t < longest O (n + 1) := by
  obtain ⟨w, hw⟩ := exists_within (.seq (.inc 2) c)
  have h2 : 2 < w := hw.1
  let C := Fintype.card (IncState w)
  have hC : 0 < C := Fintype.card_pos_iff.mpr ⟨.seek 0⟩
  let F := Fintype.card (compile w c).State
  refine ⟨2 * C, 2 * C * (4 * C + F + 6), fun n hn =>
    ⟨(n + 1) / (2 * C), (n + 1) % (2 * C), Nat.div_add_mod _ _, fun O t r run => ?_⟩⟩
  have sum := Nat.div_add_mod (n + 1) (2 * C)
  have small := Nat.mod_lt (n + 1) (show 0 < 2 * C by omega)
  have large : 4 * C + F + 6 ≤ (n + 1) / (2 * C) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  generalize (n + 1) / (2 * C) = q at *
  generalize (n + 1) % (2 * C) = s at *
  let program : Cmd := .seq
    (.seq (times (.inc 0) (2 * C)) <| .seq (times (.inc 1) q) (times (.inc 2) s)) c
  have within : program.Within w :=
    ⟨⟨within_times (by omega) _, within_times (by omega) _, within_times h2 _⟩, hw.2⟩
  have card : Fintype.card (compile w program).State + 2 ≤ n + 1 := by
    simp only [program, card_seq, card_times]
    change 2 * C * C + 1 + (q * C + 1 + (s * C + 1)) + F + 2 ≤ n + 1
    nlinarith
  obtain ⟨a, first⟩ := ((does_times_inc (oracle := O) (r := fun _ => 0) 0 (2 * C)).seq <|
    (does_times_inc 1 q).seq <| (does_times_inc 2 s).of_eq (r' := input (2 * C) q s) rfl <| by
      funext z; rcases z with _ | _ | _ | z <;> simp [input]) 0
  have := lt_longest within (.seq first run) card
  omega

/-! ### Registers and small programs -/

/-- The registers from 3 on have the values in the list l, and the first three stay as in r. -/
def regs (r : ℕ → ℕ) (l : List ℕ) (z : ℕ) : ℕ := if z < 3 then r z else l.getD (z - 3) 0

variable {O O' : Oracle} {r : ℕ → ℕ}

theorem update_regs {l : List ℕ} {i : ℕ} (hi : i < l.length) (v : ℕ) :
    Function.update (regs r l) (i + 3) v = regs r (l.set i v) := by
  funext z
  simp only [regs, Function.update_apply, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> first | omega | rfl

theorem regs_high {l : List ℕ} (hl : l.length = 9) (z : ℕ) (hz : z ≥ 12) : regs r l z = 0 := by
  rw [regs, ite_eq_right (by omega), List.getD_eq_default _ _ (by omega)]

/-- The program c gets from one store to another. -/
def Goes (O : Oracle) (c : Cmd) (s s' : Store) : Prop := ∃ t, Exec O c t s s'

theorem Goes.seq {c d : Cmd} {s₁ s₂ s₃ : Store} : Goes O c s₁ s₂ → Goes O d s₂ s₃ →
    Goes O (.seq c d) s₁ s₃ := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, .seq h h'⟩

/-- A program that changes one register changes one entry of the list. -/
theorem goes_of_does {c : Cmd} {l l' : List ℕ} {i v : ℕ}
    (h : Does O c (regs r l) (Function.update (regs r l) (i + 3) v)) (hi : i < l.length)
    (hl : l.set i v = l') (x : ℕ) : Goes O c (regs r l, x) (regs r l', x) := by
  rw [← hl, ← update_regs hi]
  exact h x

/-- A program for a primitive recursive function of three registers. -/
theorem exists_program {f : ℕ → ℕ → ℕ → ℕ} (hf : Primrec fun x : ℕ × ℕ × ℕ => f x.1 x.2.1 x.2.2)
    {i j k o : ℕ} (hi : i < 12) (hj : j < 12) (hk : k < 12) (ho : o < 12) (hio : i ≠ o)
    (hjo : j ≠ o) (hko : k ≠ o) : ∃ c : Cmd, ∀ (O : Oracle) (r : ℕ → ℕ), (∀ z ≥ 12, r z = 0) →
      Does O c r (Function.update r o (r o + f (r i) (r j) (r k))) := by
  have get (i : Fin 3) : Primrec fun v : List.Vector ℕ 3 => v.get i :=
    Primrec.vector_get.comp .id (.const i)
  obtain ⟨c, hc⟩ := programmed_of_primrec' (Nat.Primrec'.of_prim (n := 3)
    (f := fun v => f (v.get 0) (v.get 1) (v.get 2))
    (hf.comp (Primrec.pair (get 0) (Primrec.pair (get 1) (get 2))))) ![i, j, k] o 12
    (by simp [Fin.forall_fin_succ, hi, hj, hk]) ho (by simp [Fin.forall_fin_succ, hio, hjo, hko])
  exact ⟨c, fun O r hr => (hc O r hr).of_eq rfl (by simp)⟩

/-! ### The program

Register 3 counts the codes that are left and register 4 holds the current code. Register 5 holds the
total time. Register 6 holds a configuration, register 7 is one while it runs, register 8 receives
an answer and register 9 the next configuration. Register 11 holds the question of the machine, and
register 10 says by how much to raise it. -/

/-- The programs for the primitive recursive parts. -/
structure Parts (O O' : Oracle) where
  limit : Cmd
  toHalt : Cmd
  toStep : Cmd
  start : Cmd
  next : Cmd
  flag : Cmd
  limit_does : ∀ r : ℕ → ℕ, (∀ z ≥ 12, r z = 0) →
    Does O' limit r (Function.update r 3 (r 3 + codeBound (r 0 * r 1 + r 2)))
  toHalt_does : ∀ r : ℕ → ℕ, (∀ z ≥ 12, r z = 0) → ∃ d, O' (r 11 + d) = jump O (r 4) ∧
    Does O' toHalt r (Function.update r 10 (r 10 + d))
  toStep_does : ∀ r : ℕ → ℕ, (∀ z ≥ 12, r z = 0) → ∃ d, O' (r 11 + d) = O (question (r 6)) ∧
    Does O' toStep r (Function.update r 10 (r 10 + d))
  start_does : ∀ r : ℕ → ℕ, (∀ z ≥ 12, r z = 0) →
    Does O' start r (Function.update r 6 (r 6 + numberAt O 0 0))
  next_does : ∀ r : ℕ → ℕ, (∀ z ≥ 12, r z = 0) →
    Does O' next r (Function.update r 9 (r 9 + stepWith (r 4) (r 8) (r 6)))
  flag_does : ∀ r : ℕ → ℕ, (∀ z ≥ 12, r z = 0) →
    Does O' flag r (Function.update r 7 (r 7 + running (r 6)))

theorem exists_parts (weak : Reduces O O') (halting : Reduces (jump O) O') :
    Nonempty (Parts O O') := by
  obtain ⟨g, hg, hg'⟩ := halting
  obtain ⟨h, hh, hh'⟩ := weak
  have x : Primrec fun y : ℕ × ℕ × ℕ => y.1 := .fst
  have y : Primrec fun y : ℕ × ℕ × ℕ => y.2.1 := Primrec.fst.comp .snd
  have z : Primrec fun y : ℕ × ℕ × ℕ => y.2.2 := Primrec.snd.comp .snd
  obtain ⟨limit, h₁⟩ := exists_program (f := fun x y z => codeBound (x * y + z)) (i := 0) (j := 1)
    (k := 2) (o := 3) (primrec_codeBound.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp x y) z))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨toHalt, h₂⟩ := exists_program (f := fun x y _ => g x y - x) (i := 11) (j := 4) (k := 4)
    (o := 10) (Primrec.nat_sub.comp (hg.comp x y) x)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨toStep, h₃⟩ := exists_program (f := fun x y _ => h x (question y) - x) (i := 11) (j := 6)
    (k := 6) (o := 10) (Primrec.nat_sub.comp (hh.comp x (primrec_question.comp y)) x)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨start, h₄⟩ := exists_program (f := fun _ _ _ => numberAt O 0 0) (i := 0) (j := 0) (k := 0)
    (o := 6) (.const _)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨next, h₅⟩ := exists_program (f := stepWith) (i := 4) (j := 8) (k := 6) (o := 9)
    primrec_stepWith
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨flag, h₆⟩ := exists_program (f := fun x _ _ => running x) (i := 6) (j := 6) (k := 6)
    (o := 7) (primrec_running.comp x)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨limit, toHalt, toStep, start, next, flag, h₁ O',
    fun r hr => ⟨_, by rw [Nat.add_sub_cancel' (hg' _ _).1, (hg' _ _).2], h₂ O' r hr⟩,
    fun r hr => ⟨_, by rw [Nat.add_sub_cancel' (hh' _ _).1, (hh' _ _).2], h₃ O' r hr⟩,
    h₄ O', h₅ O', h₆ O'⟩

/-- Raise the question by the number in register 10. -/
def raise : Cmd := .loop 10 (.seq .tick (.inc 11))

variable (p : Parts O O')

/-- One step of the coded machine. -/
def Parts.round : Cmd :=
  .seq p.toStep <| .seq raise <| .seq (.ask (.inc 8)) <| .seq p.next <| .seq (clear 8) <|
    .seq (clear 6) <| .seq (add 9 6 12) <| .seq (clear 9) <| .seq (.inc 5) p.flag

/-- Run the coded machine until it halts, and add its time to register 5. -/
def Parts.clock : Cmd := .seq p.start <| .seq p.flag <| .seq (.loop 7 p.round) (clear 6)

/-- Go through the codes. -/
def Parts.survey : Cmd :=
  .loop 3 <| .seq p.toHalt <| .seq raise <| .seq (.ask p.clock) (.inc 4)

theorem raise_goes (a b c d e f g k x : ℕ) : Goes O' raise
    (regs r [a, b, c, d, e, f, g, k, x], x) (regs r [a, b, c, d, e, f, g, 0, x + k], x + k) := by
  induction k generalizing x with
  | zero => exact ⟨0, .done rfl⟩
  | succ k ih =>
    obtain ⟨t, h⟩ := ih (x + 1)
    rw [show x + 1 + k = x + (k + 1) by omega] at h
    have lower : Function.update (regs r [a, b, c, d, e, f, g, k + 1, x]) 10 k =
        regs r [a, b, c, d, e, f, g, k, x] := update_regs (i := 7) (by simp) k
    have more : Function.update (regs r [a, b, c, d, e, f, g, k, x]) 11 (x + 1) =
        regs r [a, b, c, d, e, f, g, k, x + 1] := update_regs (i := 8) (by simp) (x + 1)
    refine ⟨_, .loop (t := 0 + 1) (k := k) rfl ?_ h⟩
    rw [lower, ← more]
    exact .seq (.tick _ _) (.inc 11 _ _)

theorem round_goes (a code total c x : ℕ) : ∃ x', Goes O' p.round
    (regs r [a, code, total, c, 0, 0, 0, 0, x], x)
    (regs r [a, code, total + 1, stepWith code (O (question c)).toNat c,
      running (stepWith code (O (question c)).toNat c), 0, 0, 0, x'], x') := by
  obtain ⟨d, answer, ask⟩ := p.toStep_does (regs r [a, code, total, c, 0, 0, 0, 0, x])
    (regs_high rfl)
  have answer : O' (x + d) = O (question c) := answer
  have asked : Goes O' (.ask (.inc 8)) (regs r [a, code, total, c, 0, 0, 0, 0, x + d], x + d)
      (regs r [a, code, total, c, 0, (O (question c)).toNat, 0, 0, x + d], x + d) := by
    rw [← answer]
    cases h : O' (x + d) with
    | false => exact ⟨0, .no h⟩
    | true =>
      have say : Goes O' (.inc 8) (regs r [a, code, total, c, 0, 0, 0, 0, x + d], x + d)
          (regs r [a, code, total, c, 0, 1, 0, 0, x + d], x + d) :=
        goes_of_does (i := 5) (does_inc 8) (by simp) rfl _
      exact say.imp fun _ => .yes h
  generalize (O (question c)).toNat = b at *
  generalize hs : stepWith code b c = c'
  exact ⟨x + d, .seq (goes_of_does (i := 7) (l' := [a, code, total, c, 0, 0, 0, d, x]) ask
      (by simp) (by simp [regs]) x) <|
    .seq (raise_goes _ _ _ _ _ _ _ d x) <| .seq asked <|
    .seq (goes_of_does (i := 6) (p.next_does _ (regs_high rfl)) (by simp) rfl _) <|
    .seq (goes_of_does (i := 5) (does_clear 8) (by simp) rfl _) <|
    .seq (goes_of_does (i := 3) (does_clear 6) (by simp) rfl _) <|
    .seq (goes_of_does (i := 3) (does_add (by decide) (by decide) (by decide)
      (regs_high rfl _ le_rfl)) (by simp) rfl _) <|
    .seq (goes_of_does (i := 6) (does_clear 9) (by simp) rfl _) <|
    .seq (goes_of_does (i := 2) (does_inc 5) (by simp) rfl _) <|
    goes_of_does (i := 4) (p.flag_does _ (regs_high rfl)) (by simp) (by simp [regs, hs]) _⟩

/-- The state of the coded machine after t steps on the blank tape. -/
def stateAt (O : Oracle) (code t : ℕ) : Option (Fin (code.unpair.1 + 1)) :=
  (run O (decodeTable (code.unpair.1 + 1) code.unpair.2) 0 t).state

theorem clock_goes (a code total x : ℕ) {T : ℕ} (halt : stateAt O code T = none)
    (first : ∀ t < T, stateAt O code t ≠ none) : ∃ x', Goes O' p.clock
      (regs r [a, code, total, 0, 0, 0, 0, 0, x], x)
      (regs r [a, code, total + T, 0, 0, 0, 0, 0, x'], x') := by
  have wait (d : ℕ) : ∀ t total x, t + d = T → ∃ x', Goes O' (.loop 7 p.round)
      (regs r [a, code, total, numberAt O code t, running (numberAt O code t), 0, 0, 0, x], x)
      (regs r [a, code, total + d, numberAt O code T, 0, 0, 0, 0, x'], x') := by
    induction d with
    | zero =>
      rintro t total x rfl
      have : running (numberAt O code t) = 0 := by rw [running_numberAt]; exact ite_eq_left halt
      exact ⟨x, 0, by rw [this]; exact .done rfl⟩
    | succ d ih =>
      intro t total x ht
      have on : running (numberAt O code t) = 1 := by
        rw [running_numberAt]; exact ite_eq_right (first t (by omega))
      obtain ⟨x₁, u, step⟩ := round_goes (r := r) p a code total (numberAt O code t) x
      rw [← numberAt_succ] at step
      obtain ⟨x₂, v, rest⟩ := ih (t + 1) (total + 1) x₁ (by omega)
      rw [show total + 1 + d = total + (d + 1) by omega] at rest
      have lower : Function.update
          (regs r [a, code, total, numberAt O code t, 1, 0, 0, 0, x]) 7 0 =
          regs r [a, code, total, numberAt O code t, 0, 0, 0, 0, x] := update_regs (i := 4) (by simp) 0
      rw [← lower] at step
      exact ⟨x₂, _, by rw [on]; exact .loop (k := 0) rfl step rest⟩
  obtain ⟨x', loop⟩ := wait T 0 total x (Nat.zero_add _)
  refine ⟨x', ?_⟩
  exact (goes_of_does (i := 3) (p.start_does _ (regs_high rfl)) (by simp)
      (l' := [a, code, total, numberAt O code 0, 0, 0, 0, 0, x]) (by simp [regs, numberAt_zero]) x).seq <|
    (goes_of_does (i := 4) (p.flag_does _ (regs_high rfl)) (by simp) (by simp [regs]) x).seq <|
    loop.seq (goes_of_does (i := 3) (does_clear 6) (by simp) rfl x')

/-- In the end, the total time is at least the time of every coded machine that halts. -/
theorem survey_goes (k code total x : ℕ) : ∃ total' x', Goes O' p.survey
    (regs r [k, code, total, 0, 0, 0, 0, 0, x], x)
    (regs r [0, code + k, total', 0, 0, 0, 0, 0, x'], x') ∧ total ≤ total' ∧
      ∀ c, code ≤ c → c < code + k → ∀ T, stateAt O c T = none →
        (∀ t < T, stateAt O c t ≠ none) → T ≤ total' := by
  classical
  induction k generalizing code total x with
  | zero => exact ⟨total, x, ⟨0, .done rfl⟩, le_rfl, by omega⟩
  | succ k ih =>
    obtain ⟨d, answer, ask⟩ := p.toHalt_does (regs r [k, code, total, 0, 0, 0, 0, 0, x])
      (regs_high rfl)
    have answer : O' (x + d) = jump O code := answer
    -- The question about the current code, with the new total time.
    obtain ⟨total₁, x₁, ⟨u, one⟩, grow, enough⟩ : ∃ total₁ x₁, Goes O' (.ask p.clock)
        (regs r [k, code, total, 0, 0, 0, 0, 0, x + d], x + d)
        (regs r [k, code, total₁, 0, 0, 0, 0, 0, x₁], x₁) ∧ total ≤ total₁ ∧
          ∀ T, stateAt O code T = none → (∀ t < T, stateAt O code t ≠ none) → T ≤ total₁ := by
      by_cases halts : ∃ t, stateAt O code t = none
      · obtain ⟨x₁, t, run⟩ := clock_goes (r := r) p k code total (x + d) (Nat.find_spec halts)
          fun t ht => Nat.find_min halts ht
        have yes : O' (x + d) = true := answer.trans (decide_eq_true halts)
        refine ⟨_, x₁, ⟨t, .yes yes run⟩, Nat.le_add_right _ _, fun T hT hT' => ?_⟩
        have : T ≤ Nat.find halts := not_lt.mp fun h => hT' _ h (Nat.find_spec halts)
        omega
      · have no : O' (x + d) = false := answer.trans (decide_eq_false halts)
        exact ⟨total, x + d, ⟨0, .no no⟩, le_rfl, fun T hT => absurd ⟨T, hT⟩ halts⟩
    obtain ⟨total₂, x₂, ⟨v, later⟩, grow', enough'⟩ := ih (code + 1) total₁ x₁
    rw [show code + 1 + k = code + (k + 1) by omega] at later enough'
    have next : Goes O' (.inc 4) (regs r [k, code, total₁, 0, 0, 0, 0, 0, x₁], x₁)
        (regs r [k, code + 1, total₁, 0, 0, 0, 0, 0, x₁], x₁) :=
      goes_of_does (i := 1) (does_inc 4) (by simp) rfl x₁
    obtain ⟨t, body⟩ := (goes_of_does (i := 7) (l' := [k, code, total, 0, 0, 0, 0, d, x]) ask
      (by simp) (by simp [regs]) x).seq <|
        (raise_goes _ _ _ _ _ _ _ d x).seq <| Goes.seq ⟨u, one⟩ next
    have lower : Function.update (regs r [k + 1, code, total, 0, 0, 0, 0, 0, x]) 3 k =
        regs r [k, code, total, 0, 0, 0, 0, 0, x] := update_regs (i := 0) (by simp) k
    refine ⟨total₂, x₂, ⟨_, .loop (k := k) rfl (lower ▸ body) later⟩, grow.trans grow',
      fun c hc hk T hT hT' => ?_⟩
    rcases hc.eq_or_lt with rfl | hc
    · exact (enough T hT hT').trans grow'
    · exact enough' c hc hk T hT hT'

/-- If O' answers the questions to O and the halting questions about machines with the oracle O,
then the Busy Beaver time with O' is eventually larger than the one with O. -/
theorem exists_forall_longest_lt (weak : Reduces O O') (halting : Reduces (jump O) O') :
    ∃ N, ∀ n ≥ N, longest O (n + 1) < longest O' (n + 1) := by
  classical
  obtain ⟨p⟩ := exists_parts weak halting
  obtain ⟨K, N, hN⟩ := exists_input (.seq p.limit p.survey)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, s, sum, wins⟩ := hN n hn
  have start : input K q s = regs (input K q s) [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    funext z
    rcases z with _ | _ | _ | z
    · rfl
    · rfl
    · rfl
    · rw [regs, ite_eq_right (by omega), Nat.add_sub_cancel (n := z) (m := 3)]
      rcases Nat.lt_or_ge z 9 with h | h
      · have : [0, 0, 0, 0, 0, 0, 0, 0, 0].getD z 0 = 0 := by decide +revert
        rw [this]; simp [input]
      · rw [List.getD_eq_default _ _ (by simpa using h)]; simp [input]
  have limit := goes_of_does (i := 0) (l' := [codeBound (n + 1), 0, 0, 0, 0, 0, 0, 0, 0])
    (p.limit_does (regs (input K q s) [0, 0, 0, 0, 0, 0, 0, 0, 0]) (regs_high rfl)) (by simp)
    (by rw [← sum]; simp [regs, input]) 0
  obtain ⟨total, x, ⟨t, run⟩, -, enough⟩ := survey_goes (r := input K q s) p (codeBound (n + 1)) 0 0 0
  rw [← start] at limit
  obtain ⟨u, first⟩ := limit
  have more := wins O' _ _ (.seq first run)
  have gain : total ≤ 0 + t := le_add_of_exec run 5
  refine lt_of_le_of_lt (Finset.sup_le fun M _ => ?_) (show t < _ by omega)
  rw [steps]
  split_ifs with halts
  · have same (t : ℕ) : stateAt O (Nat.pair n (encodeTable M)) t = none ↔
        (OracleBeaver.run O M 0 t).state = none := by
      have (y : ℕ × ℕ) (hy : y = (n, encodeTable M)) :
          (OracleBeaver.run O (decodeTable (y.1 + 1) y.2) 0 t).state = none ↔
            (OracleBeaver.run O M 0 t).state = none := by
        subst hy; rw [decode_encode_table]
      exact this _ (Nat.unpair_pair _ _)
    have := enough _ (Nat.zero_le _) (by simpa using code_lt_codeBound M) (Nat.find halts)
      ((same _).mpr (Nat.find_spec halts)) fun t ht => mt (same t).mp (Nat.find_min halts ht)
    omega
  · exact Nat.zero_le _

end Googology.OracleSurvey
