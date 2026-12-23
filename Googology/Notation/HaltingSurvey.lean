import Googology.Notation.CodedMachine
import Googology.Notation.CounterFunctions
import Mathlib.Data.Fin.VecNotation

/-!
# With a halting oracle, a small machine outlasts all ordinary machines of its size

The machine asks the halting oracle about all numbers below a bound in turn. The bound is so large
that the codes of all ordinary machines with n states are below it. Whenever the answer is yes, the
machine runs the coded machine until it halts and adds the number of steps to a register. In the end
that register is at least as large as the longest running time of an ordinary machine with n states,
and every unit in it took one step.

Apart from its input n the program is always the same. The input is written as n = K·q + r with a
constant K that is larger than the number of states for one increment, so the input costs only a
fraction of n states.
-/

namespace Googology.HaltingSurvey

open OracleBeaver OracleProgram CounterFunctions CodedMachine

/-! ### Facts about programs -/

theorem Cmd.Within.mono {v w : ℕ} (h : v ≤ w) {c : Cmd} (hc : c.Within v) : c.Within w := by
  induction c with
  | skip | tick => trivial
  | inc j => exact lt_of_lt_of_le hc h
  | seq c d ihc ihd => exact ⟨ihc hc.1, ihd hc.2⟩
  | loop j c ih => exact ⟨hc.1.trans_le h, ih hc.2⟩
  | ask c ih => exact ih hc

theorem exists_within (c : Cmd) : ∃ w, c.Within w := by
  induction c with
  | skip | tick => exact ⟨0, trivial⟩
  | inc j => exact ⟨j + 1, j.lt_succ_self⟩
  | seq c d ihc ihd =>
    obtain ⟨v, hv⟩ := ihc
    obtain ⟨w, hw⟩ := ihd
    exact ⟨max v w, Cmd.Within.mono (le_max_left _ _) hv, Cmd.Within.mono (le_max_right _ _) hw⟩
  | loop j c ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨max (j + 1) w, Nat.lt_of_lt_of_le j.lt_succ_self (le_max_left _ _),
      Cmd.Within.mono (le_max_right _ _) hw⟩
  | ask c ih => exact ih

/-- A register gains no more than the number of increments. -/
theorem le_add_of_exec {oracle : Oracle} {c : Cmd} {t : ℕ} {s s' : Store}
    (h : Exec oracle c t s s') (j : ℕ) : s'.1 j ≤ s.1 j + t := by
  induction h with
  | skip | done | tick | no => simp
  | inc i r x => dsimp only; rw [Function.update_apply]; split_ifs with h <;> simp [h]
  | seq _ _ ih ih' => omega
  | @loop i c k r x t u s₂ s₃ hk _ _ ih ih' =>
    dsimp only at ih ⊢
    rw [Function.update_apply] at ih
    split_ifs at ih with h
    · subst h; omega
    · omega
  | yes _ _ ih => exact ih

/-- Repeat a command n times. -/
def times (c : Cmd) : ℕ → Cmd
  | 0 => .skip
  | n + 1 => .seq (times c n) c

theorem does_times_inc {oracle : Oracle} {r : ℕ → ℕ} (j n : ℕ) :
    Does oracle (times (.inc j) n) r (Function.update r j (r j + n)) := by
  induction n with
  | zero => exact does_skip.of_eq rfl (by simp)
  | succ n ih => exact (ih.seq (does_inc j)).of_eq rfl (by simp [Nat.add_assoc])

theorem within_times {w j : ℕ} (hj : j < w) (n : ℕ) : (times (.inc j) n).Within w := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, hj⟩

theorem card_seq (w : ℕ) (c d : Cmd) : Fintype.card (compile w (.seq c d)).State =
    Fintype.card (compile w c).State + Fintype.card (compile w d).State := Fintype.card_sum

theorem card_times (w j n : ℕ) :
    Fintype.card (compile w (times (.inc j) n)).State = n * Fintype.card (IncState w) + 1 := by
  induction n with
  | zero => simp [times, compile]
  | succ n ih =>
    rw [times, card_seq, ih, show Fintype.card (compile w (.inc j)).State =
      Fintype.card (IncState w) from rfl]
    ring

/-! ### The program -/

/-- The programs for the two primitive recursive parts. Registers 0, 1 and 2 hold K, q and r, and
the bound goes to register 3. Registers 4 and 6 hold a code and a time, and register 7 receives one
as long as the coded machine has not halted. -/
theorem exists_parts : ∃ limit test : Cmd, ∀ (oracle : Oracle) (r : ℕ → ℕ), (∀ z ≥ 8, r z = 0) →
    Does oracle limit r (Function.update r 3 (r 3 + bound (r 0 * r 1 + r 2))) ∧
      ∃ v, Does oracle test r (Function.update r 7 (r 7 + v)) ∧ v ≤ 1 ∧
        (v = 0 ↔ Halted (r 4) (r 6)) := by
  classical
  obtain ⟨limit, hl⟩ := programmed_of_primrec' (Nat.Primrec'.of_prim (n := 3)
    (f := fun v => bound (v.get 0 * v.get 1 + v.get 2))
    (primrec_bound.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.vector_get.comp .id (.const 0)) (Primrec.vector_get.comp .id (.const 1)))
      (Primrec.vector_get.comp .id (.const 2))))) ![0, 1, 2] 3 8 (by decide) (by decide) (by decide)
  obtain ⟨test, ht⟩ := programmed_of_primrec' (Nat.Primrec'.of_prim (n := 2)
    (f := fun v => if Halted (v.get 0) (v.get 1) then 0 else 1)
    (Primrec.ite (primrecRel_halted.comp (Primrec.vector_get.comp .id (.const 0))
      (Primrec.vector_get.comp .id (.const 1))) (.const 0) (.const 1))) ![4, 6] 7 8
      (by decide) (by decide) (by decide)
  refine ⟨limit, test, fun oracle r hr => ⟨(hl oracle r hr).of_eq rfl ?_, _, ht oracle r hr, ?_, ?_⟩⟩
  · simp
  · dsimp only; split_ifs <;> simp
  · simp

/-- Run the machine with the code in register 4 until it halts, and add the time to register 5. -/
def clock (test : Cmd) : Cmd :=
  .seq test <| .seq (.loop 7 (.seq (.inc 6) test)) (.loop 6 (.inc 5))

/-- Ask about the codes one after the other, as often as register 3 says. -/
def survey (test : Cmd) : Cmd := .loop 3 (.seq (.ask (clock test)) (.seq .tick (.inc 4)))

section Correct

variable {oracle : Oracle} {test : Cmd}

/-- The registers of the survey, with a countdown, a code and the total time. -/
def regs (r : ℕ → ℕ) (k code total : ℕ) (z : ℕ) : ℕ :=
  if z = 3 then k else if z = 4 then code else if z = 5 then total else if z < 3 then r z else 0

theorem clock_does (ht : ∀ r : ℕ → ℕ, (∀ z ≥ 8, r z = 0) →
      ∃ v, Does oracle test r (Function.update r 7 (r 7 + v)) ∧ v ≤ 1 ∧ (v = 0 ↔ Halted (r 4) (r 6)))
    (r : ℕ → ℕ) (k code total : ℕ) {T : ℕ} (halt : Halted code T) (first : ∀ t < T, ¬ Halted code t) :
    Does oracle (clock test) (regs r k code total) (regs r k code (total + T)) := by
  -- The registers at time t, before and after the test.
  let S (t v z : ℕ) : ℕ := if z = 6 then t else if z = 7 then v else regs r k code total z
  have look (t : ℕ) (hT : t ≤ T) : Does oracle test (S t 0) (S t (if t < T then 1 else 0)) := by
    obtain ⟨v, hv, small, zero⟩ := ht (S t 0) fun z hz => by simp only [S, regs]; grind
    have code_eq : S t 0 4 = code := rfl
    have time_eq : S t 0 6 = t := rfl
    rw [code_eq, time_eq] at zero
    have : v = if t < T then 1 else 0 := by
      split_ifs with h
      · have := mt zero.mp (first t h); omega
      · exact zero.mpr ((show t = T by omega) ▸ halt)
    exact hv.of_eq rfl (by subst this; grind)
  have wait (d t : ℕ) (hd : t + d = T) :
      Does oracle (.loop 7 (.seq (.inc 6) test)) (S t (if t < T then 1 else 0)) (S T 0) := by
    induction d generalizing t with
    | zero =>
      obtain rfl : t = T := hd
      exact fun x => ⟨0, by rw [ite_eq_right (lt_irrefl _)]; exact .done rfl⟩
    | succ d ih =>
      intro x
      have next : Does oracle (.seq (.inc 6) test) (Function.update (S t (if t < T then 1 else 0)) 7 0)
          (S (t + 1) (if t + 1 < T then 1 else 0)) :=
        ((does_inc 6).of_eq rfl (by grind)).seq (look (t + 1) (by omega))
      obtain ⟨a, ha⟩ := next x
      obtain ⟨b, hb⟩ := ih (t + 1) (by omega) x
      exact ⟨_, .loop (k := 0) (by simp [S, show t < T by omega]) ha hb⟩
  have pour := does_loop (oracle := oracle) (j := 6) (c := .inc 5)
    (fun i => Function.update (S i 0) 5 (total + (T - i))) T (by simp [S]) fun i hi =>
      (does_inc 5).of_eq rfl (by grind)
  have enter : regs r k code total = S 0 0 := funext fun z => by
    simp only [S, regs]; split_ifs <;> omega
  have leave : regs r k code (total + T) = Function.update (S 0 0) 5 (total + T) :=
    funext fun z => by simp only [S, regs, Function.update_apply]; split_ifs <;> omega
  have full : S T 0 = Function.update (S T 0) 5 (total + (T - T)) := funext fun z => by
    simp only [S, regs, Function.update_apply]; split_ifs <;> omega
  exact ((look 0 T.zero_le).of_eq enter rfl).seq
    ((wait T 0 (Nat.zero_add _)).seq (pour.of_eq full leave))

/-- The total time is at least the halting time of every code that the survey asks about, if the
oracle says yes only for codes of machines that halt. -/
theorem survey_exec (ht : ∀ r : ℕ → ℕ, (∀ z ≥ 8, r z = 0) →
      ∃ v, Does oracle test r (Function.update r 7 (r 7 + v)) ∧ v ≤ 1 ∧ (v = 0 ↔ Halted (r 4) (r 6)))
    (sound : ∀ code, oracle code = true → ∃ t, Halted code t) (r : ℕ → ℕ) (k x total : ℕ) :
    ∃ t total', Exec oracle (survey test) t (regs r k x total, x) (regs r 0 (x + k) total', x + k) ∧
      total ≤ total' ∧ ∀ code, x ≤ code → code < x + k → oracle code = true →
        ∀ T, (∀ t < T, ¬ Halted code t) → T ≤ total' := by
  classical
  induction k generalizing x total with
  | zero => exact ⟨0, total, .done rfl, le_rfl, by omega⟩
  | succ k ih =>
    have lower : Function.update (regs r (k + 1) x total) 3 k = regs r k x total := funext fun z => by
      simp only [regs, Function.update_apply]; split_ifs <;> rfl
    have raise (total' : ℕ) : Exec oracle (.seq .tick (.inc 4)) (0 + 1) (regs r k x total', x)
        (regs r k (x + 1) total', x + 1) := by
      have : regs r k (x + 1) total' = Function.update (regs r k x total') 4 (x + 1) :=
        funext fun z => by simp only [regs, Function.update_apply]; split_ifs <;> omega
      rw [this]
      exact .seq (.tick _ _) (.inc 4 _ _)
    -- The question about x, with the new total time.
    obtain ⟨a, total₁, one, grow, enough⟩ : ∃ a total₁,
        Exec oracle (.ask (clock test)) a (regs r k x total, x) (regs r k x total₁, x) ∧
          total ≤ total₁ ∧ (oracle x = true → ∀ T, (∀ t < T, ¬ Halted x t) → T ≤ total₁) := by
      cases hx : oracle x with
      | false => exact ⟨0, total, .no hx, le_rfl, nofun⟩
      | true =>
        have halts := sound x hx
        obtain ⟨a, ha⟩ := clock_does ht r k x total (Nat.find_spec halts)
          (fun t ht => Nat.find_min halts ht) x
        refine ⟨a, _, .yes hx ha, Nat.le_add_right _ _, fun _ T hT => ?_⟩
        have : T ≤ Nat.find halts := not_lt.mp fun h => hT _ h (Nat.find_spec halts)
        omega
    obtain ⟨b, total₂, later, grow', enough'⟩ := ih (x + 1) total₁
    rw [show x + 1 + k = x + (k + 1) by omega] at later enough'
    have body : Exec oracle (.seq (.ask (clock test)) (.seq .tick (.inc 4))) (a + (0 + 1))
        (Function.update (regs r (k + 1) x total) 3 k, x) (regs r k (x + 1) total₁, x + 1) :=
      lower ▸ .seq one (raise total₁)
    refine ⟨_, total₂, .loop (k := k) rfl body later,
      grow.trans grow', fun code hx hk yes T hT => ?_⟩
    rcases hx.eq_or_lt with rfl | hx
    · exact (enough yes T hT).trans grow'
    · exact enough' code hx hk yes T hT

end Correct

/-- For large n, an oracle machine with n + 1 states runs longer than every ordinary machine with
n + 1 states that halts. -/
theorem exists_forall_lt_longest : ∃ N, ∀ n ≥ N, ∀ M : Beaver.Machine (n + 1), ∀ T,
    (Beaver.run M 0 T).state = none → (∀ t < T, (Beaver.run M 0 t).state ≠ none) →
      T < longest (jump fun _ => false) (n + 1) := by
  obtain ⟨limit, test, parts⟩ := exists_parts
  obtain ⟨w, hw⟩ := exists_within (.seq (.inc 2) (.seq limit (survey test)))
  have h2 : 2 < w := hw.1
  let C := Fintype.card (IncState w)
  have hC : 0 < C := Fintype.card_pos_iff.mpr ⟨.seek 0⟩
  let F := Fintype.card (compile w limit).State + Fintype.card (compile w (survey test)).State
  refine ⟨2 * C * (4 * C + F + 6), fun n hn M T last before => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, (n + 1) / (2 * C) = q := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, (n + 1) % (2 * C) = s := ⟨_, rfl⟩
  have sum : 2 * C * q + s = n + 1 := hq ▸ hs ▸ Nat.div_add_mod _ _
  have small : s < 2 * C := hs ▸ Nat.mod_lt _ (by omega)
  have large : 4 * C + F + 6 ≤ q := hq ▸ (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  let program : Cmd := .seq
    (.seq (times (.inc 0) (2 * C)) <| .seq (times (.inc 1) q) (times (.inc 2) s))
    (.seq limit (survey test))
  have within : program.Within w :=
    ⟨⟨within_times (by omega) _, within_times (by omega) _, within_times h2 _⟩, hw.2⟩
  have card : Fintype.card (compile w program).State + 2 ≤ n + 1 := by
    simp only [program, card_seq, card_times]
    change 2 * C * C + 1 + (q * C + 1 + (s * C + 1)) + F + 2 ≤ n + 1
    nlinarith
  -- The registers after the input and the bound have been written.
  let input (z : ℕ) : ℕ := if z = 0 then 2 * C else if z = 1 then q else if z = 2 then s else 0
  let oracle : Oracle := jump fun _ => false
  have write := (does_times_inc (oracle := oracle) (r := fun _ => 0) 0 (2 * C)).seq <|
    (does_times_inc 1 q).seq <| (does_times_inc 2 s).of_eq (r' := input) rfl <| by
      funext z; rcases z with _ | _ | _ | z <;> simp [input]
  have limit_does : Does oracle limit input (regs input (bound (n + 1)) 0 0) := by
    have high (z : ℕ) (hz : z ≥ 8) : input z = 0 := by
      simp only [input]; split_ifs <;> omega
    refine (parts oracle input high).1.of_eq rfl (funext fun z => ?_)
    rw [show input 0 * input 1 + input 2 = n + 1 from sum, show input 3 = 0 from rfl]
    simp only [regs, input, Function.update_apply]; split_ifs <;> omega
  have halted (code : ℕ) (h : oracle code = true) : ∃ t, Halted code t := by
    have : codeHalts (fun _ => false) code := by simpa [oracle, jump] using h
    obtain ⟨t, ht⟩ := this
    exact ⟨t, (halted_iff code t).mpr ht⟩
  obtain ⟨t, total, ask, -, enough⟩ := survey_exec (oracle := oracle) (test := test)
    (fun r hr => (parts oracle r hr).2) halted input (bound (n + 1)) 0 0
  have code (t : ℕ) : Halted (Nat.pair n (encodeTable (lift M))) t ↔ (Beaver.run M 0 t).state = none := by
    have (p : ℕ × ℕ) (hp : p = (n, encodeTable (lift M))) :
        (run (fun _ => false) (decodeTable (p.1 + 1) p.2) 0 t).state = none ↔
          (Beaver.run M 0 t).state = none := by
      subst hp; rw [decode_encode_table, run_lift]
    exact (halted_iff _ _).trans (this _ (Nat.unpair_pair _ _))
  have hT : T ≤ total := by
    refine enough (Nat.pair n (encodeTable (lift M))) (Nat.zero_le _)
      (by simpa using code_lt_bound M) ?_ T fun t ht => mt (code t).mp (before t ht)
    exact (jump_encode _ _).mpr ⟨T, by rw [run_lift]; exact last⟩
  have gain := le_add_of_exec ask 5
  have gain : total ≤ 0 + t := gain
  obtain ⟨a, first⟩ := write 0
  obtain ⟨b, second⟩ := limit_does 0
  have : a + (b + t) < longest (jump fun _ => false) (n + 1) :=
    lt_longest within (.seq first (.seq second ask)) card
  omega

end Googology.HaltingSurvey
