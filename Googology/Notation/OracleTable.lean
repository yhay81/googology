import Googology.Notation.OracleMachine
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith

/-!
# Oracle machines with convenient states and tapes

A program for an oracle machine is easier to build when its states can have any type and its tape is
a function on the integers. Here such machines run, include each other as parts, and finally become
machines with numbered states and the two-list tapes of the definition.

The destination `none` means that a machine halts. When it is part of a larger machine, `none` can
stand for any state of that machine.
-/

namespace Googology.OracleTable

open OracleBeaver

variable {P Q : Type*}

/-- An action as in the definition of oracle machines, with any type of states. -/
abbrev Act (Q : Type*) := Sum (Bool × Bool × Option Q) (Option Q × Option Q)

abbrev Table (Q : Type*) := Q → Bool → Act Q

/-- The state, the position of the head and the tape. -/
abbrev Cfg (Q : Type*) := Option Q × ℤ × (ℤ → Bool)

/-- One step of a machine. A query is possible if the tape from the head rightwards is the binary
expansion of some x. -/
inductive Step (oracle : Oracle) (M : Table Q) : Cfg Q → Cfg Q → Prop
  | move {q h f mark rightward next} : M q (f h) = .inl (mark, rightward, next) →
      Step oracle M (some q, h, f)
        (next, if rightward then h + 1 else h - 1, Function.update f h mark)
  | query {q h f no yes} (x : ℕ) : M q (f h) = .inr (no, yes) → (∀ m : ℕ, x.testBit m = f (h + m)) →
      Step oracle M (some q, h, f) (if oracle x then yes else no, h, f)

/-- The machine gets from one configuration to another in exactly t steps. -/
inductive Runs (oracle : Oracle) (M : Table Q) : ℕ → Cfg Q → Cfg Q → Prop
  | refl (a) : Runs oracle M 0 a a
  | step {t a b c} : Step oracle M a b → Runs oracle M t b c → Runs oracle M (t + 1) a c

variable {oracle : Oracle} {M : Table Q}

theorem Runs.trans {s t : ℕ} {a b c : Cfg Q} (h : Runs oracle M s a b) (h' : Runs oracle M t b c) :
    Runs oracle M (s + t) a c := by
  induction h with
  | refl => simpa using h'
  | step first _ ih =>
    rw [Nat.add_right_comm]
    exact (ih h').step first

/-- A step that goes to h' and leaves the tape f'. -/
theorem Step.write {q : Q} {h h' : ℤ} {f f' : ℤ → Bool} {mark rightward : Bool} {next : Option Q}
    (e : M q (f h) = .inl (mark, rightward, next)) (goal : h' = if rightward then h + 1 else h - 1)
    (tape : Function.update f h mark = f') : Step oracle M (some q, h, f) (next, h', f') :=
  goal ▸ tape ▸ .move e

/-- A step that writes back what it reads. -/
theorem Step.pass {q : Q} {h h' : ℤ} {f : ℤ → Bool} {rightward : Bool} {next : Option Q}
    (e : M q (f h) = .inl (f h, rightward, next)) (goal : h' = if rightward then h + 1 else h - 1) :
    Step oracle M (some q, h, f) (next, h', f) :=
  .write e goal (Function.update_eq_self _ _)

/-- A query with the same destination for both answers changes only the state. -/
theorem Step.jump {q : Q} {h : ℤ} {f : ℤ → Bool} {o : Option Q} (x : ℕ)
    (e : M q (f h) = .inr (o, o)) (reads : ∀ m : ℕ, x.testBit m = f (h + m)) :
    Step oracle M (some q, h, f) (o, h, f) := by
  simpa using Step.query (oracle := oracle) x e reads

/-! ### Parts of machines -/

/-- Rename the states of an action, and replace halting by x. -/
def Act.map (e : Q → P) (x : Option P) : Act Q → Act P
  | .inl (mark, rightward, next) => .inl (mark, rightward, next.elim x (some ∘ e))
  | .inr (no, yes) => .inr (no.elim x (some ∘ e), yes.elim x (some ∘ e))

/-- A machine runs as before when it is part of another one. -/
theorem Runs.embed {N : Table P} {e : Q → P} {x : Option P}
    (he : ∀ q a, N (e q) a = (M q a).map e x) {t : ℕ} {o o' : Option Q} {T T' : ℤ × (ℤ → Bool)}
    (h : Runs oracle M t (o, T) (o', T')) :
    Runs oracle N t (o.elim x (some ∘ e), T) (o'.elim x (some ∘ e), T') := by
  generalize ha : (o, T) = a at h
  generalize hb : (o', T') = b at h
  induction h generalizing o T with
  | refl => cases ha; cases hb; exact .refl _
  | step first _ ih =>
    refine Runs.step ?_ (ih rfl hb)
    cases first with
    | move e' => cases ha; exact .move (by rw [he, e']; rfl)
    | @query q h f no yes n e' hn =>
      cases ha
      convert Step.query (oracle := oracle) (M := N) (q := e q) n (by rw [he, e']; rfl) hn using 2
      · rfl
      · change (if oracle n then yes else no).elim x (some ∘ e) = _
        split_ifs <;> rfl

/-! ### Machines with numbered states -/

/-- The two-list tape of a configuration agrees with a tape on the integers. -/
structure Agrees (c : Beaver.Config n) (h : ℤ) (f : ℤ → Bool) : Prop where
  scan : c.scan = f h
  left : ∀ i : ℕ, c.left.getD i false = f (h - 1 - i)
  right : ∀ i : ℕ, c.right.getD i false = f (h + 1 + i)

theorem testBit_foldr (l : List Bool) (m : ℕ) :
    (l.foldr (fun (bit : Bool) rest => bit.toNat + 2 * rest) 0).testBit m = l.getD m false := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | zero => cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ m =>
      rw [List.foldr_cons, Nat.testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      cases b <;> simp; omega

theorem step_agrees {M : Machine n} {c : Beaver.Config n} {s : Option (Fin n)} {h h' : ℤ}
    {f f' : ℤ → Bool} (hc : Agrees c h f) (first : Step oracle M (c.state, h, f) (s, h', f')) :
    (step oracle M c).state = s ∧ Agrees (step oracle M c) h' f' := by
  obtain ⟨state, l, a, r⟩ := c
  obtain ⟨scan, left, right⟩ := hc
  dsimp only at scan left right first
  subst scan
  generalize ha : (state, h, f) = x at first
  generalize hb : (s, h', f') = y at first
  cases first with
  | @move q h₀ f₀ mark rightward next e =>
    cases ha
    cases hb
    have far {z : ℤ} (hz : z ≠ h) : Function.update f h mark z = f z := Function.update_of_ne hz _ _
    have head (l : List Bool) : l.headD false = l.getD 0 false := by cases l <;> rfl
    have tail (l : List Bool) (i : ℕ) : l.tail.getD i false = l.getD (i + 1) false := by
      cases l <;> simp
    cases rightward
    · refine ⟨by simp [step, Beaver.step, e], ?_, fun i => ?_, fun i => ?_⟩
      · simp only [step, e, Beaver.step, Bool.false_eq_true, ite_false, head, left]
        rw [far (by simp)]; simp
      · simp only [step, e, Beaver.step, Bool.false_eq_true, ite_false, tail, left]
        rw [far (by omega)]; congr 1; omega
      · simp only [step, e, Beaver.step, Bool.false_eq_true, ite_false]
        cases i with
        | zero => simp
        | succ i => rw [List.getD_cons_succ, right, far (by omega)]; congr 1; omega
    · refine ⟨by simp [step, Beaver.step, e], ?_, fun i => ?_, fun i => ?_⟩
      · simp only [step, e, Beaver.step, ite_true, head, right]
        rw [far (by simp)]; simp
      · simp only [step, e, Beaver.step, ite_true]
        cases i with
        | zero => simp
        | succ i => rw [List.getD_cons_succ, left, far (by omega)]; congr 1; omega
      · simp only [step, e, Beaver.step, ite_true, tail, right]
        rw [far (by omega)]; congr 1; omega
  | @query q h₀ f₀ no yes x e hx =>
    cases ha
    cases hb
    have number : queryNumber ⟨some q, l, f h, r⟩ = x := by
      refine Nat.eq_of_testBit_eq fun m => ?_
      rw [queryNumber, testBit_foldr, hx]
      cases m with
      | zero => simp
      | succ m => rw [List.getD_cons_succ, right]; congr 1; omega
    simp only [step, e, number]
    exact ⟨trivial, rfl, left, right⟩

/-- A table with at most n + 1 states that halts on the blank tape after t steps gives a lower bound
for the Busy Beaver time with n + 1 states. -/
theorem le_longest [Fintype Q] (M : Table Q) (start : Q) {t n : ℕ} {T : ℤ × (ℤ → Bool)}
    (h : Runs oracle M t (some start, 0, fun _ => false) (none, T))
    (card : Fintype.card Q ≤ n + 1) : t ≤ longest oracle (n + 1) := by
  classical
  obtain ⟨number, zero⟩ : ∃ g : Q ↪ Fin (n + 1), g start = 0 := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (n + 1)) (by simpa)
    exact ⟨g.trans (Equiv.swap (g start) 0).toEmbedding, by simp⟩
  have : Nonempty Q := ⟨start⟩
  let N : Machine (n + 1) := fun i a => (M (Function.invFun number i) a).map number none
  have h := h.embed (N := N) (e := number) (x := none)
    fun q a => by simp only [N, Function.leftInverse_invFun number.injective q]
  have main {t : ℕ} {a b : Cfg (Fin (n + 1))} (h : Runs oracle N t a b) :
      ∀ s, (run oracle N 0 s).state = a.1 → Agrees (run oracle N 0 s) a.2.1 a.2.2 → b.1 = none →
        (run oracle N 0 (s + t)).state = none ∧
          ∀ j < s + t, s ≤ j → (run oracle N 0 j).state ≠ none := by
    induction h with
    | refl a => exact fun s hs _ hb => ⟨hs.trans hb, fun j hj hj' => by omega⟩
    | @step t a b c first _ ih =>
      intro s hs hc hb
      have : a.1 ≠ none := by cases first <;> simp
      have next := step_agrees (s := b.1) (h' := b.2.1) (f' := b.2.2) hc (by rw [hs]; exact first)
      obtain ⟨last, before⟩ := ih (s + 1) next.1 next.2 hb
      rw [show s + (t + 1) = s + 1 + t by omega]
      refine ⟨last, fun j hj hj' => ?_⟩
      rcases hj'.eq_or_lt with rfl | hj'
      · rwa [hs]
      · exact before j hj hj'
  obtain ⟨last, before⟩ := main h 0 (by simp [run, zero]) ⟨rfl, by simp [run], by simp [run]⟩ rfl
  rw [Nat.zero_add] at last before
  have halts : Halts oracle N 0 := ⟨t, last⟩
  have : steps oracle N 0 = t := by
    rw [steps, dite_eq_left halts]
    exact (Nat.find_eq_iff _).mpr ⟨last, fun j hj => before j hj j.zero_le⟩
  exact this ▸ steps_le_longest oracle N

end Googology.OracleTable
