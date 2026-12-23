import Batteries.Tactic.OpenPrivate
import Googology.Notation.CodedMachine

/-!
# Running coded oracle machines, one answer at a time

A step of a coded machine with an oracle is primitive recursive if the answer of the oracle is given
as an argument. Configurations are single numbers here, so that a register can hold them. The codes
of all oracle machines with n states are below a primitive recursive bound.
-/

namespace Googology.CodedOracleMachine

open OracleBeaver CodedMachine Primrec

open private encodeState encodeAction decodeAction
  from Googology.Notation.OracleMachine

/-- The configuration with a given number. -/
def ofCode (c : ℕ) : Cfg := (Encodable.decode c).getD default

/-- The number on the tape from the head rightwards. -/
def question (c : ℕ) : ℕ :=
  ((ofCode c).2.2.1 :: (ofCode c).2.2.2).foldr (fun (bit : Bool) rest => bit.toNat + 2 * rest) 0

/-- One step of the coded machine. The number b is one if the oracle says yes to the question. -/
def stepWith (code b c : ℕ) : ℕ :=
  let a := (action code.unpair.2 ((ofCode c).1 - 1) (ofCode c).2.2.1).unpair
  Encodable.encode <| if a.1 ≠ 0 ∧ b = 1 ∧ (ofCode c).1 ≠ 0 then
    (target (code.unpair.1 + 1) a.2.unpair.2, (ofCode c).2)
    else CodedMachine.step (code.unpair.1 + 1) code.unpair.2 (ofCode c)

/-- One as long as the machine has not halted. -/
def running (c : ℕ) : ℕ := if (ofCode c).1 = 0 then 0 else 1

/-- The number of the configuration after t steps on the blank tape. -/
def numberAt (O : Oracle) (code t : ℕ) : ℕ :=
  Encodable.encode (ofConfig (run O (decodeTable (code.unpair.1 + 1) code.unpair.2) 0 t))

section Correct

theorem ofCode_encode (c : Cfg) : ofCode (Encodable.encode c) = c := by simp [ofCode]

theorem numberAt_zero (O : Oracle) (code : ℕ) :
    numberAt O code 0 = Encodable.encode ((1, [], false, []) : Cfg) := rfl

theorem step_answer (O : Oracle) {n : ℕ} (table : ℕ) (c : Beaver.Config n) :
    ofConfig (OracleBeaver.step O (decodeTable n table) c) =
      let a := (action table ((ofConfig c).1 - 1) c.scan).unpair
      if a.1 ≠ 0 ∧ O (queryNumber c) = true ∧ (ofConfig c).1 ≠ 0 then
        (target n a.2.unpair.2, (ofConfig c).2)
      else CodedMachine.step n table (ofConfig c) := by
  rw [← step_ofConfig]
  obtain ⟨state, l, a, r⟩ := c
  cases state with
  | none => exact (ite_eq_right fun h => h.2.2 rfl).symm
  | some q =>
    have code : decodeTable n table q a = decodeAction n (action table q a) := by
      simp only [decodeTable, action, rowAt_eq]
    have number : encodeState (some q) = q.val + 1 := rfl
    simp only [OracleBeaver.step, code, decodeAction, ofConfig, number, Nat.add_sub_cancel]
    generalize O (queryNumber _) = b
    generalize (action table q a).unpair = x
    by_cases h : x.1 = 0
    · simp [h]
    · cases b <;> simp [h, encode_decodeState]

theorem numberAt_succ (O : Oracle) (code t : ℕ) : numberAt O code (t + 1) =
    stepWith code (O (question (numberAt O code t))).toNat (numberAt O code t) := by
  rw [numberAt, run, step_answer]
  simp only [stepWith, question, numberAt, ofCode_encode]
  have (b : Bool) : b.toNat = 1 ↔ b = true := by cases b <;> simp
  simp only [this]
  rfl

theorem running_numberAt (O : Oracle) (code t : ℕ) : running (numberAt O code t) =
    if (run O (decodeTable (code.unpair.1 + 1) code.unpair.2) 0 t).state = none then 0 else 1 := by
  rw [running, numberAt, ofCode_encode]
  generalize run _ _ _ t = c
  obtain ⟨_ | q, _⟩ := c
  · rfl
  · exact (ite_eq_right (Nat.succ_ne_zero _)).trans (ite_eq_right (Option.some_ne_none q)).symm

end Correct

/-! ### Primitive recursion -/

theorem primrec_ofCode : Primrec ofCode := option_getD.comp Primrec.decode (const default)

theorem primrec_question : Primrec question := by
  have tape := snd.comp (snd.comp primrec_ofCode)
  have toNat : Primrec Bool.toNat := dom_finite _
  have next : Primrec₂ fun (_ : ℕ) (x : Bool × ℕ) => x.1.toNat + 2 * x.2 :=
    nat_add.comp (toNat.comp (fst.comp snd)) (nat_mul.comp (const 2) (snd.comp snd))
  exact list_foldr (list_cons.comp (fst.comp tape) (snd.comp tape)) (const 0) next

theorem primrec_running : Primrec running :=
  ite (Primrec.eq.comp (fst.comp primrec_ofCode) (const 0)) (const 0) (const 1)

theorem primrec_stepWith : Primrec fun x : ℕ × ℕ × ℕ => stepWith x.1 x.2.1 x.2.2 := by
  have cfg : Primrec fun x : ℕ × ℕ × ℕ => ofCode x.2.2 := primrec_ofCode.comp (snd.comp snd)
  have n : Primrec fun x : ℕ × ℕ × ℕ => x.1.unpair.1 + 1 := succ.comp (fst.comp (unpair.comp fst))
  have table : Primrec fun x : ℕ × ℕ × ℕ => x.1.unpair.2 := snd.comp (unpair.comp fst)
  have row := unpair.comp (fst.comp (unpair.comp (nat_iterate (pred.comp (fst.comp cfg)) table
    (snd.comp (unpair.comp snd)).to₂)))
  have a := unpair.comp (ite (Primrec.eq.comp (fst.comp (snd.comp (snd.comp cfg))) (const true))
    (snd.comp row) (fst.comp row))
  have next := snd.comp (unpair.comp (snd.comp a))
  have special := (Primrec.eq.comp (fst.comp a) (const 0)).not.and
    ((Primrec.eq.comp (fst.comp snd) (const 1)).and
      (Primrec.eq.comp (fst.comp cfg) (const 0)).not)
  exact Primrec.encode.comp <| ite special
    (pair (ite (nat_le.comp next n) next (const 0)) (snd.comp cfg))
    (primrec_step.comp (pair (pair n table) cfg))

/-! ### A bound for the codes -/

/-- A bound for the actions of oracle machines with m states. -/
def actionBound (m : ℕ) : ℕ := Nat.pair 1 (Nat.pair (m + 1) (Nat.pair 1 m))

/-- A bound for the codes of oracle machines with m states. -/
def codeBound (m : ℕ) : ℕ :=
  Nat.pair m ((Nat.pair (Nat.pair (actionBound m) (actionBound m)))^[m] 0) + 1

theorem primrec_codeBound : Primrec codeBound := by
  have a : Primrec actionBound := Primrec₂.natPair.comp (const 1)
    (Primrec₂.natPair.comp succ (Primrec₂.natPair.comp (const 1) .id))
  exact succ.comp <| Primrec₂.natPair.comp .id <| nat_iterate .id (const 0)
    (Primrec₂.natPair.comp ((Primrec₂.natPair.comp a a).comp fst) snd)

theorem code_lt_codeBound {n : ℕ} (M : Machine (n + 1)) :
    Nat.pair n (encodeTable M) < codeBound (n + 1) := by
  have state (q : Option (Fin (n + 1))) : encodeState q ≤ n + 1 := by
    cases q with
    | none => exact Nat.zero_le _
    | some q => exact q.isLt
  have action (q : Fin (n + 1)) (bit : Bool) : encodeAction (M q bit) ≤ actionBound (n + 1) := by
    rcases M q bit with ⟨write, dir, next⟩ | ⟨no, yes⟩
    · exact pair_le_pair zero_le_one (pair_le_pair ((Bool.toNat_le _).trans (by omega))
        (pair_le_pair (Bool.toNat_le _) (state _)))
    · exact pair_le_pair le_rfl (pair_le_pair ((state _).trans (Nat.le_succ _))
        ((state _).trans (Nat.right_le_pair _ _)))
  exact Nat.lt_succ_of_le (pair_le_pair n.le_succ (packRows_le _ fun i =>
    pair_le_pair (action i false) (action i true)))

end Googology.CodedOracleMachine
