import Googology.Notation.CodedMachine
import Googology.Notation.DigitCode
import Googology.Notation.OracleTable

/-!
# Questions to a weaker oracle as questions to a stronger one

The halting oracle for machines with an oracle O can also answer the questions to O itself. The
machine for the question x writes x on the tape and asks O about it. After a yes it halts, and after
a no it asks again, for ever.

Codes contain numbers that no machine looks at, after the rows of the transition table. So every
halting question has the same answer as arbitrarily large halting questions. This helps a machine
that can raise its question but cannot lower it.
-/

namespace Googology.OracleReduction

open OracleBeaver Primrec

open private encodeAction rowAt decode_encode_action from Googology.Notation.OracleMachine

/-- For every question x to the oracle O and every p, a computable question to O' that is at least p
has the same answer. -/
def Reduces (O O' : Oracle) : Prop :=
  ∃ h : ℕ → ℕ → ℕ, Primrec₂ h ∧ ∀ p x, p ≤ h p x ∧ O' (h p x) = O x

/-! ### Tables with given rows -/

/-- The rows f (n - k), …, f (n - 1), followed by the number p. -/
def pack (f : ℕ → ℕ) (n p : ℕ) (k : ℕ) : ℕ :=
  k.rec p fun k rest => Nat.pair (f (n - (k + 1))) rest

theorem le_pack (f : ℕ → ℕ) (n p k : ℕ) : p ≤ pack f n p k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.right_le_pair _ _)

theorem rowAt_pack (f : ℕ → ℕ) (n p : ℕ) {k i : ℕ} (hk : k ≤ n) (hi : i < k) :
    rowAt i (pack f n p k) = f (n - k + i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      change (Nat.unpair (Nat.pair _ _)).1 = _
      simp
    | succ i =>
      change rowAt i (Nat.unpair (Nat.pair _ (pack f n p k))).2 = _
      rw [Nat.unpair_pair, ih (by omega) (by omega)]
      congr 1; omega

/-- Two tables with the same first n rows describe the same machine with n states. -/
theorem decodeTable_congr {n s t : ℕ} (h : ∀ i < n, rowAt i s = rowAt i t) :
    decodeTable n s = decodeTable n t := by
  funext q bit
  simp only [decodeTable, h q q.isLt]

theorem primrec_pack {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} {n p : α → ℕ} (hf : Primrec₂ f)
    (hn : Primrec n) (hp : Primrec p) : Primrec fun a => pack (f a) (n a) (p a) (n a) := by
  have step : Primrec₂ fun a (x : ℕ × ℕ) => Nat.pair (f a (n a - (x.1 + 1))) x.2 :=
    Primrec₂.natPair.comp (hf.comp fst (nat_sub.comp (hn.comp fst) (succ.comp (fst.comp snd))))
      (snd.comp snd)
  exact nat_rec' hn hp step

theorem codeHalts_pair (O : Oracle) (n table : ℕ) :
    codeHalts O (Nat.pair n table) ↔ Halts O (decodeTable (n + 1) table) 0 := by
  have (x : ℕ × ℕ) (hx : x = (n, table)) :
      Halts O (decodeTable (x.1 + 1) x.2) 0 ↔ Halts O (decodeTable (n + 1) table) 0 := by rw [hx]
  exact this _ (Nat.unpair_pair _ _)

/-! ### Large codes for the same machine -/

/-- The same machine, with p after the rows of its table. -/
def pad (p code : ℕ) : ℕ :=
  Nat.pair code.unpair.1
    (pack (fun i => rowAt i code.unpair.2) (code.unpair.1 + 1) p (code.unpair.1 + 1))

theorem le_pad (p code : ℕ) : p ≤ pad p code := (le_pack _ _ _ _).trans (Nat.right_le_pair _ _)

theorem jump_pad (O : Oracle) (p code : ℕ) : jump O (pad p code) = jump O code := by
  have : codeHalts O (pad p code) ↔ codeHalts O code := by
    rw [pad, codeHalts_pair, decodeTable_congr (t := code.unpair.2)]
    · rfl
    · intro i hi
      rw [rowAt_pack _ _ _ le_rfl hi, Nat.sub_self, Nat.zero_add]
  exact decide_eq_decide.mpr this

theorem primrec_pad : Primrec₂ pad := by
  have states : Primrec fun x : ℕ × ℕ => x.2.unpair.1 := fst.comp (unpair.comp snd)
  refine Primrec₂.natPair.comp states (primrec_pack ?_ (succ.comp states) fst)
  refine (fst.comp <| unpair.comp <| nat_iterate snd (snd.comp (unpair.comp (snd.comp fst)))
    (snd.comp (unpair.comp snd)).to₂).of_eq fun x => ?_
  exact (CodedMachine.rowAt_eq _ _).symm

theorem reduces_self (O : Oracle) : Reduces (jump O) (jump O) :=
  ⟨pad, primrec_pad, fun p x => ⟨le_pad p x, jump_pad O p x⟩⟩

/-! ### A machine for each question -/

/-- States 0 to x - 1 write the digits of x from right to left. State x steps back to the lowest
digit and state x + 1 asks the oracle. -/
def asker (x : ℕ) : Machine (x + 1 + 1) := fun q _ =>
  if h : q.val < x then .inl (x.testBit (x - (q.val + 1)), false, some ⟨q.val + 1, by omega⟩)
  else if q.val = x then .inl (false, true, some (Fin.last _))
  else .inr (some (Fin.last _), none)

/-- The tape to the right of the head after i digits. -/
def digits (x : ℕ) : ℕ → List Bool
  | 0 => []
  | i + 1 => x.testBit (x - (i + 1)) :: digits x i

theorem digits_getD (x : ℕ) {i : ℕ} (hi : i ≤ x) (m : ℕ) :
    (digits x i).getD m false = x.testBit (x - i + m) := by
  induction i generalizing m with
  | zero =>
    rw [digits, List.getD_nil, Nat.testBit_lt_two_pow]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  | succ i ih =>
    cases m with
    | zero => rfl
    | succ m => rw [digits, List.getD_cons_succ, ih (by omega)]; congr 1; omega

variable {O : Oracle}

theorem run_asker (x : ℕ) {i : ℕ} (hi : i ≤ x) :
    run O (asker x) 0 i = ⟨some ⟨i, by omega⟩, [], false, digits x i⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, ih (by omega)]
    simp [step, asker, show i < x by omega, Beaver.step, digits]

theorem halts_asker (x : ℕ) : Halts O (asker x) 0 ↔ O x = true := by
  obtain ⟨c, hc, state, number⟩ : ∃ c, run O (asker x) 0 (x + 1) = c ∧ c.state = some (Fin.last _) ∧
      queryNumber c = x := by
    refine ⟨_, rfl, ?_, ?_⟩ <;> rw [run, run_asker x le_rfl]
    · simp [step, asker, Beaver.step]
    · refine Nat.eq_of_testBit_eq fun m => ?_
      have := digits_getD x le_rfl m
      rw [queryNumber, OracleTable.testBit_foldr]
      simp only [step, asker, Beaver.step, lt_irrefl, dite_false, ite_true]
      rw [Nat.sub_self, Nat.zero_add] at this
      rw [← this]
      cases digits x x <;> cases m <;> simp
  have ask : step O (asker x) c = { c with state := if O x then none else some (Fin.last _) } := by
    simp only [step, state, asker, Fin.val_last, number]
    simp
  constructor
  · rintro ⟨t, ht⟩
    by_contra no
    have stuck (s : ℕ) : run O (asker x) 0 (x + 1 + s) = c := by
      induction s with
      | zero => exact hc
      | succ s ih =>
        rw [← Nat.add_assoc, run, ih, ask, ite_eq_right no, ← state]
    rcases Nat.lt_or_ge x t with h | h
    · rw [show t = x + 1 + (t - (x + 1)) by omega, stuck, state] at ht
      exact Option.some_ne_none _ ht
    · rw [run_asker x h] at ht
      exact Option.some_ne_none _ ht
  · intro yes
    exact ⟨x + 1 + 1, by rw [run, hc, ask, ite_eq_left yes]⟩

/-- The code of one action of the machine for x. -/
def askerAction (x q : ℕ) : ℕ :=
  if q < x then Nat.pair 0 (Nat.pair (DigitCode.digit 2 x (x - (q + 1))) (Nat.pair 0 (q + 2)))
  else if q = x then Nat.pair 0 (Nat.pair 0 (Nat.pair 1 (x + 2)))
  else Nat.pair 1 (Nat.pair (x + 2) 0)

/-- The code of the machine for x. -/
def askerCode (x : ℕ) : ℕ :=
  Nat.pair (x + 1) (pack (fun q => Nat.pair (askerAction x q) (askerAction x q)) (x + 2) 0 (x + 2))

theorem askerAction_eq (x : ℕ) (q : Fin (x + 1 + 1)) (bit : Bool) :
    askerAction x q = encodeAction (asker x q bit) := by
  have digit (i : ℕ) : DigitCode.digit 2 x i = (x.testBit i).toNat := by
    rw [DigitCode.digit, Nat.toNat_testBit]
  unfold askerAction asker
  split_ifs
  · rw [digit]; rfl
  · rfl
  · rfl

theorem jump_askerCode (x : ℕ) : jump O (askerCode x) = O x := by
  have table : decodeTable (x + 1 + 1)
      (pack (fun q => Nat.pair (askerAction x q) (askerAction x q)) (x + 2) 0 (x + 2)) = asker x := by
    funext q bit
    simp only [decodeTable]
    rw [rowAt_pack _ _ _ le_rfl q.isLt, Nat.sub_self, Nat.zero_add, Nat.unpair_pair]
    rw [ite_self, askerAction_eq x q bit, decode_encode_action]
  have : codeHalts O (askerCode x) ↔ O x = true := by
    rw [askerCode, codeHalts_pair, table, halts_asker]
  rw [Bool.eq_iff_iff, ← this]
  simp [jump]

theorem primrec_askerCode : Primrec askerCode := by
  have pair {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun y => Nat.pair (f y) (g y) :=
    Primrec₂.natPair.comp hf hg
  have x2 : Primrec fun y : ℕ × ℕ => y.1 + 2 := nat_add.comp fst (const 2)
  have action : Primrec fun y : ℕ × ℕ => askerAction y.1 y.2 :=
    ite (nat_lt.comp snd fst)
      (pair (const 0) (pair (DigitCode.primrec_digit (const 2) fst (nat_sub.comp fst (succ.comp snd)))
        (pair (const 0) (nat_add.comp snd (const 2)))))
      (ite (Primrec.eq.comp snd fst) (pair (const 0) (pair (const 0) (pair (const 1) x2)))
        (pair (const 1) (pair x2 (const 0))))
  exact Primrec₂.natPair.comp succ
    (primrec_pack (pair action action).to₂ (nat_add.comp .id (const 2)) (const 0))

/-- The halting oracle answers all questions to the oracle of the machines. -/
theorem reduces_jump (O : Oracle) : Reduces O (jump O) :=
  ⟨fun p x => pad p (askerCode x), primrec_pad.comp fst (primrec_askerCode.comp snd), fun _ x =>
    ⟨le_pad _ _, (jump_pad O _ _).trans (jump_askerCode x)⟩⟩

/-- The oracle at ω answers the questions to every finite jump of the empty oracle. -/
theorem reduces_omega (k : ℕ) : Reduces (finiteJump (k + 1)) omegaJump :=
  ⟨fun p x => Nat.pair (k + 1) (pad p x), Primrec₂.natPair.comp (const _) primrec_pad, fun _ _ =>
    ⟨(le_pad _ _).trans (Nat.right_le_pair _ _), (omegaJump_pair _ _).trans (jump_pad _ _ _)⟩⟩

end Googology.OracleReduction
