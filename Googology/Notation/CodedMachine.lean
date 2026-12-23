import Batteries.Tactic.OpenPrivate
import Googology.Notation.OracleMachine
import Mathlib.Computability.Primrec.List
import Mathlib.Order.Monotone.Basic

/-!
# Running coded machines is primitive recursive

A program number stands for a transition table. With the oracle that always says no, a primitive
recursive function carries out the steps of the coded machine. States are numbers here, with zero for
the halted state and q + 1 for state q, as in the codes. The codes of all ordinary machines with n
states are below a primitive recursive bound.
-/

namespace Googology.CodedMachine

open OracleBeaver Primrec

open private encodeState decodeState decodeAction packRows rowAt
  from Googology.Notation.OracleMachine

/-- The number of a state, the squares to the left, the scanned square and the squares to the right. -/
abbrev Cfg := ℕ × List Bool × Bool × List Bool

/-- The code of the action of state q for the scanned bit. -/
def action (table q : ℕ) (bit : Bool) : ℕ :=
  let row := ((fun rest => rest.unpair.2)^[q] table).unpair.1.unpair
  if bit then row.2 else row.1

/-- A state number that is too large means that the machine halts. -/
def target (n q : ℕ) : ℕ := if q ≤ n then q else 0

/-- One step of the machine with n states and the given table. All queries are answered by no. -/
def step (n table : ℕ) (c : Cfg) : Cfg :=
  if c.1 = 0 then c else
    let a := (action table (c.1 - 1) c.2.2.1).unpair
    let move := a.2.unpair.2.unpair
    if a.1 = 0 then
      if move.1 = 0 then (target n move.2, c.2.1.tail, c.2.1.headI, (a.2.unpair.1 != 0) :: c.2.2.2)
      else (target n move.2, (a.2.unpair.1 != 0) :: c.2.1, c.2.2.2.headI, c.2.2.2.tail)
    else (target n a.2.unpair.1, c.2)

/-- The coded machine has halted after t steps on the blank tape. -/
def Halted (code t : ℕ) : Prop :=
  ((step (code.unpair.1 + 1) code.unpair.2)^[t] (1, [], false, [])).1 = 0

section Correct

theorem rowAt_eq (q table : ℕ) :
    rowAt q table = ((fun rest => rest.unpair.2)^[q] table).unpair.1 := by
  induction q generalizing table with
  | zero => rfl
  | succ q ih => exact ih _

theorem encode_decodeState (n q : ℕ) : encodeState (decodeState n q) = target n q := by
  cases q with
  | zero => simp [target]; rfl
  | succ q =>
    change encodeState (if h : q < n then some ⟨q, h⟩ else none) = _
    unfold target
    split_ifs <;> first | rfl | omega

variable {n : ℕ}

/-- A configuration as numbers and lists. -/
def ofConfig (c : Beaver.Config n) : Cfg := (encodeState c.state, c.left, c.scan, c.right)

theorem step_ofConfig (table : ℕ) (c : Beaver.Config n) :
    ofConfig (OracleBeaver.step (fun _ => false) (decodeTable n table) c) =
      step n table (ofConfig c) := by
  obtain ⟨state, l, a, r⟩ := c
  cases state with
  | none => rfl
  | some q =>
    have code : decodeTable n table q a = decodeAction n (action table q a) := by
      simp only [decodeTable, action, rowAt_eq]
    have head (l : List Bool) : l.head?.getD false = l.headI := by cases l <;> rfl
    simp only [OracleBeaver.step, code, decodeAction]
    change _ = step n table (q + 1, l, a, r)
    simp only [step, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    generalize (action table q a).unpair = x
    by_cases h₁ : x.1 = 0
    · by_cases h₂ : x.2.unpair.2.unpair.1 = 0 <;>
        simp [h₁, h₂, ofConfig, Beaver.step, encode_decodeState, head]
    · simp [h₁, ofConfig, encode_decodeState]

theorem halted_iff (code t : ℕ) : Halted code t ↔
    (run (fun _ => false) (decodeTable (code.unpair.1 + 1) code.unpair.2) 0 t).state = none := by
  have (t : ℕ) : ofConfig (run (fun _ => false) (decodeTable (code.unpair.1 + 1) code.unpair.2) 0 t) =
      (step (code.unpair.1 + 1) code.unpair.2)^[t] (1, [], false, []) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run, step_ofConfig, ih, Function.iterate_succ_apply']
  rw [Halted, ← this]
  generalize run _ _ _ t = c
  obtain ⟨_ | q, _⟩ := c
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (Nat.succ_ne_zero _), nofun⟩

end Correct

/-! ### Primitive recursion -/

theorem primrec_step : Primrec fun x : (ℕ × ℕ) × Cfg => step x.1.1 x.1.2 x.2 := by
  have n : Primrec fun x : (ℕ × ℕ) × Cfg => x.1.1 := fst.comp fst
  have table : Primrec fun x : (ℕ × ℕ) × Cfg => x.1.2 := snd.comp fst
  have state : Primrec fun x : (ℕ × ℕ) × Cfg => x.2.1 := fst.comp snd
  have before : Primrec fun x : (ℕ × ℕ) × Cfg => x.2.2.1 := fst.comp (snd.comp snd)
  have scan : Primrec fun x : (ℕ × ℕ) × Cfg => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have after : Primrec fun x : (ℕ × ℕ) × Cfg => x.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have row := unpair.comp (fst.comp (unpair.comp (nat_iterate (pred.comp state) table
    (snd.comp (unpair.comp snd)).to₂)))
  have a := unpair.comp (ite (Primrec.eq.comp scan (const true)) (snd.comp row) (fst.comp row))
  have data := unpair.comp (snd.comp a)
  have move := unpair.comp (snd.comp data)
  have target {f : (ℕ × ℕ) × Cfg → ℕ} (hf : Primrec f) : Primrec fun x => target x.1.1 (f x) :=
    ite (nat_le.comp hf n) hf (const 0)
  have mark := (Primrec.not.comp (Primrec.beq.comp (fst.comp data) (const 0)))
  exact ite (Primrec.eq.comp state (const 0)) snd <|
    ite (Primrec.eq.comp (fst.comp a) (const 0))
      (ite (Primrec.eq.comp (fst.comp move) (const 0))
        (pair (target (snd.comp move)) (pair (list_tail.comp before)
          (pair (list_headI.comp before) (list_cons.comp mark after))))
        (pair (target (snd.comp move)) (pair (list_cons.comp mark before)
          (pair (list_headI.comp after) (list_tail.comp after)))))
      (pair (target (fst.comp data)) (snd.comp snd))

theorem primrecRel_halted : PrimrecRel Halted := by
  refine Primrec.eq.comp (fst.comp (nat_iterate snd (const (1, [], false, [])) ?_)) (const 0)
  exact primrec_step.comp (pair (pair (succ.comp (fst.comp (unpair.comp (fst.comp fst))))
    (snd.comp (unpair.comp (fst.comp fst)))) snd)

/-! ### A bound for the codes -/

theorem pair_le_pair {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : Nat.pair a b ≤ Nat.pair c d :=
  have first : StrictMono fun x => Nat.pair x b := fun _ _ => Nat.pair_lt_pair_left b
  have second : StrictMono (Nat.pair c) := fun _ _ => Nat.pair_lt_pair_right c
  (first.monotone h).trans (second.monotone h')

/-- A bound for the rows of ordinary machines with m states. -/
def rowBound (m : ℕ) : ℕ :=
  let a := Nat.pair 0 (Nat.pair 1 (Nat.pair 1 m))
  Nat.pair a a

/-- A bound for the codes of ordinary machines with m states. -/
def bound (m : ℕ) : ℕ := Nat.pair m ((Nat.pair (rowBound m))^[m] 0) + 1

theorem primrec_bound : Primrec bound := by
  have a : Primrec fun m => Nat.pair 0 (Nat.pair 1 (Nat.pair 1 m)) :=
    Primrec₂.natPair.comp (const 0) (Primrec₂.natPair.comp (const 1)
      (Primrec₂.natPair.comp (const 1) .id))
  have row : Primrec rowBound := Primrec₂.natPair.comp a a
  exact succ.comp <| Primrec₂.natPair.comp .id <| nat_iterate .id (const 0)
    (Primrec₂.natPair.comp (row.comp fst) snd)

theorem packRows_le {b : ℕ} : ∀ {n : ℕ} (f : Fin n → ℕ), (∀ i, f i ≤ b) →
    packRows f ≤ (Nat.pair b)^[n] 0
  | 0, _, _ => le_rfl
  | n + 1, f, h => by
    rw [Function.iterate_succ_apply']
    exact pair_le_pair (h 0) (packRows_le _ fun i => h i.succ)

theorem code_lt_bound {n : ℕ} (M : Beaver.Machine (n + 1)) :
    Nat.pair n (encodeTable (lift M)) < bound (n + 1) := by
  refine Nat.lt_succ_of_le (pair_le_pair n.le_succ (packRows_le _ fun i => ?_))
  have state (q : Option (Fin (n + 1))) : encodeState q ≤ n + 1 := by
    cases q with
    | none => exact Nat.zero_le _
    | some q => exact q.isLt
  exact pair_le_pair
    (pair_le_pair le_rfl (pair_le_pair (Bool.toNat_le _) (pair_le_pair (Bool.toNat_le _) (state _))))
    (pair_le_pair le_rfl (pair_le_pair (Bool.toNat_le _) (pair_le_pair (Bool.toNat_le _) (state _))))

end Googology.CodedMachine
