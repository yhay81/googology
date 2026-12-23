import Googology.Notation.BusyBeaver
import Googology.Notation.HaltingTime
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Radó machines that print an input and then compute on it

A machine of Mathlib's TM0 model either writes or moves in one step, and halts on the spot. Radó's
machines write, move and change state together, and enter a separate halt state. To simulate a
write, step right and come back.

The input word is printed from right to left, one state for each square, so a word of length L
costs L + 1 states on top of the fixed number needed for the computation.
-/

namespace Googology.BeaverCompiler

open Turing HaltingTime

variable {Q : Type*}

/-- A transition table in Radó's format, with any type of states. -/
abbrev Table (Q : Type*) := Q → Bool → Bool × Bool × Option Q

/-- One transition, on Mathlib's tapes. -/
def step (M : Table Q) : Option Q × Tape Bool → Option (Option Q × Tape Bool)
  | (none, _) => none
  | (some q, T) =>
    let (mark, rightward, next) := M q T.head
    some (next, (T.write mark).move (if rightward then .right else .left))

/-! ### Printing the input and simulating a TM0 machine -/

/-- The states of the compiled machine. State print i still has to print the first i squares.
State back q returns from the extra step to the right after a write. -/
inductive State (Q : Type*)
  | print (i : ℕ)
  | run (q : Q)
  | back (q : Q)

/-- The compiled table for an input word and a TM0 machine. -/
def table [Inhabited Q] (word : List Bool) (M : TM0.Machine Bool Q) : Table (State Q)
  | .print 0, a => (a, true, some (.run default))
  | .print (i + 1), _ => (word.getI i, false, some (.print i))
  | .back q, a => (a, false, some (.run q))
  | .run q, a =>
    match M q a with
    | none => (a, true, none)
    | some (q', .move .left) => (a, false, some (.run q'))
    | some (q', .move .right) => (a, true, some (.run q'))
    | some (q', .write b) => (b, true, some (.back q'))

variable [Inhabited Q]

theorem run_haltsAfter (word : List Bool) (M : TM0.Machine Bool Q) {k : ℕ} {c : TM0.Cfg Bool Q}
    (h : HaltsAfter (TM0.step M) k c) :
    HaltsAfter (step (table word M)) k (some (.run c.q), c.Tape) := by
  obtain ⟨j, hj, h⟩ := h
  refine HaltsAfter.mono hj ?_
  clear hj
  induction j generalizing c with
  | zero =>
    have h : TM0.step M c = none := h
    refine ⟨1, by omega, (none, c.Tape.move .right), ?_, rfl⟩
    simp only [TM0.step, Option.map_eq_none_iff] at h
    simp [step, table, h]
  | succ j ih =>
    obtain ⟨d, hd, h⟩ := h
    simp only [TM0.step, Option.map_eq_some_iff, Prod.exists] at hd
    obtain ⟨q', s, hs, rfl⟩ := hd
    rcases s with (_ | _) | b
    · exact (ih h).step (by simp [step, table, hs])
    · exact (ih h).step (by simp [step, table, hs])
    · have back := (ih h).step (f := step (table word M))
        (a := (some (.back q'), (c.Tape.write b).move .right)) (by simp [step, table])
      exact (back.step (by simp [step, table, hs])).mono (by omega)

/-- Started on a blank tape, the compiled machine prints the word, ends up on its first square
and then runs the TM0 machine. -/
theorem print_haltsAfter (word : List Bool) (M : TM0.Machine Bool Q) {k : ℕ}
    (h : HaltsAfter (TM0.step M) k (TM0.init word)) :
    HaltsAfter (step (table word M)) k (some (.print word.length), Tape.mk₁ []) := by
  have blank : (ListBlank.mk [false] : ListBlank Bool) = ListBlank.mk [] :=
    ListBlank.ext fun i => by cases i <;> rfl
  have (i : ℕ) (hi : i ≤ word.length) : HaltsAfter (step (table word M)) k
      (some (.print i), ⟨false, .mk [], .mk (word.drop i)⟩) := by
    induction i with
    | zero =>
      refine ((run_haltsAfter word M h).step ?_).mono k.le_succ
      simp only [step, table, Tape.write, Tape.move, List.drop_zero, TM0.init, Tape.mk₁, Tape.mk₂,
        Tape.mk', ListBlank.cons_mk, blank, ite_true]
    | succ i ih =>
      refine ((ih (by omega)).step ?_).mono k.le_succ
      rw [← List.getElem_cons_drop (h := hi)]
      simp only [step, table, Tape.write, Tape.move, List.getI_eq_getElem _ hi]
      rfl
  have := this _ le_rfl
  rwa [List.drop_length] at this

/-! ### Numbering the states -/

/-- The states that occur when the TM0 machine keeps to a finite set of its states. -/
noncomputable def support (S : Finset Q) (length : ℕ) : Finset (State Q) := by
  classical
  exact (Finset.range (length + 1)).image .print ∪ (S.image .run ∪ S.image .back)

omit [Inhabited Q] in
theorem card_support_le (S : Finset Q) (length : ℕ) :
    (support S length).card ≤ length + 1 + 2 * S.card := by
  classical
  calc _ ≤ ((Finset.range (length + 1)).image State.print).card +
        ((S.image State.run).card + (S.image State.back).card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ (length + 1) + (S.card + S.card) := by
        gcongr
        · exact Finset.card_image_le.trans_eq (Finset.card_range _)
        · exact Finset.card_image_le
        · exact Finset.card_image_le
    _ = _ := by omega

theorem table_mem_support {word : List Bool} {M : TM0.Machine Bool Q} {S : Finset Q}
    (hS : TM0.Supports M S) {length : ℕ} {q r : State Q} (hq : q ∈ support S length) {a : Bool}
    (h : (table word M q a).2.2 = some r) : r ∈ support S length := by
  simp only [support, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq ⊢
  have start : default ∈ S := hS.1
  rcases hq with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · cases i with
    | zero => cases h; simp [start]
    | succ i => cases h; simp; omega
  · cases e : M q a with
    | none => simp [table, e] at h
    | some x =>
      obtain ⟨q', s⟩ := x
      have : q' ∈ S := hS.2 e hq
      rcases s with (_ | _) | b <;> simp only [table, e, Option.some.injEq] at h <;>
        subst h <;> simp [this]
  · cases h; simp [hq]

/-- A table that keeps to at most n + 1 states can be renumbered as a Radó machine with n + 1
states, which takes exactly as long to halt. -/
theorem exists_machine {P : Type*} (M : Table P) {S : Finset P} {start : P} (hstart : start ∈ S)
    (hS : ∀ q ∈ S, ∀ a r, (M q a).2.2 = some r → r ∈ S) {n : ℕ} (hn : S.card ≤ n + 1) :
    ∃ T : Beaver.Machine (n + 1), ∀ k, HaltsIn (step M) k (some start, Tape.mk₁ []) →
      (Beaver.run T 0 k).state = none ∧ ∀ j < k, (Beaver.run T 0 j).state ≠ none := by
  classical
  obtain ⟨number, inj, zero⟩ : ∃ f : P → Fin (n + 1), Set.InjOn f S ∧ f start = 0 := by
    obtain ⟨f, -, hf⟩ := S.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (n + 1))))
      (by simpa [Set.encard_coe_eq_coe_finsetCard] using by exact_mod_cast hn)
    exact ⟨Equiv.swap (f start) 0 ∘ f, (Equiv.injective _).comp_injOn hf, by simp⟩
  have : Nonempty P := ⟨start⟩
  let state := Function.invFunOn number S
  have state_number {q} (hq : q ∈ S) : state (number q) = q := inj.leftInvOn_invFunOn hq
  let T : Beaver.Machine (n + 1) := fun i a =>
    ((M (state i) a).1, (M (state i) a).2.1, (M (state i) a).2.2.map number)
  have run_eq (t : ℕ) : Beaver.run T 0 t = (Beaver.step T)^[t] ⟨some 0, [], false, []⟩ := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  have main (k : ℕ) (c : Beaver.Config (n + 1)) (s : Option P) (hs : ∀ q ∈ s, q ∈ S)
      (hc : c.state = s.map number)
      (h : HaltsIn (step M) k (s, ⟨c.scan, .mk c.left, .mk c.right⟩)) :
      ((Beaver.step T)^[k] c).state = none ∧ ∀ j < k, ((Beaver.step T)^[j] c).state ≠ none := by
    induction k generalizing c s with
    | zero =>
      cases s with
      | none => exact ⟨hc, by simp⟩
      | some q => cases h
    | succ k ih =>
      cases s with
      | none => obtain ⟨_, ⟨⟩, _⟩ := h
      | some q =>
        obtain ⟨_, ⟨⟩, h⟩ := h
        have hq : q ∈ S := hs q rfl
        have := ih (Beaver.step T c) (M q c.scan).2.2 (fun r hr => hS q hq _ r hr) ?_ ?_
        · refine ⟨this.1, fun j hj => ?_⟩
          cases j with
          | zero => simp [hc]
          | succ j => exact this.2 j (by omega)
        · cases e : (M q c.scan).2.1 <;> simp [Beaver.step, hc, T, state_number hq, e]
        · convert h using 1
          have head (l : List Bool) : l.head?.getD false = l.headI := by cases l <;> rfl
          cases e : (M q c.scan).2.1 <;>
            simp [Beaver.step, hc, T, state_number hq, e, Tape.write, Tape.move, head]
  refine ⟨T, fun k h => ?_⟩
  simp only [run_eq]
  exact main k _ (some start) (by simpa using hstart) (by simp [zero]) h

/-! ### Counting the states -/

/-- The binary digits of n, as Mathlib writes them on the tape. -/
theorem two_pow_length_trNat_le (n : ℕ) :
    2 ^ (PartrecToTM2.trNat n).length ≤ 2 * n + 1 := by
  have pos (p : PosNum) : 2 ^ (PartrecToTM2.trPosNum p).length ≤ 2 * (p : ℕ) := by
    induction p with
    | one => simp [PartrecToTM2.trPosNum]
    | bit0 p ih | bit1 p ih =>
      simp only [PartrecToTM2.trPosNum, List.length_cons, pow_succ, PosNum.cast_bit0,
        PosNum.cast_bit1]
      omega
  cases e : (n : Num) with
  | zero => simp [PartrecToTM2.trNat, e, PartrecToTM2.trNum]
  | pos p =>
    have : (n : ℕ) = p := by simpa using congrArg (Nat.cast (R := ℕ) ∘ (↑· : Num → ℕ)) e
    rw [PartrecToTM2.trNat, e, this]
    exact (pos p).trans (Nat.le_succ _)

theorem length_input (n : ℕ) : (input n).length = (PartrecToTM2.trNat n).length + 1 := by
  refine List.length_cons.trans (congrArg (· + 1) (List.length_tail.trans ?_))
  refine (congrArg (· - 1) (List.length_map _)).trans ?_
  simp

/-- The input for n takes few squares, so for large n a machine with n states can print it with
states to spare. -/
theorem exists_threshold (w s : ℕ) : ∃ N, ∀ n ≥ N, w * (input n).length + s ≤ n := by
  refine ⟨32 * w ^ 2 + 4 * w + 2 * s, fun n hn => ?_⟩
  rw [length_input]
  generalize hL : (PartrecToTM2.trNat n).length = L
  obtain ⟨h, hh, hh'⟩ : ∃ h, 2 * h ≤ L ∧ L ≤ 2 * h + 1 := ⟨L / 2, by omega, by omega⟩
  -- The number of digits grows so slowly that even its square is below a multiple of n.
  have square : (h + 1) * (h + 1) ≤ 2 * n + 1 := calc
    _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul h.lt_two_pow_self h.lt_two_pow_self
    _ = 2 ^ (2 * h) := by rw [two_mul, pow_add]
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hh
    _ ≤ _ := hL ▸ two_pow_length_trNat_le n
  have : w * (L + 1) ≤ 2 * (w * h) + 2 * w := by nlinarith
  rcases le_total (8 * w) h with large | small
  · have := Nat.mul_le_mul_right h large
    nlinarith
  · have := Nat.mul_le_mul_left w small
    nlinarith

/-- For every computable f, some machine with n states runs for more than f(n) steps before it
halts, provided that n is large. A program for f, followed by a loop that counts the value down to
zero, compiles to a machine whose number of states does not depend on the input. Printing n in
binary costs only a multiple of log n further states. -/
theorem exists_machine_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N, ∀ n ≥ N, ∃ T : Beaver.Machine (n + 1), ∃ k > f (n + 1),
      (Beaver.run T 0 k).state = none ∧ ∀ j < k, (Beaver.run T 0 j).state ≠ none := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr (Computable.succ.comp hf).partrec)
  obtain ⟨w, enc, dec, enc0, encdec⟩ := TM1to1.exists_enc_dec (Γ := Symbol)
  obtain ⟨Λ, _, M, S, hS, hM⟩ := exists_tm0 enc0 encdec (.comp (.fix countdownBody) c)
  obtain ⟨N, hN⟩ := exists_threshold w (1 + 2 * S.card)
  refine ⟨N, fun n hn => ?_⟩
  let word := (input (n + 1)).flatMap fun a => (enc a).toList
  have length : word.length = w * (input (n + 1)).length := by
    simp [word, List.length_flatMap, mul_comm]
  obtain ⟨k, hk, run⟩ := print_haltsAfter word M
    (hM (n + 1) _ (haltsAfter_of_eval (m := f (n + 1) + 1)
      ((hc ⟨[n + 1], rfl⟩).trans (Part.map_some _ _))))
  have card : (support S word.length).card ≤ n + 1 :=
    (card_support_le S _).trans (by have := hN (n + 1) (by omega); omega)
  obtain ⟨T, hT⟩ := exists_machine (table word M) (start := .print word.length)
    (by simp [support]) (fun q hq a r => table_mem_support hS hq) card
  exact ⟨T, k, hk, hT k run⟩

end Googology.BeaverCompiler
