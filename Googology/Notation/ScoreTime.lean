import Googology.Notation.BeaverReach
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# A machine that marks one square for every step it simulates

From a machine M with n states we build one with 8n states that simulates M and leaves at least as
many ones as M makes steps. So the largest score of machines with 8n states is at least the longest
running time of machines with n states.

Every square of M becomes a block of two squares, a count bit followed by the data bit. Before each
simulated step the machine adds one mark to the count bits, starting at the block of the head.

* If the count bit of that block is blank, mark it.
* Otherwise erase it, so that it serves as a bookmark. Go right to the first blank count bit and mark
  it, return left to the first blank count bit, which is the bookmark, and mark that one again.

No count mark is ever lost, and the data bits do not matter for the count. Tapes are functions on the
integers here, so that there is no need to say how much of the tape has been visited.
-/

namespace Googology.Beaver.ScoreTime

open Relation Function

/-! ### Tapes as functions on the integers -/

/-- A transition table in Radó's format, with any type of states. -/
abbrev Table (Q : Type*) := Q → Bool → Bool × Bool × Option Q

/-- A state, the position of the head and the whole tape. -/
structure Cfg (Q : Type*) where
  state : Option Q
  pos : ℤ
  tape : ℤ → Bool

variable {Q : Type*}

/-- One transition. -/
def move (M : Table Q) (c : Cfg Q) : Cfg Q :=
  match c.state with
  | none => c
  | some q =>
    let (mark, rightward, next) := M q (c.tape c.pos)
    ⟨next, if rightward then c.pos + 1 else c.pos - 1, update c.tape c.pos mark⟩

/-- The machine gets from one configuration to the other. -/
abbrev Run (M : Table Q) : Cfg Q → Cfg Q → Prop := ReflTransGen fun c d => move M c = d

/-- The two kinds of configurations agree, when the states are numbered as given. -/
structure Same (number : Q → Fin n) (c : Config n) (d : Cfg Q) : Prop where
  state : c.state = d.state.map number
  scan : c.scan = d.tape d.pos
  right : ∀ i : ℕ, c.right.getD i false = d.tape (d.pos + 1 + i)
  left : ∀ i : ℕ, c.left.getD i false = d.tape (d.pos - 1 - i)

theorem same_blank (number : Q → Fin n) (q : Q) :
    Same number ⟨some (number q), [], false, []⟩ ⟨some q, 0, fun _ => false⟩ :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem Same.step {number : Q → Fin n} {T : Machine n} {M : Table Q}
    (hT : ∀ q a, T (number q) a = ((M q a).1, (M q a).2.1, (M q a).2.2.map number))
    {c : Config n} {d : Cfg Q} (h : Same number c d) :
    Same number (step T c) (move M d) := by
  obtain ⟨s, l, a, r⟩ := c
  obtain ⟨s', p, t⟩ := d
  obtain ⟨hs, ha, hr, hl⟩ := h
  dsimp only at hs ha hr hl
  subst hs ha
  cases s' with
  | none => exact ⟨rfl, rfl, hr, hl⟩
  | some q =>
    have tail (l : List Bool) (i : ℕ) : l.tail.getD i false = l.getD (i + 1) false := by
      cases l <;> simp
    have head (l : List Bool) : l.headD false = l.getD 0 false := by cases l <;> rfl
    rcases e : M q (t p) with ⟨mark, dir, next⟩
    cases dir <;> simp only [Beaver.step, move, Option.map_some, hT, e, ite_true, ite_false,
      Bool.false_eq_true]
    · refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
      · dsimp only
        rw [head, hl, update_of_ne (by omega)]
        simp
      · cases i with
        | zero => simp
        | succ i =>
          dsimp only
          rw [List.getD_cons_succ, hr, update_of_ne (by push_cast; omega)]
          congr 1
          push_cast
          ring
      · dsimp only
        rw [tail, hl, update_of_ne (by omega)]
        congr 1
        push_cast
        ring
    · refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
      · dsimp only
        rw [head, hr, update_of_ne (by omega)]
        simp
      · dsimp only
        rw [tail, hr, update_of_ne (by omega)]
        congr 1
        push_cast
        ring
      · cases i with
        | zero => simp
        | succ i =>
          dsimp only
          rw [List.getD_cons_succ, hl, update_of_ne (by push_cast; omega)]
          congr 1
          push_cast
          ring

theorem marked_list (l : List Bool) :
    ∃ B : Finset ℕ, B.card ≤ l.count true ∧ ∀ i, l.getD i false = true → i ∈ B := by
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨B, card, mem⟩ := ih
    refine ⟨(if a then {0} else ∅) ∪ B.image (· + 1), ?_, fun i hi => ?_⟩
    · have := Finset.card_union_le (if a then {0} else ∅) (B.image (· + 1))
      have := Finset.card_image_le (s := B) (f := (· + 1))
      cases a <;> simp at * <;> omega
    · cases i with
      | zero => simp_all
      | succ i => simp [mem i (by simpa using hi)]

/-- Any set of marked squares is at most as large as the number of ones. -/
theorem Same.card_le_ones {number : Q → Fin n} {c : Config n} {d : Cfg Q} (h : Same number c d)
    (A : Finset ℤ) (hA : ∀ i ∈ A, d.tape i = true) : A.card ≤ ones c := by
  obtain ⟨L, hL, memL⟩ := marked_list c.left
  obtain ⟨R, hR, memR⟩ := marked_list c.right
  have sub : A ⊆ L.image (fun i : ℕ => d.pos - 1 - i) ∪ (if c.scan then {d.pos} else ∅) ∪
      R.image (fun i : ℕ => d.pos + 1 + i) := fun i hi => by
    have marked := hA i hi
    simp only [Finset.mem_union, Finset.mem_image]
    rcases lt_trichotomy i d.pos with less | rfl | more
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = d.pos - 1 - k := ⟨(d.pos - 1 - i).toNat, by omega⟩
      exact .inl (.inl ⟨k, memL k ((h.left k).trans marked), rfl⟩)
    · simp [h.scan, marked]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = d.pos + 1 + k := ⟨(i - d.pos - 1).toNat, by omega⟩
      exact .inr ⟨k, memR k ((h.right k).trans marked), rfl⟩
  have scan : (if c.scan then {d.pos} else ∅ : Finset ℤ).card = c.scan.toNat := by
    cases c.scan <;> rfl
  calc A.card ≤ _ := Finset.card_le_card sub
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Finset.card_image_le.trans hL) scan.le)
      (Finset.card_image_le.trans hR)

/-- A table with at most m + 1 states competes for the score of m + 1 states. -/
theorem exists_score_ge [Fintype Q] {M : Table Q} {start : Q} {m : ℕ}
    (small : Fintype.card Q ≤ m + 1) {d : Cfg Q} (h : Run M ⟨some start, 0, fun _ => false⟩ d)
    (halted : d.state = none) (A : Finset ℤ) (hA : ∀ i ∈ A, d.tape i = true) :
    ∃ T : Machine (m + 1), A.card ≤ score T 0 := by
  classical
  obtain ⟨number, inj, zero⟩ : ∃ f : Q → Fin (m + 1), Injective f ∧ f start = 0 := by
    obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := Q) (β := Fin (m + 1)) (by simpa using small)
    exact ⟨Equiv.swap (f start) 0 ∘ f, (Equiv.injective _).comp f.injective, by simp⟩
  have : Nonempty Q := ⟨start⟩
  let T : Machine (m + 1) := fun i a =>
    let (mark, dir, next) := M (invFun number i) a
    (mark, dir, next.map number)
  have hT (q a) : T (number q) a = ((M q a).1, (M q a).2.1, (M q a).2.2.map number) := by
    simp only [T, leftInverse_invFun inj q]
  obtain ⟨c, reach, same⟩ : ∃ c, Macro.Reach T ⟨some 0, [], false, []⟩ c ∧ Same number c d := by
    clear halted hA
    induction h with
    | refl => exact ⟨_, ⟨0, rfl⟩, zero ▸ same_blank number start⟩
    | tail _ e ih =>
      obtain ⟨c, reach, same⟩ := ih
      exact ⟨_, reach.trans ⟨1, rfl⟩, e ▸ same.step hT⟩
  refine ⟨T, ?_⟩
  rw [Macro.score_eq_of_reach reach (by rw [same.state, halted]; rfl)]
  exact same.card_le_ones A hA

/-! ### The counting machine -/

/-- What the machine is doing with the current state of M in mind. -/
inductive Phase
  | tick | skipRight | seek | skipLeft | home | act | back | back'
  deriving DecidableEq

open Phase

instance : Fintype Phase :=
  ⟨{tick, skipRight, seek, skipLeft, home, act, back, back'}, fun a => by cases a <;> decide⟩

/-- The states tick, seek, home and back read count bits, and the other ones read data bits. -/
def table (M : Machine n) : Table (Phase × Fin n)
  | (tick, q), false => (true, true, some (act, q))
  | (tick, q), true => (false, true, some (skipRight, q))
  | (skipRight, q), a => (a, true, some (seek, q))
  | (seek, q), true => (true, true, some (skipRight, q))
  | (seek, q), false => (true, false, some (skipLeft, q))
  | (skipLeft, q), a => (a, false, some (home, q))
  | (home, q), true => (true, false, some (skipLeft, q))
  | (home, q), false => (true, true, some (act, q))
  | (act, q), a =>
    let (mark, rightward, next) := M q a
    (mark, rightward, next.map ((if rightward then tick else back), ·))
  | (back, q), a => (a, false, some (back', q))
  | (back', q), a => (a, false, some (tick, q))

/-- The tape with count marks in the blocks of S and with the data f. -/
def weave (S : Finset ℤ) (f : ℤ → Bool) (i : ℤ) : Bool :=
  if i % 2 = 0 then decide (i / 2 ∈ S) else f (i / 2)

@[simp] theorem weave_count (S : Finset ℤ) (f : ℤ → Bool) (p : ℤ) :
    weave S f (2 * p) = decide (p ∈ S) := by
  simp [weave]

@[simp] theorem weave_data (S : Finset ℤ) (f : ℤ → Bool) (p : ℤ) :
    weave S f (2 * p + 1) = f p := by
  rw [weave, ite_eq_right (by omega), show (2 * p + 1) / 2 = p by omega]

theorem update_mark (S : Finset ℤ) (f : ℤ → Bool) (p : ℤ) :
    update (weave S f) (2 * p) true = weave (insert p S) f := by
  funext i
  by_cases e : i = 2 * p
  · simp [e]
  · rw [update_of_ne e, weave, weave]
    split
    · simp [show i / 2 ≠ p by omega]
    · rfl

theorem update_erase (S : Finset ℤ) (f : ℤ → Bool) (p : ℤ) :
    update (weave S f) (2 * p) false = weave (S.erase p) f := by
  funext i
  by_cases e : i = 2 * p
  · simp [e]
  · rw [update_of_ne e, weave, weave]
    split
    · simp [show i / 2 ≠ p by omega]
    · rfl

theorem update_data (S : Finset ℤ) (f : ℤ → Bool) (p : ℤ) (a : Bool) :
    update (weave S f) (2 * p + 1) a = weave S (update f p a) := by
  funext i
  by_cases e : i = 2 * p + 1
  · simp [e]
  · rw [update_of_ne e, weave, weave]
    split
    · rfl
    · rw [update_of_ne (by omega)]

variable (M : Machine n) (q : Fin n) (S : Finset ℤ) (f : ℤ → Bool) (p : ℤ)

/-- Go right over marked count bits. -/
theorem seek_run (k : ℕ) (marked : ∀ i < k, p + i ∈ S) :
    Run (table M) ⟨some (seek, q), 2 * p, weave S f⟩ ⟨some (seek, q), 2 * (p + k), weave S f⟩ := by
  induction k with
  | zero => simpa using .refl
  | succ k ih =>
    have here := marked k k.lt_succ_self
    refine (ih fun i hi => marked i (by omega)).trans (.head (b :=
      ⟨some (skipRight, q), 2 * (p + k) + 1, weave S f⟩) ?_ (.single ?_))
    · simp [move, table, here, update_mark]
    · simp [move, table, update_data]
      ring

/-- Go left over marked count bits. -/
theorem home_run (k : ℕ) (marked : ∀ i < k, p - i ∈ S) :
    Run (table M) ⟨some (home, q), 2 * p, weave S f⟩ ⟨some (home, q), 2 * (p - k), weave S f⟩ := by
  induction k with
  | zero => simpa using .refl
  | succ k ih =>
    have here := marked k k.lt_succ_self
    refine (ih fun i hi => marked i (by omega)).trans (.head (b :=
      ⟨some (skipLeft, q), 2 * (p - k - 1) + 1, weave S f⟩) ?_ (.single ?_))
    · simp [move, table, here, update_mark]
      ring
    · simp [move, table, update_data]
      ring

/-- One more count mark, and the head comes back to its block. -/
theorem tick_run : ∃ j ∉ S, Run (table M) ⟨some (tick, q), 2 * p, weave S f⟩
    ⟨some (act, q), 2 * p + 1, weave (insert j S) f⟩ := by
  by_cases here : p ∈ S
  · -- The first block to the right without a count mark.
    have free : ∃ k : ℕ, p + 1 + k ∉ S := by
      by_contra all
      push Not at all
      exact Set.infinite_univ (Set.Finite.of_injOn (f := fun k : ℕ => p + 1 + k) (t := S)
        (fun k _ => all k) (fun a _ b _ e => by simpa using e) S.finite_toSet)
    classical
    obtain ⟨k, blank, first⟩ : ∃ k : ℕ, p + 1 + k ∉ S ∧ ∀ i < k, p + 1 + i ∈ S :=
      ⟨Nat.find free, Nat.find_spec free, fun i hi => not_not.mp (Nat.find_min free hi)⟩
    refine ⟨p + 1 + k, blank, ?_⟩
    have there := seek_run M q (S.erase p) f (p + 1) k fun i hi =>
      Finset.mem_erase.mpr ⟨by omega, first i hi⟩
    have return_ := home_run M q (insert (p + 1 + k) (S.erase p)) f (p + k) k fun i hi =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, by
        have := first (k - 1 - i) (by omega)
        rwa [show p + 1 + ((k - 1 - i : ℕ) : ℤ) = p + k - i by omega] at this⟩)
    rw [show p + k - k = p by ring] at return_
    have restore : insert p (insert (p + 1 + (k : ℤ)) (S.erase p)) = insert (p + 1 + (k : ℤ)) S := by
      rw [Finset.insert_comm, Finset.insert_erase here]
    refine .head (b := ⟨some (skipRight, q), 2 * p + 1, weave (S.erase p) f⟩) ?_ <|
      .head (b := ⟨some (seek, q), 2 * (p + 1), weave (S.erase p) f⟩) ?_ <|
      there.trans <| .head (b := ⟨some (skipLeft, q), 2 * (p + k) + 1,
        weave (insert (p + 1 + k) (S.erase p)) f⟩) ?_ <|
      .head (b := ⟨some (home, q), 2 * (p + k), weave (insert (p + 1 + k) (S.erase p)) f⟩) ?_ <|
      return_.trans <| .single ?_
    · simp [move, table, here, update_erase]
    · simp [move, table, update_data]
      ring
    · simp [move, table, blank, update_mark]
      ring
    · simp [move, table, update_data]
    · have ne : p ≠ p + 1 + k := by omega
      simp [move, table, ne, update_mark, restore]
  · exact ⟨p, here, .single (by simp [move, table, here, update_mark])⟩

/-- The simulated step itself. -/
theorem act_run : ∃ x, Run (table M) ⟨some (act, q), 2 * p + 1, weave S f⟩
      ⟨(move M ⟨some q, p, f⟩).state.map (tick, ·), x, weave S (move M ⟨some q, p, f⟩).tape⟩ ∧
    ((move M ⟨some q, p, f⟩).state ≠ none → x = 2 * (move M ⟨some q, p, f⟩).pos) := by
  rcases e : M q (f p) with ⟨mark, dir, next⟩
  cases next with
  | none => exact ⟨_, .single (by simp [move, table, e, update_data]; rfl), by simp [move, e]⟩
  | some r =>
    refine ⟨_, ?_, fun _ => rfl⟩
    cases dir with
    | true =>
      refine .single ?_
      simp [move, table, e, update_data]
      ring
    | false =>
      refine .head (b := ⟨some (back, r), 2 * p, weave S (update f p mark)⟩) ?_ <|
        .head (b := ⟨some (back', r), 2 * (p - 1) + 1, weave S (update f p mark)⟩) ?_ <| .single ?_
      · simp [move, table, e, update_data]
      · simp [move, table, -weave_count]
        ring
      · simp [move, table, e, -weave_data]

/-- After t steps of M there are t count marks. -/
theorem simulation (M : Machine (n + 1)) (t : ℕ) (running : ∀ j < t, (run M 0 j).state ≠ none) :
    ∃ (S : Finset ℤ) (d : Cfg (Fin (n + 1))) (x : ℤ), S.card = t ∧ Same id (run M 0 t) d ∧
      Run (table M) ⟨some (tick, 0), 0, fun _ => false⟩ ⟨d.state.map (tick, ·), x, weave S d.tape⟩ ∧
      (d.state ≠ none → x = 2 * d.pos) := by
  induction t with
  | zero =>
    have blank : weave ∅ (fun _ => false) = fun _ => false := by funext i; simp [weave]
    exact ⟨∅, ⟨some 0, 0, fun _ => false⟩, 0, rfl, same_blank id 0, by simpa [blank] using .refl,
      fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨S, ⟨s, p, f⟩, x, card, same, reach, pos⟩ := ih fun j hj => running j (by omega)
    cases s with
    | none => exact absurd same.state (running t t.lt_succ_self)
    | some q =>
      obtain rfl := pos (Option.some_ne_none q)
      obtain ⟨j, new, tick⟩ := tick_run M q S f p
      obtain ⟨x, act, pos⟩ := act_run M q (insert j S) f p
      exact ⟨insert j S, move M ⟨some q, p, f⟩, x, by rw [Finset.card_insert_of_notMem new, card],
        same.step (by simp), reach.trans (tick.trans act), pos⟩

/-- If M has n + 1 states and halts after exactly t steps, then some machine with 8(n + 1) or more
states halts with at least t ones. -/
theorem exists_score_ge_time (M : Machine (n + 1)) {t m : ℕ} (large : 8 * (n + 1) ≤ m + 1)
    (running : ∀ j < t, (run M 0 j).state ≠ none) (halted : (run M 0 t).state = none) :
    ∃ T : Machine (m + 1), t ≤ score T 0 := by
  obtain ⟨S, d, x, card, same, reach, -⟩ := simulation M t running
  have stopped : d.state = none := by simpa [halted] using same.state.symm
  have states : Fintype.card (Phase × Fin (n + 1)) = 8 * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; rfl
  have := exists_score_ge (states.trans_le large) reach (by simp [stopped]) (S.image (2 * ·))
    fun i hi => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      simp [hp]
  rwa [Finset.card_image_of_injective _ (mul_right_injective₀ two_ne_zero), card] at this

end Googology.Beaver.ScoreTime
