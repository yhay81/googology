import Googology.Notation.BusyBeaver
import Mathlib.Data.Fintype.EquivFin

/-!
# A verified search through small Turing machines

There are too many `n`-state tables to try one by one, but most of their entries are never read.
The search starts from an empty partial table on the blank tape and simulates. Only when the
machine reads an entry that is not filled in yet does it branch over the possible entries. A halting
entry ends the branch, and the number of steps and marks is checked there.

A branch that is still running when the time is up has to be proved nonhalting. Read each half of
the tape, from the far end towards the head, with a finite automaton. A configuration then has a
finite shadow: the machine state, the scanned bit and the two automaton states. A move pushes a bit
on one half, which is a step of its automaton. It also pops a bit from the other half, which undoes a
step of the other automaton. The earlier state is not determined by the later one, so we collect
all automaton steps that ever occur and allow every collected step that ends in the right state.
If a finite set of shadows contains the start, is closed under these moves and never meets an entry
that is not filled in, the machine runs forever. The set is found by an exploration about which
nothing is proved. Only the final check that it is closed matters.
-/

namespace Googology.Beaver.Search

/-! ### Halting within bounds -/

/-- The configuration `t` moves after `c`. -/
def after (M : Machine n) (c : Config n) (t : ℕ) : Config n := (step M)^[t] c

/-- From `c` the machine runs forever, or it halts within `t` moves with at most `S` ones. -/
def Bounded (M : Machine n) (t S : ℕ) (c : Config n) : Prop :=
  (∀ u, (after M c u).state ≠ none) ∨
    ∃ u ≤ t, (after M c u).state = none ∧ ones (after M c u) ≤ S

/-- The blank tape in state `q`. -/
def blank (q : Fin n) : Config n := ⟨some q, [], false, []⟩

theorem run_eq_after (M : Machine n) (q : Fin n) (t : ℕ) : run M q t = after M (blank q) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, after, after, Function.iterate_succ_apply']

theorem Bounded.of_step {M : Machine n} {c : Config n} (active : c.state ≠ none)
    (h : Bounded M t S (step M c)) : Bounded M (t + 1) S c := by
  rcases h with h | ⟨u, hu, h⟩
  · refine .inl fun u => ?_
    cases u with
    | zero => exact active
    | succ u => exact h u
  · exact .inr ⟨u + 1, by omega, h⟩

/-- A maximum is found by a common bound and one competitor that reaches it. -/
theorem sup_eq_of_winner [Fintype α] {f : α → ℕ} (upper : ∀ x, f x ≤ v) (winner : α)
    (wins : f winner = v) : Finset.univ.sup f = v :=
  le_antisymm (Finset.sup_le fun x _ => upper x) (wins ▸ Finset.le_sup (Finset.mem_univ winner))

/-! ### Partial tables -/

/-- What to print, whether to move right, and the next state. -/
abbrev Action := Bool × Bool × ℕ

/-- A partial table. States are plain numbers, which the kernel handles quickly. -/
abbrev Table := ℕ → Bool → Option Action

def same (a b : Bool) : Bool := bif a then b else !b

def Table.fill (T : Table) (q : ℕ) (s : Bool) (a : Action) : Table := fun q' s' =>
  bif Nat.beq q' q && same s s' then some a else T q' s'

/-- The entry of `M` at `(q, s)` is the nonhalting action `a`. -/
def Does (M : Machine n) (q : Fin n) (s : Bool) (a : Action) : Prop :=
  ∃ p : Fin n, M q s = (a.1, a.2.1, some p) ∧ a.2.2 = p

/-- `M` agrees with every entry of the partial table. -/
def Table.Fits (T : Table) (M : Machine n) : Prop :=
  ∀ (q : Fin n) s a, T q s = some a → Does M q s a

theorem Table.Fits.empty (M : Machine n) : Table.Fits (fun _ _ => none) M :=
  fun _ _ _ h => nomatch h

theorem same_iff {a b : Bool} : same a b = true ↔ a = b := by cases a <;> cases b <;> decide

theorem Table.Fits.fill {T : Table} {M : Machine n} (h : T.Fits M) {q : Fin n} {s : Bool}
    {a : Action} (ha : Does M q s a) : (T.fill q s a).Fits M := by
  intro q' s' a' h'
  by_cases e : q' = q ∧ s = s'
  · obtain ⟨rfl, rfl⟩ := e
    have : same s s = true := same_iff.2 rfl
    simp only [Table.fill, Nat.beq_refl, this, Bool.and_self, Bool.cond_true, Option.some.injEq] at h'
    exact h' ▸ ha
  · have : (Nat.beq q' q && same s s') = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, same_iff, Nat.beq_eq, Fin.val_inj]
      exact e
    rw [Table.fill, this] at h'
    exact h q' s' a' h'

/-! ### Closed sets of shadows -/

/-- An automaton that reads half a tape. Its states are numbers, taken modulo 16 by `next`. -/
abbrev Dfa := ℕ → Bool → ℕ

/-- An automaton step: reading `bit` in state `below` gives `above`. -/
structure Push where
  (below : ℕ) (bit : Bool) (above : ℕ)

/-- A machine state, two automaton states and the scanned bit, packed in one number. -/
def cell (q x : ℕ) (s : Bool) (y : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 2 q) s.toNat) 16) x) 16) y

def leftOf (c : ℕ) : ℕ := Nat.mod (Nat.div c 16) 16
def rightOf (c : ℕ) : ℕ := Nat.mod c 16

/-- The table entry that the shadow `c` reads. -/
def Table.entry (T : Table) (c : ℕ) : Option Action :=
  T (Nat.div c 512) (Nat.beq (Nat.mod (Nat.div c 256) 2) 1)

/-- Finite sets of numbers are the binary digits of one number. -/
def has (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1
def put (m i : ℕ) : ℕ := Nat.lor m (Nat.shiftLeft 1 i)

def next (δ : Dfa) (x : ℕ) (b : Bool) : ℕ := Nat.mod (δ x b) 16

def pushed (P : List Push) (x : ℕ) (b : Bool) (y : ℕ) : Bool :=
  P.any fun e => Nat.beq e.below x && same e.bit b && Nat.beq e.above y

/-- The action pushes a collected step, and every collected step it can undo leads into `m`. -/
def closedAt (δ ε : Dfa) (m : ℕ) (P R : List Push) (x y : ℕ) : Option Action → Bool
  | none => false
  | some (w, true, p) => pushed P x w (next δ x w) &&
      R.all fun e => !Nat.beq e.above y || has m (cell p (next δ x w) e.bit e.below)
  | some (w, false, p) => pushed R y w (next ε y w) &&
      P.all fun e => !Nat.beq e.above x || has m (cell p e.below e.bit (next ε y w))

def closed (T : Table) (δ ε : Dfa) (C : List ℕ) (P R : List Push) : Bool :=
  pushed P 0 false 0 && pushed R 0 false 0 && has (C.foldl put 0) 0 &&
    C.all fun c => closedAt δ ε (C.foldl put 0) P R (leftOf c) (rightOf c) (T.entry c)

/-- What remains of an exploration, given the shadows to visit, all shadows, and those as a set. -/
abbrev Rest := List ℕ → List ℕ → ℕ → Bool

/-- Add the shadows `g x b` for all collected steps `(x, b)` that end in `y`. -/
def addAll (y : ℕ) (g : ℕ → Bool → ℕ) (k : Rest) : List Push → Rest
  | [], stack, C, m => k stack C m
  | e :: P, stack, C, m =>
    bif Nat.beq e.above y && !has m (g e.below e.bit) then
      addAll y g k P (g e.below e.bit :: stack) (g e.below e.bit :: C) (put m (g e.below e.bit))
    else addAll y g k P stack C m

/-- Collect shadows and automaton steps until they are closed. -/
def explore (T : Table) (δ ε : Dfa) : ℕ → List Push → List Push → Rest
  | 0, _, _, _, _, _ => false
  | f + 1, P, R, [], C, m => closed T δ ε C P R || explore T δ ε f P R C C m
  | f + 1, P, R, c :: stack, C, m =>
    match T.entry c with
    | none => false
    | some (w, true, p) =>
      addAll (rightOf c) (fun y b => cell p (next δ (leftOf c) w) b y)
        (explore T δ ε f (bif pushed P (leftOf c) w (next δ (leftOf c) w) then P
          else ⟨leftOf c, w, next δ (leftOf c) w⟩ :: P) R) R stack C m
    | some (w, false, p) =>
      addAll (leftOf c) (fun x b => cell p x b (next ε (rightOf c) w))
        (explore T δ ε f P (bif pushed R (rightOf c) w (next ε (rightOf c) w) then R
          else ⟨rightOf c, w, next ε (rightOf c) w⟩ :: R)) P stack C m

/-- With these automata the search finds a closed set of shadows. -/
def trapped (T : Table) (δ ε : Dfa) : Bool :=
  explore T δ ε 1000 [⟨0, false, 0⟩] [⟨0, false, 0⟩] [0] [0] 1

/-- The automaton that remembers the last `n` bits. -/
def lastBits (n : ℕ) : Dfa := fun x b => Nat.mod (Nat.add (Nat.mul 2 x) b.toNat) (Nat.pow 2 n)

/-- The automaton given by the list of its successors, first state and first bit first. -/
def listed (l : List ℕ) : Dfa := fun x b => l.getD (Nat.add (Nat.mul 2 x) b.toNat) 0

/-- Pairs of automata that are enough for three states. -/
def automata : List (Dfa × Dfa) := [(lastBits 2, lastBits 2), (lastBits 3, lastBits 3),
  (listed [0,1,2,0,1,1], listed [0,1,2,0,1,1]),
  (listed [0,1,2,3,2,3,1,3], listed [0,1,2,3,1,1,2,3]),
  (listed [0,1,2,3,3,3,2,1], listed [0,1,2,3,1,1,2,3]),
  (listed [0,1,2,3,1,1,2,3], listed [0,1,2,3,2,3,1,1]),
  (listed [0,1,0,2,1,1], listed [0,1,0,2,2,1]),
  (listed [0,1,2,3,1,1,2,3], listed [0,1,2,1,1,3,3,1]),
  (listed [0,1,2,3,2,1,2,3], listed [0,1,2,3,2,3,1,3]),
  (listed [0,1,2,3,4,3,2,3,4,3], listed [0,1,0,2,0,2]),
  (listed [0,1,0,2,0,2], listed [0,1,2,3,4,3,2,3,4,3])]

/-! ### A closed set traps the machine -/

/-- The automaton state after reading half a tape, whose nearest square comes first. -/
def read (δ : Dfa) : List Bool → ℕ
  | [] => 0
  | b :: l => next δ (read δ l) b

/-- Every automaton step on this half of the tape has been collected. -/
def Collected (δ : Dfa) (P : List Push) : List Bool → Prop
  | [] => True
  | b :: l => ⟨read δ l, b, read δ (b :: l)⟩ ∈ P ∧ Collected δ P l

theorem read_lt (δ : Dfa) (l : List Bool) : read δ l < 16 := by
  cases l with
  | nil => exact Nat.zero_lt_succ _
  | cons b l => exact Nat.mod_lt _ (by decide)

theorem Collected.pop {δ : Dfa} {P : List Push} (start : ⟨0, false, 0⟩ ∈ P) {l : List Bool}
    (h : Collected δ P l) :
    ⟨read δ l.tail, l.headD false, read δ l⟩ ∈ P ∧ Collected δ P l.tail := by
  cases l with
  | nil => exact ⟨start, trivial⟩
  | cons b l => exact h

theorem pushed_iff {P : List Push} {x : ℕ} {b : Bool} {y : ℕ} :
    pushed P x b y = true ↔ ⟨x, b, y⟩ ∈ P := by
  simp only [pushed, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, same_iff]
  constructor
  · rintro ⟨⟨x', b', y'⟩, he, ⟨rfl, rfl⟩, rfl⟩
    exact he
  · exact fun h => ⟨_, h, ⟨rfl, rfl⟩, rfl⟩

theorem has_iff {m i : ℕ} : has m i = true ↔ m.testBit i = true := by
  change Nat.beq (m >>> i % 2) 1 = true ↔ _
  simp [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]

theorem mem_of_has {C : List ℕ} {c : ℕ} (h : has (C.foldl put 0) c = true) : c ∈ C := by
  suffices ∀ m, (C.foldl put m).testBit c = true → m.testBit c = true ∨ c ∈ C by
    simpa using this 0 (has_iff.1 h)
  clear h
  induction C with
  | nil => exact fun m h => .inl h
  | cons d C ih =>
    intro m h
    rcases ih _ h with h | h
    · have : (m ||| 1 <<< d).testBit c = true := h
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at this
      rcases this with h | rfl
      · exact .inl h
      · exact .inr (List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem cell_eq (q x : ℕ) (s : Bool) (y : ℕ) :
    cell q x s y = ((2 * q + s.toNat) * 16 + x) * 16 + y := rfl

theorem entry_cell (T : Table) (q : ℕ) {x y : ℕ} (s : Bool) (hx : x < 16) (hy : y < 16) :
    T.entry (cell q x s y) = T q s ∧ leftOf (cell q x s y) = x ∧ rightOf (cell q x s y) = y := by
  have hs := s.toNat_lt
  have h1 : cell q x s y / 512 = q := by rw [cell_eq]; omega
  have h2 : cell q x s y / 256 % 2 = s.toNat := by rw [cell_eq]; omega
  have h3 : cell q x s y / 16 % 16 = x := by rw [cell_eq]; omega
  have h4 : cell q x s y % 16 = y := by rw [cell_eq]; omega
  refine ⟨?_, h3, h4⟩
  change T (cell q x s y / 512) (Nat.beq (cell q x s y / 256 % 2) 1) = T q s
  rw [h1, h2]
  cases s <;> rfl

/-- The shadow of the configuration is in the set `m`. -/
def Shadowed (δ ε : Dfa) (m : ℕ) (P R : List Push) (c : Config n) : Prop :=
  ∃ q : Fin n, c.state = some q ∧ has m (cell q (read δ c.left) c.scan (read ε c.right)) = true ∧
    Collected δ P c.left ∧ Collected ε R c.right

theorem closed_step {T : Table} {δ ε : Dfa} {C : List ℕ} {P R : List Push}
    (h : closed T δ ε C P R = true) {M : Machine n} (fits : T.Fits M) {c : Config n}
    (hc : Shadowed δ ε (C.foldl put 0) P R c) :
    Shadowed δ ε (C.foldl put 0) P R (step M c) := by
  obtain ⟨state, l, s, r⟩ := c
  obtain ⟨q, rfl, hm, hl, hr⟩ := hc
  simp only [closed, Bool.and_eq_true, pushed_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨hP, hR⟩, -⟩, h⟩ := h
  obtain ⟨e1, e2, e3⟩ := entry_cell T q s (read_lt δ l) (read_lt ε r)
  have h := h _ (mem_of_has hm)
  rw [e1, e2, e3] at h
  match ha : T q s with
  | none => simp [ha, closedAt] at h
  | some (w, true, p) =>
    obtain ⟨p, hM, rfl⟩ := fits q s _ ha
    simp only [ha, closedAt, Bool.and_eq_true, pushed_iff, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    obtain ⟨pop, tail⟩ := hr.pop hR
    simp only [step, hM]
    exact ⟨p, rfl, (h.2 _ pop).resolve_left (not_not.2 rfl), ⟨h.1, hl⟩, tail⟩
  | some (w, false, p) =>
    obtain ⟨p, hM, rfl⟩ := fits q s _ ha
    simp only [ha, closedAt, Bool.and_eq_true, pushed_iff, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    obtain ⟨pop, tail⟩ := hl.pop hP
    simp only [step, hM]
    exact ⟨p, rfl, (h.2 _ pop).resolve_left (not_not.2 rfl), tail, h.1, hr⟩

/-- Adding shadows ends with a call of the continuation. -/
theorem addAll_end {y : ℕ} {g : ℕ → Bool → ℕ} {k : Rest} (P : List Push) :
    ∀ {stack C : List ℕ} {m : ℕ}, addAll y g k P stack C m = true →
      ∃ stack C m, k stack C m = true := by
  induction P with
  | nil => exact fun h => ⟨_, _, _, h⟩
  | cons e P ih =>
    intro stack C m h
    rw [addAll, Bool.cond_eq_ite] at h
    split at h
    · exact ih h
    · exact ih h

theorem closed_of_explore {T : Table} {δ ε : Dfa} (f : ℕ) :
    ∀ {P R : List Push} {stack C : List ℕ} {m : ℕ}, explore T δ ε f P R stack C m = true →
      ∃ C P R, closed T δ ε C P R = true := by
  induction f with
  | zero => exact fun h => by simp [explore] at h
  | succ f ih =>
    intro P R stack C m h
    cases stack with
    | nil =>
      rw [explore, Bool.or_eq_true] at h
      exact h.elim (fun h => ⟨_, _, _, h⟩) ih
    | cons c stack =>
      rw [explore] at h
      split at h
      · contradiction
      · obtain ⟨_, _, _, h⟩ := addAll_end _ h
        exact ih h
      · obtain ⟨_, _, _, h⟩ := addAll_end _ h
        exact ih h

theorem trapped_sound {T : Table} {δ ε : Dfa} (h : trapped T δ ε = true) {M : Machine n}
    (fits : T.Fits M) (q : Fin n) (hq : (q : ℕ) = 0) (t : ℕ) :
    (after M (blank q) t).state ≠ none := by
  obtain ⟨C, P, R, h⟩ := closed_of_explore _ h
  have start : has (C.foldl put 0) 0 = true := by
    simp only [closed, Bool.and_eq_true] at h
    exact h.1.2
  have inv : Shadowed δ ε (C.foldl put 0) P R (after M (blank q) t) := by
    induction t with
    | zero => exact ⟨q, rfl, by rw [hq]; exact start, trivial, trivial⟩
    | succ t ih =>
      rw [after, Function.iterate_succ_apply']
      exact closed_step h fits ih
  obtain ⟨p, hp, -⟩ := inv
  simp [hp]

/-! ### The search -/

/-- Every entry of the first `n` states is filled in. -/
def full (n : ℕ) (T : Table) : Bool :=
  (List.range n).all fun q => (T q false).isSome && (T q true).isSome

/-- Continue with the state and tape after an action. -/
def move (k : ℕ → List Bool → Bool → List Bool → Bool) (l r : List Bool) : Action → Bool
  | (w, true, p) => k p (w :: l) (r.headD false) r.tail
  | (w, false, p) => k p l.tail (l.headD false) (w :: r)

/-- All nonhalting actions of an `n`-state machine. -/
def actions (n : ℕ) : List Action :=
  (List.range n).flatMap fun p =>
    [(false, false, p), (false, true, p), (true, false, p), (true, true, p)]

/-- The table was just filled in with `a`. Either it cannot halt or the search goes on. -/
def child (n : ℕ) (k : Table → ℕ → List Bool → Bool → List Bool → Bool) (l r : List Bool)
    (T : Table) (a : Action) : Bool :=
  full n T || trapped T (lastBits 1) (lastBits 1) || move (k T) l r a

/-- Every completion of `T` that is in state `q` on the tape `l`, `s`, `r` now halts within `t` more
moves with at most `S` ones, or never. -/
def search (n S : ℕ) : ℕ → Table → ℕ → List Bool → Bool → List Bool → Bool
  | 0, T, _, _, _, _ => automata.any fun p => trapped T p.1 p.2
  | t + 1, T, q, l, s, r =>
    match T q s with
    | some a => move (search n S t T) l r a
    | none => Nat.ble (l.count true + r.count true + 1) S &&
        (actions n).all fun a => child n (search n S t) l r (T.fill q s a) a

/-! ### Soundness of the search -/

theorem ones_step_le {M : Machine n} {q : Fin n} {l : List Bool} {s : Bool} {r : List Bool}
    {w d : Bool} {p : Option (Fin n)} (h : M q s = (w, d, p)) :
    ones (step M ⟨some q, l, s, r⟩) ≤ l.count true + r.count true + 1 := by
  cases d
  · cases l with
    | nil => cases w <;> simp [step, h, ones]
    | cons a l => cases a <;> cases w <;> simp [step, h, ones] <;> omega
  · cases r with
    | nil => cases w <;> simp [step, h, ones]
    | cons a r => cases a <;> cases w <;> simp [step, h, ones] <;> omega

theorem full_sound {T : Table} (h : full n T = true) {M : Machine n} (fits : T.Fits M)
    (q : Fin n) (t : ℕ) : (after M (blank q) t).state ≠ none := by
  induction t with
  | zero => simp [after, blank]
  | succ t ih =>
    rw [after, Function.iterate_succ_apply']
    change (step M (after M (blank q) t)).state ≠ none
    generalize after M (blank q) t = c at ih
    obtain ⟨state, l, s, r⟩ := c
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 ih
    simp only [full, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
    have : (T p s).isSome = true := by
      cases s
      · exact (h p p.isLt).1
      · exact (h p p.isLt).2
    obtain ⟨⟨w, d, _⟩, ha⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨p', hM, -⟩ := fits p s _ ha
    cases d <;> simp [step, hM]

/-- What the search claims about the configuration it stands at. -/
def Settled (n t S : ℕ) (T : Table) (q : ℕ) (l : List Bool) (s : Bool) (r : List Bool) : Prop :=
  ∀ (M : Machine n) (start p : Fin n), T.Fits M → (start : ℕ) = 0 → (p : ℕ) = q →
    (∃ u, after M (blank start) u = ⟨some p, l, s, r⟩) → Bounded M t S ⟨some p, l, s, r⟩

theorem Bounded.of_forever {M : Machine n} {b c : Config n}
    (h : ∀ t, (after M b t).state ≠ none) (reached : ∃ u, after M b u = c) : Bounded M t S c := by
  obtain ⟨u, rfl⟩ := reached
  refine .inl fun v => ?_
  rw [after, after, ← Function.iterate_add_apply]
  exact h _

theorem move_sound {k : ℕ → List Bool → Bool → List Bool → Bool} {T : Table}
    (hk : ∀ {q l s r}, k q l s r = true → Settled n t S T q l s r) {a : Action}
    {l r : List Bool} (h : move k l r a = true) {M : Machine n} {start p : Fin n} {s : Bool}
    (fits : T.Fits M) (h0 : (start : ℕ) = 0) (does : Does M p s a)
    (reached : ∃ u, after M (blank start) u = ⟨some p, l, s, r⟩) :
    Bounded M (t + 1) S ⟨some p, l, s, r⟩ := by
  obtain ⟨u, hu⟩ := reached
  have hu : after M (blank start) (u + 1) = step M ⟨some p, l, s, r⟩ := by
    rw [after, Function.iterate_succ_apply']
    exact congrArg (step M) hu
  obtain ⟨p', hM, hp'⟩ := does
  refine .of_step (by simp) ?_
  obtain ⟨w, d, _⟩ := a
  obtain rfl := hp'
  cases d <;> simp only [step, hM] at hu ⊢ <;>
    exact hk h M start p' fits h0 rfl ⟨_, hu⟩

theorem child_sound {k : Table → ℕ → List Bool → Bool → List Bool → Bool} {T : Table}
    (hk : ∀ {q l s r}, k T q l s r = true → Settled n t S T q l s r) {a : Action}
    {l r : List Bool} (h : child n k l r T a = true) {M : Machine n} {start p : Fin n} {s : Bool}
    (fits : T.Fits M) (h0 : (start : ℕ) = 0) (does : Does M p s a)
    (reached : ∃ u, after M (blank start) u = ⟨some p, l, s, r⟩) :
    Bounded M (t + 1) S ⟨some p, l, s, r⟩ := by
  simp only [child, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .of_forever (full_sound h fits start) reached
  · exact .of_forever (trapped_sound h fits start h0) reached
  · exact move_sound hk h fits h0 does reached

theorem mem_actions (w d : Bool) (p : Fin n) : (w, d, (p : ℕ)) ∈ actions n := by
  refine List.mem_flatMap.2 ⟨p, List.mem_range.2 p.isLt, ?_⟩
  cases w <;> cases d <;> simp

theorem search_sound (t : ℕ) : ∀ {T : Table} {q : ℕ} {l : List Bool} {s : Bool} {r : List Bool},
    search n S t T q l s r = true → Settled n t S T q l s r := by
  induction t with
  | zero =>
    intro T q l s r h M start p fits h0 hp reached
    obtain ⟨a, -, h⟩ := List.any_eq_true.1 h
    exact .of_forever (trapped_sound h fits start h0) reached
  | succ t ih =>
    rintro T _ l s r h M start p fits h0 rfl reached
    rw [search] at h
    split at h
    · next a ha => exact move_sound ih h fits h0 (fits p s a ha) reached
    · rw [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨w, d, p', hM⟩ : ∃ w d p', M p s = (w, d, p') := ⟨_, _, _, rfl⟩
      cases p' with
      | none =>
        refine .inr ⟨1, by omega, ?_, (ones_step_le hM).trans (Nat.le_of_ble_eq_true h.1)⟩
        cases d <;> simp [after, step, hM]
      | some p' =>
        have does : Does M p s (w, d, (p' : ℕ)) := ⟨p', hM, rfl⟩
        exact child_sound ih (h.2 _ (mem_actions w d p')) (fits.fill does) h0 does reached

end Googology.Beaver.Search
