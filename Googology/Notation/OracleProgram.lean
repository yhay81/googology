import Googology.Notation.OracleTable
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# Counter programs with an oracle, on one two-symbol tape

A program works on registers that hold natural numbers and on one further number, the question. It
can ask the oracle about the question and raise the question by one, but it can never lower it.

On the tape, the head rests at a home square that holds a one. The question stands to the right of
it in binary, lowest digit first, so a query from the square after home reads the question and
nothing else. The registers are to the left. With w registers the squares there are divided into
blocks of w + 1. The square at distance j + 1 in block i holds a one if i is less than register j.
The multiples of w + 1 stay blank, which lets the head find its way back home.
-/

namespace Googology.OracleProgram

open OracleBeaver OracleTable

/-! ### Programs -/

/-- Programs with registers numbered by natural numbers. The command `loop j c` repeats the
following as long as register j is positive: lower it by one and run c. The command `tick` raises
the question by one, and `ask c` runs c if the oracle says yes to the question. -/
inductive Cmd
  | skip
  | inc (j : ℕ)
  | seq (c d : Cmd)
  | loop (j : ℕ) (c : Cmd)
  | tick
  | ask (c : Cmd)

/-- The registers and the question. -/
abbrev Store := (ℕ → ℕ) × ℕ

/-- `Exec oracle c t s s'` says that c changes the store s to s' and carries out t increments. -/
inductive Exec (oracle : Oracle) : Cmd → ℕ → Store → Store → Prop
  | skip (s) : Exec oracle .skip 0 s s
  | inc (j r x) : Exec oracle (.inc j) 1 (r, x) (Function.update r j (r j + 1), x)
  | seq {c d t u s₁ s₂ s₃} : Exec oracle c t s₁ s₂ → Exec oracle d u s₂ s₃ →
      Exec oracle (.seq c d) (t + u) s₁ s₃
  | done {j c r x} : r j = 0 → Exec oracle (.loop j c) 0 (r, x) (r, x)
  | loop {j c k r x t u s₂ s₃} : r j = k + 1 → Exec oracle c t (Function.update r j k, x) s₂ →
      Exec oracle (.loop j c) u s₂ s₃ → Exec oracle (.loop j c) (t + u) (r, x) s₃
  | tick (r x) : Exec oracle .tick 0 (r, x) (r, x + 1)
  | yes {c t r x s} : oracle x = true → Exec oracle c t (r, x) s → Exec oracle (.ask c) t (r, x) s
  | no {c r x} : oracle x = false → Exec oracle (.ask c) 0 (r, x) (r, x)

/-- All registers of the program are below w. -/
def Cmd.Within (w : ℕ) : Cmd → Prop
  | .skip | .tick => True
  | .inc j => j < w
  | .seq c d => c.Within w ∧ d.Within w
  | .loop j c => j < w ∧ c.Within w
  | .ask c => c.Within w

/-! ### The tape -/

/-- The tape for a store. -/
def layout (w : ℕ) (r : ℕ → ℕ) (x : ℕ) : ℤ → Bool
  | .ofNat 0 => true
  | .ofNat (m + 1) => x.testBit m
  | .negSucc p => decide ((p + 1) % (w + 1) ≠ 0 ∧ (p + 1) / (w + 1) < r ((p + 1) % (w + 1) - 1))

/-- The square at distance t in block i. -/
def square (w i t : ℕ) : ℤ := -((i * (w + 1) + t : ℕ) : ℤ)

variable {w : ℕ} {r : ℕ → ℕ} {x : ℕ}

theorem layout_home : layout w r x 0 = true := rfl

theorem layout_question (m : ℕ) : layout w r x (1 + m) = x.testBit m := by
  rw [show (1 + m : ℤ) = Int.ofNat (m + 1) by simp; omega]
  rfl

theorem reads_home (m : ℕ) : (2 * x + 1).testBit m = layout w r x (0 + m) := by
  cases m with
  | zero => simp [layout_home]
  | succ m =>
    rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega, ← layout_question (w := w) (r := r)]
    congr 1; omega

theorem layout_register {i j : ℕ} (hj : j < w) :
    layout w r x (square w i (j + 1)) = decide (i < r j) := by
  have mod : (i * (w + 1) + j + 1) % (w + 1) = j + 1 := by
    rw [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have div : (i * (w + 1) + j + 1) / (w + 1) = i := by
    rw [Nat.div_eq_iff (by omega)]; constructor <;> grind
  change decide ((i * (w + 1) + j + 1) % (w + 1) ≠ 0 ∧
    (i * (w + 1) + j + 1) / (w + 1) < r ((i * (w + 1) + j + 1) % (w + 1) - 1)) = _
  simp [mod, div]

theorem layout_track (i : ℕ) : layout w r x (square w (i + 1) 0) = false := by
  have : square w (i + 1) 0 = Int.negSucc ((i + 1) * (w + 1) - 1) := by
    have : 0 < (i + 1) * (w + 1) := by positivity
    simp only [square, Int.negSucc_eq]; omega
  rw [this, layout, Nat.sub_add_cancel (Nat.mul_pos i.succ_pos w.succ_pos)]
  simp

/-- Changing one square of a register track changes the register. -/
theorem update_layout {i j v : ℕ} {mark : Bool} (hj : j < w) (same : ∀ k ≠ i, k < v ↔ k < r j)
    (hm : mark = decide (i < v)) :
    Function.update (layout w r x) (square w i (j + 1)) mark =
      layout w (Function.update r j v) x := by
  funext z
  by_cases hz : z = square w i (j + 1)
  · subst hz
    rw [Function.update_self, layout_register hj, Function.update_self, hm]
  rw [Function.update_of_ne hz]
  match z with
  | .ofNat 0 => rfl
  | .ofNat (m + 1) => rfl
  | .negSucc p =>
    simp only [layout]
    by_cases h : (p + 1) % (w + 1) ≠ 0 ∧ (p + 1) % (w + 1) - 1 = j
    · have := Nat.div_add_mod (p + 1) (w + 1)
      rw [h.2, Function.update_self, decide_eq_decide, and_congr_right_iff]
      refine fun _ => (same _ ?_).symm
      rintro rfl
      refine hz ?_
      rw [square, Int.negSucc_eq, show j + 1 = (p + 1) % (w + 1) by omega,
        Nat.mul_comm, this]
      push_cast; rfl
    · by_cases h₀ : (p + 1) % (w + 1) = 0
      · simp [h₀]
      · rw [Function.update_of_ne fun e => h ⟨h₀, e⟩]

/-! ### Walking on the tape -/

section Walk

variable {Q : Type*} {oracle : Oracle} {M : Table Q}

/-- The states s move the head and count its moves. -/
theorem walk_runs (rightward : Bool) {s : Fin (w + 1) → Q}
    (hs : ∀ t (ht : t + 1 < w + 1) a,
      M (s ⟨t + 1, ht⟩) a = .inl (a, rightward, some (s ⟨t, by omega⟩)))
    {t : ℕ} (ht : t < w + 1) {h h' : ℤ} (f : ℤ → Bool)
    (goal : h' = if rightward then h + t else h - t) :
    Runs oracle M t (some (s ⟨t, ht⟩), h, f) (some (s 0), h', f) := by
  induction t generalizing h with
  | zero =>
    obtain rfl : h' = h := by cases rightward <;> simpa using goal
    exact .refl _
  | succ t ih =>
    refine .step (.pass (hs t ht _) rfl) (ih (by omega) ?_)
    cases rightward <;> grind

/-- The states s walk home in steps of w + 1 squares and then go to the state o. -/
structure Returns (M : Table Q) (s : Fin (w + 1) → Q) (o : Option Q) : Prop where
  walk : ∀ t (ht : t + 1 < w + 1) a, M (s ⟨t + 1, ht⟩) a = .inl (a, true, some (s ⟨t, by omega⟩))
  home : M (s 0) true = .inr (o, o)
  away : M (s 0) false = .inl (false, true, some (s (Fin.last w)))

theorem Returns.runs {s : Fin (w + 1) → Q} {o : Option Q} (hs : Returns M s o) (i t : ℕ)
    (ht : t < w + 1) : ∃ u, Runs oracle M u (some (s ⟨t, ht⟩), square w i t, layout w r x)
      (o, 0, layout w r x) := by
  have arrive (i t : ℕ) (ht : t < w + 1) : Runs oracle M t (some (s ⟨t, ht⟩), square w i t,
      layout w r x) (some (s 0), square w i 0, layout w r x) :=
    walk_runs true hs.walk ht _ (by simp [square])
  induction i generalizing t with
  | zero =>
    have home : square w 0 0 = 0 := by simp [square]
    have stop := Step.jump (oracle := oracle) (f := layout w r x) (2 * x + 1) hs.home reads_home
    exact ⟨_, (arrive 0 t ht).trans (.step (home ▸ stop) (.refl _))⟩
  | succ i ih =>
    obtain ⟨u, hu⟩ := ih w (by omega)
    refine ⟨_, (arrive (i + 1) t ht).trans (.step (.pass (rightward := true) ?_ ?_) hu)⟩
    · rw [layout_track]; exact hs.away
    · simp only [square, ite_true]; push_cast; ring

/-- The states s walk along a register track, away from home, until they find a blank. -/
structure Seeks (M : Table Q) (s : Fin (w + 1) → Q) : Prop where
  walk : ∀ t (ht : t + 1 < w + 1) a, M (s ⟨t + 1, ht⟩) a = .inl (a, false, some (s ⟨t, by omega⟩))
  next : M (s 0) true = .inl (true, false, some (s (Fin.last w)))

theorem Seeks.runs {s : Fin (w + 1) → Q} (hs : Seeks M s) {j : ℕ} (hj : j < w) (k i : ℕ)
    (hi : i + k = r j) : ∃ u, Runs oracle M u (some (s 0), square w i (j + 1), layout w r x)
      (some (s 0), square w (r j) (j + 1), layout w r x) := by
  induction k generalizing i with
  | zero => exact ⟨0, by rw [show i = r j by omega]; exact .refl _⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih (i + 1) (by omega)
    have far : Runs oracle M w (some (s (Fin.last w)), square w i (j + 1) - 1, layout w r x)
        (some (s 0), square w (i + 1) (j + 1), layout w r x) :=
      walk_runs false hs.walk (Nat.lt_succ_self w) _ (by simp [square]; ring)
    refine ⟨_, .step (.pass (rightward := false) ?_ rfl) (far.trans hu)⟩
    rw [layout_register hj, decide_eq_true (by omega)]
    exact hs.next

end Walk

/-! ### Compiling programs -/

/-- A finite machine with a state to start in. When it halts, control passes to whatever follows. -/
structure Part where
  State : Type
  [fintype : Fintype State]
  start : State
  table : Table State

attribute [instance] Part.fintype

inductive IncState (w : ℕ)
  | seek (t : Fin (w + 1))
  | back (t : Fin (w + 1))
  deriving Fintype

/-- Find the first blank of a register track, fill it and return. -/
def incTable (j : ℕ) : Table (IncState w)
  | .seek ⟨t + 1, h⟩, a => .inl (a, false, some (.seek ⟨t, by omega⟩))
  | .seek ⟨0, _⟩, true => .inl (true, false, some (.seek (Fin.last w)))
  | .seek ⟨0, _⟩, false => .inl (true, true, some (.back (Fin.ofNat _ j)))
  | .back ⟨t + 1, h⟩, a => .inl (a, true, some (.back ⟨t, by omega⟩))
  | .back ⟨0, _⟩, true => .inr (none, none)
  | .back ⟨0, _⟩, false => .inl (false, true, some (.back (Fin.last w)))

inductive LoopState (w : ℕ)
  | test (t : Fin (w + 1))
  | leave (t : Fin (w + 1))
  | seek (t : Fin (w + 1))
  | onto (t : Fin (w + 1))
  | enter (t : Fin (w + 1))
  deriving Fintype

/-- Look at the first square of a register track. If it is blank, return and halt. Otherwise find
the last mark, erase it, return and run the body. -/
def loopTable (j : ℕ) (body : Part) : Table (LoopState w ⊕ body.State)
  | .inl (.test ⟨t + 1, h⟩), a => .inl (a, false, some (.inl (.test ⟨t, by omega⟩)))
  | .inl (.test ⟨0, _⟩), true => .inl (true, false, some (.inl (.seek (Fin.last w))))
  | .inl (.test ⟨0, _⟩), false => .inl (false, true, some (.inl (.leave (Fin.ofNat _ j))))
  | .inl (.leave ⟨t + 1, h⟩), a => .inl (a, true, some (.inl (.leave ⟨t, by omega⟩)))
  | .inl (.leave ⟨0, _⟩), true => .inr (none, none)
  | .inl (.leave ⟨0, _⟩), false => .inl (false, true, some (.inl (.leave (Fin.last w))))
  | .inl (.seek ⟨t + 1, h⟩), a => .inl (a, false, some (.inl (.seek ⟨t, by omega⟩)))
  | .inl (.seek ⟨0, _⟩), true => .inl (true, false, some (.inl (.seek (Fin.last w))))
  | .inl (.seek ⟨0, _⟩), false => .inl (false, true, some (.inl (.onto (Fin.last w))))
  | .inl (.onto ⟨t + 1, h⟩), a => .inl (a, true, some (.inl (.onto ⟨t, by omega⟩)))
  | .inl (.onto ⟨0, _⟩), _ => .inl (false, true, some (.inl (.enter (Fin.ofNat _ j))))
  | .inl (.enter ⟨t + 1, h⟩), a => .inl (a, true, some (.inl (.enter ⟨t, by omega⟩)))
  | .inl (.enter ⟨0, _⟩), true => .inr (some (.inr body.start), some (.inr body.start))
  | .inl (.enter ⟨0, _⟩), false => .inl (false, true, some (.inl (.enter (Fin.last w))))
  | .inr q, a => (body.table q a).map .inr (some (.inl (.test (Fin.ofNat _ (j + 1)))))

inductive TickState
  | start | carry | back
  deriving DecidableEq

instance : Fintype TickState := ⟨{.start, .carry, .back}, fun q => by cases q <;> decide⟩

/-- Add one in binary: turn ones into zeros until a zero can become a one. -/
def tickTable : Table TickState
  | .start, a => .inl (a, true, some .carry)
  | .carry, true => .inl (false, true, some .carry)
  | .carry, false => .inl (true, false, some .back)
  | .back, false => .inl (false, false, some .back)
  | .back, true => .inr (none, none)

inductive AskState
  | start | query | no | yes
  deriving DecidableEq

instance : Fintype AskState := ⟨{.start, .query, .no, .yes}, fun q => by cases q <;> decide⟩

def askTable (body : Part) : Table (AskState ⊕ body.State)
  | .inl .start, a => .inl (a, true, some (.inl .query))
  | .inl .query, _ => .inr (some (.inl .no), some (.inl .yes))
  | .inl .no, a => .inl (a, false, none)
  | .inl .yes, a => .inl (a, false, some (.inr body.start))
  | .inr q, a => (body.table q a).map .inr none

def seqTable (first second : Part) : Table (first.State ⊕ second.State)
  | .inl q, a => (first.table q a).map .inl (some (.inr second.start))
  | .inr q, a => (second.table q a).map .inr none

/-- The machine for a program with registers below w. -/
def compile (w : ℕ) : Cmd → Part
  | .skip => ⟨Unit, (), fun _ _ => .inr (none, none)⟩
  | .inc j => ⟨IncState w, .seek (Fin.ofNat _ (j + 1)), incTable j⟩
  | .seq c d => ⟨_, .inl (compile w c).start, seqTable (compile w c) (compile w d)⟩
  | .loop j c => ⟨_, .inl (.test (Fin.ofNat _ (j + 1))), loopTable (w := w) j (compile w c)⟩
  | .tick => ⟨TickState, .start, tickTable⟩
  | .ask c => ⟨_, .inl .start, askTable (compile w c)⟩

section Correct

variable {oracle : Oracle}

/-- The machine turns the tape for one store into the tape for another in t or more steps. -/
def Part.Does (oracle : Oracle) (w : ℕ) (p : Part) (t : ℕ) (s s' : Store) : Prop :=
  ∃ u ≥ t, Runs oracle p.table u (some p.start, 0, layout w s.1 s.2) (none, 0, layout w s'.1 s'.2)

theorem ofNat_eq {t : ℕ} (ht : t < w + 1) : Fin.ofNat (w + 1) t = ⟨t, ht⟩ :=
  Fin.ext (Nat.mod_eq_of_lt ht)

/-- One step right from the square of register j leaves j squares to the track of blanks. -/
theorem square_succ (i t : ℕ) : square w i (t + 1) + 1 = square w i t := by
  simp [square]; ring

theorem inc_does {j : ℕ} (hj : j < w) :
    (compile w (.inc j)).Does oracle w 1 (r, x) (Function.update r j (r j + 1), x) := by
  have out : Runs oracle (incTable (w := w) j) (j + 1) (some (.seek ⟨j + 1, by omega⟩), 0,
      layout w r x) (some (.seek 0), square w 0 (j + 1), layout w r x) :=
    walk_runs false (fun _ _ _ => rfl) _ _ (by simp [square])
  obtain ⟨u, seek⟩ := Seeks.runs (oracle := oracle) (x := x) (M := incTable (w := w) j)
    (s := .seek) ⟨fun _ _ _ => rfl, rfl⟩ hj (r j) 0 (Nat.zero_add _)
  have fill : Step oracle (incTable (w := w) j)
      (some (.seek 0), square w (r j) (j + 1), layout w r x)
      (some (.back ⟨j, by omega⟩), square w (r j) j, layout w (Function.update r j (r j + 1)) x) := by
    have blank : layout w r x (square w (r j) (j + 1)) = false := by rw [layout_register hj]; simp
    rw [← ofNat_eq]
    exact .write (mark := true) (rightward := true) (by rw [blank]; rfl) (square_succ _ _).symm
      (update_layout hj (by omega) (by simp))
  obtain ⟨v, back⟩ := Returns.runs (oracle := oracle) (x := x) (r := Function.update r j (r j + 1))
    (M := incTable (w := w) j) (s := .back) (o := none) ⟨fun _ _ _ => rfl, rfl, rfl⟩ (r j) j
    (by omega)
  refine ⟨_, ?_, by rw [compile, ofNat_eq (by omega)]; exact (out.trans seek).trans (.step fill back)⟩
  omega

theorem loop_done {j : ℕ} {c : Cmd} (hj : j < w) (h₀ : r j = 0) :
    (compile w (.loop j c)).Does oracle w 0 (r, x) (r, x) := by
  let M := loopTable (w := w) j (compile w c)
  have out : Runs oracle M (j + 1) (some (.inl (.test ⟨j + 1, by omega⟩)), 0, layout w r x)
      (some (.inl (.test 0)), square w 0 (j + 1), layout w r x) :=
    walk_runs (s := fun t => Sum.inl (LoopState.test t)) false (fun _ _ _ => rfl) _ _ (by simp [square])
  have blank : layout w r x (square w 0 (j + 1)) = false := by rw [layout_register hj]; simp [h₀]
  have turn : Step oracle M (some (.inl (.test 0)), square w 0 (j + 1), layout w r x)
      (some (.inl (.leave ⟨j, by omega⟩)), square w 0 j, layout w r x) := by
    rw [← ofNat_eq]
    exact .pass (rightward := true) (by rw [blank]; rfl) (square_succ _ _).symm
  obtain ⟨v, back⟩ := Returns.runs (oracle := oracle) (x := x) (r := r) (M := M)
    (s := fun t => Sum.inl (LoopState.leave t)) (o := none) ⟨fun _ _ _ => rfl, rfl, rfl⟩ 0 j (by omega)
  exact ⟨_, Nat.zero_le _, by rw [compile, ofNat_eq (by omega)]; exact out.trans (.step turn back)⟩

theorem loop_step {j k t u : ℕ} {c : Cmd} {s₂ s₃ : Store} (hj : j < w) (hk : r j = k + 1)
    (body : (compile w c).Does oracle w t (Function.update r j k, x) s₂)
    (rest : (compile w (.loop j c)).Does oracle w u s₂ s₃) :
    (compile w (.loop j c)).Does oracle w (t + u) (r, x) s₃ := by
  let M := loopTable (w := w) j (compile w c)
  have out : Runs oracle M (j + 1) (some (.inl (.test ⟨j + 1, by omega⟩)), 0, layout w r x)
      (some (.inl (.test 0)), square w 0 (j + 1), layout w r x) :=
    walk_runs (s := fun t => Sum.inl (LoopState.test t)) false (fun _ _ _ => rfl) _ _ (by simp [square])
  have marked : layout w r x (square w 0 (j + 1)) = true := by rw [layout_register hj]; simp [hk]
  have blank : layout w r x (square w (r j) (j + 1)) = false := by rw [layout_register hj]; simp
  have go : Step oracle M (some (.inl (.test 0)), square w 0 (j + 1), layout w r x)
      (some (.inl (.seek (Fin.last w))), square w 0 (j + 1) - 1, layout w r x) :=
    .pass (rightward := false) (by rw [marked]; rfl) rfl
  have far : Runs oracle M w (some (.inl (.seek (Fin.last w))), square w 0 (j + 1) - 1,
      layout w r x) (some (.inl (.seek 0)), square w 1 (j + 1), layout w r x) :=
    walk_runs (s := fun t => Sum.inl (LoopState.seek t)) false (fun _ _ _ => rfl) (Nat.lt_succ_self w) _
      (by simp [square]; ring)
  obtain ⟨a, seek⟩ := Seeks.runs (oracle := oracle) (x := x) (r := r) (M := M)
    (s := fun t => Sum.inl (LoopState.seek t)) ⟨fun _ _ _ => rfl, rfl⟩ hj k 1 (by omega)
  have turn : Step oracle M (some (.inl (.seek 0)), square w (r j) (j + 1), layout w r x)
      (some (.inl (.onto (Fin.last w))), square w (r j) (j + 1) + 1, layout w r x) :=
    .pass (rightward := true) (by rw [blank]; rfl) rfl
  have near : Runs oracle M w (some (.inl (.onto (Fin.last w))), square w (r j) (j + 1) + 1,
      layout w r x) (some (.inl (.onto 0)), square w k (j + 1), layout w r x) :=
    walk_runs (s := fun t => Sum.inl (LoopState.onto t)) true (fun _ _ _ => rfl) (Nat.lt_succ_self w) _
      (by simp [square, hk]; ring)
  have erase : Step oracle M (some (.inl (.onto 0)), square w k (j + 1), layout w r x)
      (some (.inl (.enter ⟨j, by omega⟩)), square w k j, layout w (Function.update r j k) x) := by
    rw [← ofNat_eq]
    exact .write (mark := false) (rightward := true) rfl (square_succ _ _).symm
      (update_layout hj (by omega) (by simp))
  obtain ⟨b, back⟩ := Returns.runs (oracle := oracle) (x := x) (r := Function.update r j k) (M := M)
    (s := fun t => Sum.inl (LoopState.enter t)) (o := some (.inr (compile w c).start))
    ⟨fun _ _ _ => rfl, rfl, rfl⟩ k j (by omega)
  obtain ⟨t', ht, body⟩ := body
  obtain ⟨u', hu, rest⟩ := rest
  have body := body.embed (N := M) (e := .inr) (x := some (.inl (.test (Fin.ofNat _ (j + 1)))))
    fun _ _ => rfl
  refine ⟨_, ?_, by
    rw [compile, ofNat_eq (by omega)]
    exact out.trans <| .step go <| far.trans <| seek.trans <| .step turn <| near.trans <|
      .step erase <| back.trans <| body.trans rest⟩
  omega

theorem tick_does : (compile w .tick).Does oracle w 0 (r, x) (r, x + 1) := by
  let M := tickTable
  -- Adding one to y on the squares from h on, and coming back to the square before h.
  have carry (y : ℕ) : ∀ (h : ℤ) (f : ℤ → Bool), (∀ m : ℕ, f (h + m) = y.testBit m) →
      ∃ u f', Runs oracle M u (some .carry, h, f) (some .back, h - 1, f') ∧
        (∀ m : ℕ, f' (h + m) = (y + 1).testBit m) ∧ ∀ z < h, f' z = f z := by
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro h f hf
      have first := hf 0
      rw [Nat.cast_zero, add_zero, Nat.testBit_zero] at first
      have later (m : ℕ) : h + (m + 1 : ℕ) = h + 1 + m := by push_cast; ring
      rcases Nat.mod_two_eq_zero_or_one y with even | odd
      · refine ⟨_, _, .step (.move (mark := true) (rightward := false) (next := some .back) ?_)
          (.refl _), fun m => ?_, fun z hz => Function.update_of_ne hz.ne _ _⟩
        · rw [first, even]; rfl
        · cases m with
          | zero => simp [Nat.testBit_zero]; omega
          | succ m =>
            rw [Function.update_of_ne (by omega), hf, Nat.testBit_succ, Nat.testBit_succ]
            congr 1; omega
      · obtain ⟨u, f', run, new, old⟩ := ih (y / 2) (by omega) (h + 1)
          (Function.update f h false) fun m => by
            rw [Function.update_of_ne (by omega), ← later, hf, Nat.testBit_succ]
        have here : f' h = false := by rw [old h (by omega), Function.update_self]
        rw [add_sub_cancel_right] at run
        refine ⟨_, f', .step (.move (mark := false) (rightward := true) (next := some .carry) ?_)
          (run.trans (.step (.pass (rightward := false) (next := some .back) ?_ rfl) (.refl _))),
          fun m => ?_, fun z hz => ?_⟩
        · rw [first, odd]; rfl
        · rw [here]; rfl
        · cases m with
          | zero => simp [here, Nat.testBit_zero]; omega
          | succ m => rw [later, new, Nat.testBit_succ]; congr 1; omega
        · rw [old z (by omega), Function.update_of_ne hz.ne]
  obtain ⟨u, f, run, new, old⟩ := carry x 1 (layout w r x) layout_question
  have same : f = layout w r (x + 1) := by
    funext z
    match z with
    | .ofNat 0 => exact old 0 (by omega)
    | .ofNat (m + 1) =>
      rw [show Int.ofNat (m + 1) = 1 + (m : ℤ) by simp; ring, new, layout_question]
    | .negSucc p => exact old _ (by omega)
  subst same
  exact ⟨_, Nat.zero_le _, .step (.pass (rightward := true) rfl rfl) <| run.trans <|
    .step (.jump (2 * (x + 1) + 1) rfl reads_home) (.refl _)⟩

theorem query_step {c : Part} : Runs oracle (askTable c) 2 (some (.inl .start), 0, layout w r x)
    (some (.inl (if oracle x then .yes else .no)), 1, layout w r x) := by
  refine .step (.pass (h' := 1) (rightward := true) rfl rfl) (.step ?_ (.refl _))
  convert Step.query (oracle := oracle) (M := askTable c) (q := .inl .query) (h := 1)
    (f := layout w r x) (no := some (.inl .no)) (yes := some (.inl .yes)) x rfl
    fun m => (layout_question m).symm using 2
  split_ifs <;> rfl

theorem ask_yes {c : Cmd} {t : ℕ} {s : Store} (hx : oracle x = true)
    (body : (compile w c).Does oracle w t (r, x) s) :
    (compile w (.ask c)).Does oracle w t (r, x) s := by
  obtain ⟨u, hu, body⟩ := body
  have ask := query_step (oracle := oracle) (w := w) (r := r) (x := x) (c := compile w c)
  rw [ite_eq_left hx] at ask
  have body := body.embed (N := askTable (compile w c)) (e := .inr) (x := none) fun _ _ => rfl
  exact ⟨_, by omega, ask.trans (.step (.pass (rightward := false) rfl rfl) body)⟩

theorem ask_no {c : Cmd} (hx : oracle x = false) :
    (compile w (.ask c)).Does oracle w 0 (r, x) (r, x) := by
  have ask := query_step (oracle := oracle) (w := w) (r := r) (x := x) (c := compile w c)
  rw [ite_eq_right (by simp [hx])] at ask
  exact ⟨_, Nat.zero_le _, ask.trans (.step (.pass (rightward := false) rfl rfl) (.refl _))⟩

/-- The machine for a program does what the program does, and every increment takes time. -/
theorem compile_does {c : Cmd} {t : ℕ} {s s' : Store} (h : Exec oracle c t s s')
    (hc : c.Within w) : (compile w c).Does oracle w t s s' := by
  induction h with
  | skip s => exact ⟨1, Nat.zero_le _, .step (.jump (2 * s.2 + 1) rfl reads_home) (.refl _)⟩
  | inc => exact inc_does hc
  | @seq c d _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨u, hu, first⟩ := ih₁ hc.1
    obtain ⟨v, hv, second⟩ := ih₂ hc.2
    have first := first.embed (N := seqTable (compile w c) (compile w d)) (e := .inl)
      (x := some (.inr (compile w d).start)) fun _ _ => rfl
    have second := second.embed (N := seqTable (compile w c) (compile w d)) (e := .inr)
      (x := none) fun _ _ => rfl
    exact ⟨_, Nat.add_le_add hu hv, first.trans second⟩
  | done h₀ => exact loop_done hc.1 h₀
  | loop hk _ _ ih₁ ih₂ => exact loop_step hc.1 hk (ih₁ hc.2) (ih₂ hc)
  | tick => exact tick_does
  | yes hx _ ih => exact ask_yes hx (ih hc)
  | no hx => exact ask_no hx

/-- Mark the home square and then run a part. -/
def startTable (body : Part) : Table (Bool ⊕ body.State)
  | .inl false, _ => .inl (true, true, some (.inl true))
  | .inl true, a => .inl (a, false, some (.inr body.start))
  | .inr q, a => (body.table q a).map .inr none

/-- A program that starts with zeros everywhere and carries out t increments shows that the Busy
Beaver time exceeds t. -/
theorem lt_longest {c : Cmd} {t n : ℕ} {s : Store} (hc : c.Within w)
    (h : Exec oracle c t (fun _ => 0, 0) s)
    (card : Fintype.card (compile w c).State + 2 ≤ n + 1) : t < longest oracle (n + 1) := by
  obtain ⟨u, hu, run⟩ := compile_does h hc
  have run := run.embed (N := startTable (compile w c)) (e := .inr) (x := none) fun _ _ => rfl
  have home : Function.update (fun _ => false) 0 true = layout w (fun _ => 0) 0 := by
    funext z
    match z with
    | .ofNat 0 => rfl
    | .ofNat (m + 1) => simp [layout, Function.update]; omega
    | .negSucc p => simp [layout, Function.update]
  have := le_longest (n := n) (startTable (compile w c)) (.inl false)
    (.step (.write (h' := 1) (rightward := true) rfl rfl home)
      (.step (.pass (rightward := false) rfl rfl) run))
    (by simp only [Fintype.card_sum, Fintype.card_bool]; omega)
  omega

end Correct

end Googology.OracleProgram
