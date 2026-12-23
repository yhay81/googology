import Googology.Notation.BeaverSearch
import Mathlib.Tactic.IntervalCases

/-!
# The three-state search

Reflecting the tape exchanges left and right, and renaming the states other than the start changes
nothing about the run. So a three-state machine whose first move enters another state may be
assumed to move right into state 1. Two searches remain, one for each bit printed by the first
move. The larger one is divided by what the second table entry does, which keeps each kernel computation small.
-/

namespace Googology.Beaver.Search

/-! ### Reflecting the tape and renaming the states -/

/-- Rename the states of `M` by `σ`, and exchange left and right if `flip` holds. -/
def twist (σ : Equiv.Perm (Fin n)) (flip : Bool) (M : Machine n) : Machine n := fun q s =>
  let (w, d, p) := M (σ.symm q) s
  (w, d ^^ flip, p.map σ)

def Config.twist (σ : Equiv.Perm (Fin n)) (flip : Bool) (c : Config n) : Config n :=
  ⟨c.state.map σ, if flip then c.right else c.left, c.scan, if flip then c.left else c.right⟩

theorem step_twist (σ : Equiv.Perm (Fin n)) (flip : Bool) (M : Machine n) (c : Config n) :
    step (twist σ flip M) (Config.twist σ flip c) = Config.twist σ flip (step M c) := by
  obtain ⟨state, l, s, r⟩ := c
  cases state with
  | none => rfl
  | some q =>
    obtain ⟨w, d, p, h⟩ : ∃ w d p, M q s = (w, d, p) := ⟨_, _, _, rfl⟩
    cases flip <;> cases d <;> simp [step, Config.twist, twist, h]

theorem Bounded.of_twist {σ : Equiv.Perm (Fin n)} {flip : Bool} {M : Machine n} {q : Fin n}
    (hσ : σ q = q) (h : Bounded (twist σ flip M) t S (blank q)) : Bounded M t S (blank q) := by
  have key (u : ℕ) :
      after (twist σ flip M) (blank q) u = Config.twist σ flip (after M (blank q) u) := by
    induction u with
    | zero => cases flip <;> simp [after, blank, Config.twist, hσ]
    | succ u ih =>
      rw [after, after, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (congrArg _ ih).trans (step_twist ..)
  have halts (c : Config n) : (Config.twist σ flip c).state = none ↔ c.state = none :=
    Option.map_eq_none_iff
  have same_ones (c : Config n) : ones (Config.twist σ flip c) = ones c := by
    cases flip <;> simp [ones, Config.twist]
    omega
  simpa only [Bounded, key, ne_eq, halts, same_ones] using h

/-! ### The computation -/

/-- Only the entry read first is filled in. -/
def opening (a : Action) : Table := Table.fill (fun _ _ => none) 0 false a

/-- The search after a first move `a`. -/
def opens (a : Action) : Bool := child 3 (search 3 6 20) [] [] (opening a) a

theorem opens_stay : ∀ w d, opens (w, d, 0) = true := by decide +kernel

theorem opens_blank : opens (false, true, 1) = true := by decide +kernel

/-- The search after printing a one, moving right into state 1 and there taking the action `a`. -/
def second (a : Action) : Bool :=
  child 3 (search 3 6 19) [true] [] ((opening (true, true, 1)).fill 1 false a) a

theorem second_zero : ∀ w d, second (w, d, 0) = true := by decide +kernel
theorem second_one : ∀ w d, second (w, d, 1) = true := by decide +kernel
theorem second_two_blank : ∀ d, second (false, d, 2) = true := by decide +kernel
theorem second_two_mark_left : second (true, false, 2) = true := by decide +kernel
theorem second_two_mark_right : second (true, true, 2) = true := by decide +kernel

theorem opens_mark : opens (true, true, 1) = true := by
  have fork : search 3 6 20 (opening (true, true, 1)) 1 [true] false [] = true := by
    have unread : opening (true, true, 1) 1 false = none := rfl
    rw [search, unread, Bool.and_eq_true, List.all_eq_true]
    refine ⟨rfl, fun a ha => ?_⟩
    change second a = true
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 ha
    rw [List.mem_range] at hp
    interval_cases p <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl | rfl <;>
      simp only [second_zero, second_one, second_two_blank, second_two_mark_left,
        second_two_mark_right]
  rw [opens, child, move, List.headD_nil, List.tail_nil, fork, Bool.or_true]

theorem bounded_of_opens {M : Machine 3} {a : Action} (does : Does M 0 false a)
    (h : opens a = true) : Bounded M 21 6 (blank 0) :=
  child_sound (search_sound 20) h ((Table.Fits.empty M).fill does) rfl does ⟨0, rfl⟩

/-- A three-state machine started on a blank tape runs forever or halts within 21 moves with at
most six ones. -/
theorem bounded_three (M : Machine 3) : Bounded M 21 6 (blank 0) := by
  obtain ⟨w, d, p, hM⟩ : ∃ w d p, M 0 false = (w, d, p) := ⟨_, _, _, rfl⟩
  have opens_right : ∀ w, opens (w, true, 1) = true := by
    rintro (_ | _)
    exacts [opens_blank, opens_mark]
  match p with
  | none =>
    refine .inr ⟨1, by omega, ?_, (ones_step_le hM).trans (by decide)⟩
    cases d <;> simp [after, blank, step, hM]
  | some ⟨0, _⟩ => exact bounded_of_opens ⟨0, hM, rfl⟩ (opens_stay w d)
  | some ⟨1, _⟩ =>
    refine .of_twist (σ := Equiv.refl _) (flip := !d) rfl
      (bounded_of_opens ⟨1, ?_, rfl⟩ (opens_right w))
    cases d <;> simp [twist, hM]
  | some ⟨2, _⟩ =>
    refine .of_twist (σ := Equiv.swap 1 2) (flip := !d) (by decide)
      (bounded_of_opens ⟨1, ?_, rfl⟩ (opens_right w))
    have fix : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    cases d <;> simp [twist, fix, hM]
  | some ⟨p + 3, h⟩ => exact absurd h (by omega)

end Googology.Beaver.Search
