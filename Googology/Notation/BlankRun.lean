import Googology.Notation.BusyBeaver
import Mathlib.Data.Fintype.Card

/-!
# Machines that print a one with every step

A step adds at most one mark, and it adds one only if it reads a blank. So if a machine halts with
as many ones as steps, it has read a blank at every step. Then each state determines the next one,
no state occurs twice, and an n-state machine halts within n steps.
-/

namespace Googology.Beaver

variable {n : ℕ}

/-- A step that reads a one adds no mark. -/
theorem ones_step_of_scan (M : Machine n) (c : Config n) :
    ones (step M c) ≤ ones c + (!c.scan).toNat := by
  rcases c with ⟨state, l, scan, r⟩
  cases state with
  | none => simp [step]
  | some q =>
    obtain ⟨mark, dir, next, h⟩ : ∃ m d s, M q scan = (m, d, s) := ⟨_, _, _, rfl⟩
    cases dir
    · rcases l with _ | ⟨a, l⟩
      · cases scan <;> cases mark <;> simp [step, ones, h]
        omega
      · cases a <;> cases scan <;> cases mark <;> simp [step, ones, h] <;> omega
    · rcases r with _ | ⟨a, r⟩
      · cases scan <;> cases mark <;> simp [step, ones, h]
      · cases a <;> cases scan <;> cases mark <;> simp [step, ones, h] <;> omega

theorem ones_run_le (M : Machine n) (start : Fin n) (t : ℕ) : ones (run M start t) ≤ t := by
  induction t with
  | zero => simp [ones, run]
  | succ t ih =>
    have := ones_step_of_scan M (run M start t)
    have := Bool.toNat_le (!(run M start t).scan)
    rw [run]
    omega

/-- With as many ones as steps, every step has read a blank. -/
theorem scan_of_ones {M : Machine n} {start : Fin n} : ∀ {t : ℕ}, ones (run M start t) = t →
    ∀ u < t, (run M start u).scan = false
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | t + 1, h, u, hu => by
    have h1 := ones_step_of_scan M (run M start t)
    have h2 := ones_run_le M start t
    rw [run] at h
    have scan : (run M start t).scan = false := by
      cases e : (run M start t).scan with
      | false => rfl
      | true =>
        rw [e] at h1
        simp only [Bool.not_true, Bool.toNat_false] at h1
        omega
    rw [scan] at h1
    simp only [Bool.not_false, Bool.toNat_true] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with lt | rfl
    · exact scan_of_ones (by omega) u lt
    · exact scan

theorem state_step (M : Machine n) (c : Config n) (h : c.scan = false) :
    (step M c).state = c.state.bind fun q => (M q false).2.2 := by
  obtain ⟨state, l, scan, r⟩ := c
  obtain rfl : scan = false := h
  cases state with
  | none => rfl
  | some q =>
    obtain ⟨w, d, p, h⟩ : ∃ w d p, M q false = (w, d, p) := ⟨_, _, _, rfl⟩
    cases d <;> simp [step, h]

/-- A machine that first halts at step t with t ones has at least t states. -/
theorem le_of_ones {M : Machine n} {start : Fin n} {t : ℕ} (halted : (run M start t).state = none)
    (active : ∀ u < t, (run M start u).state ≠ none) (h : ones (run M start t) = t) : t ≤ n := by
  have scan := scan_of_ones h
  have next (u : ℕ) (hu : u < t) : (run M start (u + 1)).state =
      (run M start u).state.bind fun q => (M q false).2.2 := state_step M _ (scan u hu)
  have shift : ∀ k u v, u + k ≤ t → v + k ≤ t → (run M start u).state = (run M start v).state →
      (run M start (u + k)).state = (run M start (v + k)).state := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ h => h
    | succ k ih =>
      intro u v hu hv h
      rw [← Nat.add_assoc, ← Nat.add_assoc, next _ (by omega), next _ (by omega),
        ih u v (by omega) (by omega) h]
  have ne {u v : ℕ} (huv : u < v) (hv : v < t) :
      (run M start u).state ≠ (run M start v).state := fun e => by
    have := shift (t - v) u v (by omega) (by omega) e
    rw [show v + (t - v) = t by omega, halted] at this
    exact active _ (by omega) this
  let f : Fin t → Fin n := fun u => (run M start u).state.get
    (Option.isSome_iff_ne_none.mpr (active u u.isLt))
  have inj : f.Injective := fun u v e => by
    have e : (run M start u).state = (run M start v).state := by
      rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (active u u.isLt)),
        ← Option.some_get (Option.isSome_iff_ne_none.mpr (active v v.isLt))]
      exact congrArg some e
    rcases lt_trichotomy u v with lt | eq | gt
    · exact absurd e (ne lt v.isLt)
    · exact eq
    · exact absurd e.symm (ne gt u.isLt)
  simpa using Fintype.card_le_of_injective f inj

/-! ## A machine with one step more than states -/

/-- On blanks the machine prints ones and moves right through its states. The last state moves left
into the first one, which reads a one and halts. -/
def walk (n : ℕ) : Machine (n + 2) := fun q s =>
  if s then (true, true, none)
  else if h : q.val + 1 < n + 2 then (true, true, some ⟨q.val + 1, h⟩) else (true, false, some 0)

theorem run_walk {t : ℕ} (h : t ≤ n + 1) :
    run (walk n) 0 t = ⟨some ⟨t, by omega⟩, List.replicate t true, false, []⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, ih (by omega), step, walk, show t < n + 1 by omega, List.replicate_succ]

theorem run_walk_turn : run (walk n) 0 (n + 2) =
    ⟨some 0, List.replicate n true, true, [true]⟩ := by
  rw [run, run_walk le_rfl]
  simp [step, walk, List.replicate_succ]

theorem run_walk_end : (run (walk n) 0 (n + 3)).state = none := by
  rw [run, run_walk_turn]
  simp [step, walk]

theorem walk_active {t : ℕ} (h : t < n + 3) : (run (walk n) 0 t).state ≠ none := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
  · simp [run_walk (show t ≤ n + 1 by omega)]
  · simp [run_walk_turn]

end Googology.Beaver
