import Mathlib.Order.Fin.Basic

/-!
# Building bad sequences from the end

Long sequences without an embedding of an earlier member in a later one are easiest to assemble
backwards. Number the steps so that step i allows size i. If every member from step k + 1 on
belongs to a class X, and a new object S embeds in no member of X, then S can be put at step k.
No formula for the member at a given step is needed, only the class that remains reachable.
-/

namespace Googology

/-- Steps k, …, e − 1 can be filled with members of X, each of size at most its step number, so
that none embeds in a later one. -/
def BadRun {α : Type*} (size : α → ℕ) (embeds : α → α → Prop) (X : α → Prop) (k e : ℕ) : Prop :=
  ∃ T : ℕ → α, (∀ i, k ≤ i → i < e → size (T i) ≤ i ∧ X (T i)) ∧
    ∀ i j, k ≤ i → i < j → j < e → ¬ embeds (T i) (T j)

namespace BadRun

variable {α : Type*} {size : α → ℕ} {embeds : α → α → Prop} {X Y : α → Prop} {k e : ℕ}

/-- A run without steps. The object S only witnesses that there is one. -/
theorem nil (S : α) : BadRun size embeds X e e :=
  ⟨fun _ => S, fun _ h h' => absurd h h'.not_ge, fun _ _ h h' h'' => by omega⟩

/-- A run may be regarded as a run in a larger class. -/
theorem mono (sub : ∀ T, X T → Y T) (run : BadRun size embeds X k e) :
    BadRun size embeds Y k e := by
  obtain ⟨T, member, bad⟩ := run
  exact ⟨T, fun i hi he => ⟨(member i hi he).1, sub _ (member i hi he).2⟩, bad⟩

/-- Put S in front of a run whose members all avoid it. -/
theorem cons (S : α) (hS : size S ≤ k) (hY : Y S) (sub : ∀ T, X T → Y T)
    (avoid : ∀ T, X T → ¬ embeds S T) (run : BadRun size embeds X (k + 1) e) :
    BadRun size embeds Y k e := by
  obtain ⟨T, member, bad⟩ := run
  refine ⟨Function.update T k S, fun i hi he => ?_, fun i j hi hij he => ?_⟩
  · obtain rfl | hi := hi.eq_or_lt
    · simpa using ⟨hS, hY⟩
    · rw [Function.update_of_ne hi.ne']
      exact ⟨(member i hi he).1, sub _ (member i hi he).2⟩
  · rw [Function.update_of_ne (hi.trans_lt hij).ne']
    obtain rfl | hi := hi.eq_or_lt
    · rw [Function.update_self]
      exact avoid _ (member j hij he).2
    · rw [Function.update_of_ne hi.ne']
      exact bad i j hi hij he

/-- Number the members of a run from zero. -/
theorem toFin {m : ℕ} (run : BadRun size embeds X k (k + m)) :
    ∃ T : Fin m → α, (∀ i, size (T i) ≤ i.val + k) ∧ ∀ i j, i < j → ¬ embeds (T i) (T j) := by
  obtain ⟨T, member, bad⟩ := run
  exact ⟨fun i => T (i.val + k), fun i => (member _ (by omega) (by omega)).1,
    fun i j hij => bad _ _ (by omega) (Nat.add_lt_add_right hij k) (by omega)⟩

end BadRun
end Googology
