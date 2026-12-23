import Googology.Graph.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.KonigLemma
import Mathlib.Order.WellFoundedSet

/-!
# Bad sequences with finitely many candidates at each position

A sequence is bad for a relation r when no earlier term is related to a later one. If r is a
well-quasi-order, every infinite sequence fails to be bad, but bad sequences can still have any
finite length. The lengths become bounded as soon as each position has only finitely many
candidates. Otherwise the bad sequences of length 0, 1, 2, … form an infinite, finitely branching
tree under restriction, and Kőnig's lemma would supply an infinite bad sequence.

Dickson's lemma and Higman's lemma provide the well-quasi-orders on tuples and on words.
-/

namespace Googology.BadSequence

variable {α : Type*}

/-- The finite sequences u with u i in S i in which no earlier term is related to a later one. -/
def IsBad (r : α → α → Prop) (S : ℕ → Set α) (m : ℕ) (u : Fin m → α) : Prop :=
  (∀ i : Fin m, u i ∈ S i) ∧ ∀ i j, i < j → ¬ r (u i) (u j)

/-- Bad sequences for a well-quasi-order have bounded length when each position has finitely many
candidates. -/
theorem exists_length_bound {r : α → α → Prop} (hr : WellQuasiOrdered r) {S : ℕ → Set α}
    (hS : ∀ i, (S i).Finite) : ∃ N, ∀ m u, IsBad r S m u → m ≤ N := by
  by_contra! long
  let Bad (n : ℕ) := {u : Fin n → α // IsBad r S n u}
  let restrict {m n : ℕ} (h : m ≤ n) (u : Bad n) : Bad m :=
    ⟨fun i => u.1 (i.castLE h), fun i => u.2.1 (i.castLE h), fun i j hij => u.2.2 _ _ hij⟩
  have (n : ℕ) : Nonempty (Bad n) := by
    obtain ⟨m, u, hu, hm⟩ := long n
    exact ⟨restrict hm.le ⟨u, hu⟩⟩
  have (n : ℕ) : Finite (Bad n) :=
    ((Set.Finite.pi' fun i : Fin n => hS i).subset
      (fun _ hu => hu.1 : {u | IsBad r S n u} ⊆ _)).to_subtype
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := Bad) restrict
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) fun _ _ => Set.toFinite _
  obtain ⟨i, j, hij, h⟩ := hr fun n => (f (n + 1)).1 (Fin.last n)
  refine (f (j + 1)).2.2 ⟨i, by omega⟩ (Fin.last j) hij ?_
  rwa [← hf (show i + 1 ≤ j + 1 by omega)] at h

/-- The greatest length of a bad sequence is finite. -/
theorem supOf_ne_top {r : α → α → Prop} (hr : WellQuasiOrdered r) {S : ℕ → Set α}
    (hS : ∀ i, (S i).Finite) : supOf (fun m => ∃ u, IsBad r S m u) ≠ ⊤ := by
  obtain ⟨N, hN⟩ := exists_length_bound hr hS
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top N)
    (supOf_le fun m ⟨u, hu⟩ => Nat.cast_le.mpr (hN m u hu))

/-- Higman's lemma for words on a finite alphabet. -/
theorem wellQuasiOrdered_sublist [Finite α] : WellQuasiOrdered (List.Sublist (α := α)) := by
  have h := (Set.toFinite (Set.univ : Set α)).partiallyWellOrderedOn (r := Eq)
    |>.partiallyWellOrderedOn_sublistForall₂ (· = ·)
  intro f
  obtain ⟨i, j, hij, hf⟩ := h.exists_lt (f := f) fun _ _ _ => Set.mem_univ _
  exact ⟨i, j, hij, by simpa [List.sublistForall₂_iff, List.forall₂_eq_eq_eq] using hf⟩

end Googology.BadSequence
