import Googology.Graph.Attr
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.KonigLemma
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Choose

/-!
# Friedman's long finite sequences

The objects here are words in a finite alphabet. At each position i, compare the block from i
through 2i to blocks starting later. Allowing a fourth letter takes the answer past Graham's number.
-/

namespace Googology

/-- The maximum length of a word on k letters in which no block from i through 2i occurs as a
subsequence of a block from j through 2j for i < j. Positions are one-based and both complete
blocks must fit inside the word. A subsequence may skip letters. Friedman calls this n(k) in
*Long Finite Sequences*, Journal of Combinatorial Theory A 95 (2001), pp. 102–144. -/
@[googol_node "Friedman's n({})"]
noncomputable def friedmanN : Fn := fun k => supOf fun m =>
  ∃ w : List (Fin k), w.length = m ∧ ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
    ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1))

/-- Three copies of one letter fit. With four letters in the word the first two blocks nest. -/
@[googol_edge]
theorem friedmanN_one : friedmanN 1 = 3 := by
  change supOf _ = ((3 : ℕ) : ℕ∞)
  apply supOf_eq
  · exact ⟨[0, 0, 0], rfl, fun i j hi hij hj => by omega⟩
  · rintro m ⟨w, hw, bad⟩
    by_contra! h
    have eq : w = List.replicate m 0 :=
      List.eq_replicate_iff.mpr ⟨hw, fun _ _ => Subsingleton.elim ..⟩
    have no := bad 1 2 (by decide) (by decide) (by omega)
    rw [eq] at no
    simp [List.drop_replicate, List.take_replicate, Nat.min_eq_left (show 2 ≤ m by omega),
      Nat.min_eq_left (show 3 ≤ m - 1 by omega)] at no

/-- Higman's lemma with equality as the relation on letters. -/
private theorem sublist_pair {α : Type*} [Finite α] (w : ℕ → List α) :
    ∃ i j, i < j ∧ (w i).Sublist (w j) := by
  have h := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    Eq (Set.finite_univ (α := α)).partiallyWellOrderedOn
  obtain ⟨i, j, hij, hsub⟩ := h.exists_lt (f := w) (fun _ _ _ => Set.mem_univ _)
  obtain ⟨l, heq, hs⟩ := List.sublistForall₂_iff.mp hsub
  rw [List.forall₂_eq_eq_eq] at heq
  exact ⟨i, j, hij, heq.symm ▸ hs⟩

/-- Kőnig's lemma selects compatible prefixes. At level n we retain only prefixes
of words with index at least n, so each selected prefix still has a late witness. -/
private theorem coherent_prefixes {α : Type*} [Finite α] (w : ℕ → List α) :
    ∃ p : ℕ → List α, (∀ i j, i ≤ j → (p j).take i = p i) ∧
      ∀ i, ∃ n ≥ i, (w n).take i = p i := by
  let T (i : ℕ) := {v : List α // ∃ n ≥ i, (w n).take i = v}
  have finiteLevel (i : ℕ) : Finite (T i) := by
    change {v : List α | ∃ n ≥ i, (w n).take i = v}.Finite
    apply (List.finite_length_le α i).subset
    rintro v ⟨n, _, rfl⟩
    exact List.length_take_le _ _
  have inhabitedLevel (i : ℕ) : Nonempty (T i) := ⟨⟨_, i, le_rfl, rfl⟩⟩
  let proj {i j : ℕ} (h : i ≤ j) (v : T j) : T i := ⟨v.val.take i, by
    obtain ⟨n, hn, hv⟩ := v.property
    exact ⟨n, h.trans hn, by rw [← hv, List.take_take, min_eq_left h]⟩⟩
  obtain ⟨p, hp⟩ := exists_seq_forall_proj_of_forall_finite (α := T) proj
    (by
      intro i v
      apply Subtype.ext
      change v.val.take i = v.val
      obtain ⟨n, _, hv⟩ := v.property
      rw [← hv, List.take_take, min_self])
    (by
      intro i j k hij _ v
      exact Subtype.ext (by simp only [proj, List.take_take, min_eq_left hij]))
    (fun _ _ => Set.toFinite _)
  exact ⟨fun i => (p i).val, fun _ _ h => congrArg Subtype.val (hp h),
    fun i => (p i).property⟩

private theorem unbounded_of_supOf_eq_top {P : ℕ → Prop} (h : supOf P = ⊤) (n : ℕ) :
    ∃ m ≥ n, P m := by
  by_contra! small
  have hle : supOf P ≤ (n : ℕ∞) := supOf_le fun m hm =>
    Nat.cast_le.mpr (le_of_not_ge fun hn => small m hn hm)
  exact ENat.natCast_ne_top n (top_unique (h ▸ hle))

/-- Friedman's finite word problem has a longest admissible word over every finite alphabet. -/
@[googol_edge "Harvey Friedman, Long Finite Sequences, JCTA 95 (2001), Theorem 1.2. https://doi.org/10.1006/jcta.2000.3154"]
theorem friedmanN_allFinite : Fn.AllFinite friedmanN := by
  intro k htop
  unfold friedmanN at htop
  choose m hm hw using unbounded_of_supOf_eq_top htop
  choose w _ bad using hw
  obtain ⟨p, hp, witness⟩ := coherent_prefixes w
  -- Index the one-based blocks by i + 1. The block ends at 2(i + 1).
  let block (i : ℕ) := (p (2 * (i + 1))).drop i
  obtain ⟨i, j, hij, hsub⟩ := sublist_pair block
  obtain ⟨n, hn, he⟩ := witness (2 * (j + 1))
  -- Both blocks occur in the same admissible word witnessing the longer prefix.
  have read (a : ℕ) (ha : a ≤ j) :
      ((w n).drop a).take (a + 2) = block a := by
    rw [List.take_drop, show a + (a + 2) = 2 * (a + 1) by omega]
    unfold block
    have hle : 2 * (a + 1) ≤ 2 * (j + 1) := by omega
    rw [← hp _ _ hle, ← he, List.take_take, min_eq_left hle]
  apply bad n (i + 1) (j + 1) (by omega) (by omega) (hn.trans (hm n))
  change (((w n).drop i).take (i + 2)).Sublist (((w n).drop j).take (j + 2))
  rwa [read i hij.le, read j le_rfl]

end Googology
