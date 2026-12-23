import Googology.Catalog.Trees
import Googology.Catalog.TreeIterations
import Googology.Notation.BadSequence
import Googology.Notation.Kruskal

/-!
# Iterating TREE

One more color makes room for one more tree: put a single vertex of the new color first. So TREE
grows by at least one at every argument, and n < TREE(n) from n = 2 on, because TREE(2) = 3.
Kruskal's theorem makes every value finite. Hence iterating TREE is iterating a function on the
natural numbers, and the iterates from 3 increase strictly.
-/

namespace Googology.TreeIterates

theorem tree_ne_top (n : ℕ) : tree n ≠ ⊤ :=
  BadSequence.supOf_ne_top (S := fun i => {T : LabelledTree n | T.size ≤ i + 1})
    Kruskal.wellQuasiOrdered_embeds fun _ => Kruskal.finite_size_le _

/-- A single vertex of a new color can be put before any admissible sequence. -/
theorem admissible_succ {n m : ℕ} (h : LabelledTree.Admissible n m) :
    LabelledTree.Admissible (n + 1) (m + 1) := by
  obtain ⟨T, bound, bad⟩ := h
  let recolor (S : LabelledTree n) : LabelledTree (n + 1) :=
    { S with label := fun x => (S.label x).castSucc }
  refine ⟨Fin.cons (.singleton (Fin.last n)) fun i => recolor (T i), fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases le_rfl (fun i => ?_) i
    simp only [Fin.cons_succ, Fin.val_succ]
    exact (bound i).trans (Nat.le_succ _)
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hij)
    induction i using Fin.cases with
    | zero =>
      rintro ⟨f, colors, -⟩
      exact Fin.castSucc_ne_last _ (colors ⟨0, Nat.one_pos⟩)
    | succ i =>
      rintro ⟨f, colors, meets⟩
      exact bad i j (Fin.succ_lt_succ_iff.mp hij)
        ⟨f, fun x => Fin.castSucc_injective n (colors x), meets⟩

/-- TREE as a function on the natural numbers. -/
theorem exists_nat : ∃ g : ℕ → ℕ, (∀ n, tree n = g n) ∧ ∀ n, 2 ≤ n → n < g n := by
  choose g hg using fun n => ENat.ne_top_iff_exists.mp (tree_ne_top n)
  refine ⟨g, fun n => (hg n).symm, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact Nat.cast_lt.mp ((by decide : ((2 : ℕ) : ℕ∞) < (3 : ℕ)).trans_eq
      (tree_two.symm.trans (hg 2).symm))
  | succ n hn ih =>
    have longer (m : ℕ) (h : LabelledTree.Admissible n m) : m + 1 ≤ g (n + 1) :=
      Nat.cast_le.mp ((le_supOf (admissible_succ h)).trans_eq (hg (n + 1)).symm)
    have pos := longer 0 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have : g n ≤ g (n + 1) - 1 := Nat.cast_le.mp ((hg n).trans_le
      (supOf_le fun m h => Nat.cast_le.mpr (Nat.le_sub_of_add_le (longer m h))))
    omega

theorem iterateLength_natCast {f : Fn} {g : ℕ → ℕ} (h : ∀ n, f n = g n) (k n : ℕ) :
    iterateLength f k n = (g^[k] n : ℕ) := by
  change (ENat.recTopCoe (C := fun _ => Num) ⊤ f)^[k] n = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact h _

end Googology.TreeIterates
