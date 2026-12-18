import Googology.Catalog.TreeIterations
import Googology.Notation.Kruskal
import Mathlib.Data.Nat.Find

/-!
# Natural-number witnesses for Goucher's iteration

The imported Kruskal argument is by @gianmukhtar369-CV, from
https://github.com/yhay81/googology/pull/19 at commit
14f4927df7dc4a9efa09aecca5c3d5c323aa78d1. We use its general length bound
with a single colour and an initial allowance of x extra vertices.
-/

namespace Googology.Goucher

private def Feasible (x m : ℕ) : Prop :=
  ∃ T : Fin m → LabelledTree 1, (∀ i, (T i).size ≤ i.val + 1 + x) ∧
    ∀ i j, i < j → ¬ (T i).Embeds (T j)

/-- The chains of sizes x+1, x, ..., 1 give a bad sequence. -/
private theorem descending (x : ℕ) : Feasible x (x + 1) := by
  refine ⟨fun i => .chain (x - i.val) 0, ?_, ?_⟩
  · intro i
    change x - i.val + 1 ≤ i.val + 1 + x
    omega
  · rintro i j hij ⟨e, _⟩
    have le : x - i.val + 1 ≤ x - j.val + 1 := Fin.le_of_embedding e
    omega

private theorem longest (x : ℕ) :
    ∃ m, Feasible x m ∧ ∀ n, Feasible x n → n ≤ m := by
  classical
  obtain ⟨b, hb⟩ := LabelledTree.bounded_length 1 (fun i => i + 1 + x)
  have bound : ∀ n, Feasible x n → n ≤ b := by
    rintro n ⟨T, size, bad⟩
    exact hb n T size bad
  exact ⟨Nat.findGreatest (Feasible x) b,
    Nat.findGreatest_spec (bound _ (descending x)) (descending x),
    fun n hn => Nat.le_findGreatest (bound n hn) hn⟩

/-- The maximum weak-tree length at allowance x. -/
noncomputable def w (x : ℕ) : ℕ := (longest x).choose

theorem weak_eq (x : ℕ) : weakTree x = (w x : ℕ∞) :=
  supOf_eq (P := Feasible x) (longest x).choose_spec.1 (longest x).choose_spec.2

theorem witness (x : ℕ) :
    ∃ T : Fin (w x) → LabelledTree 1, (∀ i, (T i).size ≤ i.val + 1 + x) ∧
      ∀ i j, i < j → ¬ (T i).Embeds (T j) :=
  (longest x).choose_spec.1

theorem grow (x : ℕ) : x < w x :=
  (longest x).choose_spec.2 _ (descending x)

/-- Iterate the natural maximum m times, starting at 7. -/
noncomputable def f (m : ℕ) : ℕ := w^[m] 7

theorem goucher_eq : goucherTreeBound = ((f^[5] 8 : ℕ) : ℕ∞) := by
  let step : Num → Num := ENat.recTopCoe (C := fun _ => Num) ⊤ weakTree
  have inner : Function.Semiconj (Nat.cast : ℕ → ℕ∞) w step :=
    fun x => (weak_eq x).symm
  have outer : Function.Semiconj (Nat.cast : ℕ → ℕ∞) f
      (fun n => iterateLength weakTree n 7) :=
    fun m => inner.iterate_right m 7
  exact (outer.iterate_right 5 8).symm

end Googology.Goucher
