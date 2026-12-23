import Googology.Catalog.Subcubic
import Googology.Notation.TreeCode
import Mathlib.Basic.Finite.Sum

/-!
# Long sequences of subcubic graphs from sequences of labelled trees

Let T₀, T₁, … be a sequence of trees with k labels in which no tree embeds in a later one, where
tree number i has at most i + 1 vertices. The code of a tree has about c = k + 12 vertices for
every vertex of the tree, so the codes themselves outgrow the size budget. We therefore use each
code c times, together with c − 1, c − 2, …, 0 isolated vertices. The budget then grows by c from
one tree to the next, just as the size of the codes does.

A fixed graph A may be added to all members, as long as no code embeds in it.
-/

namespace Googology.SubcubicRun

open EdgeCut TreeCode

/-- A finite graph of maximum degree three on any type of vertices. -/
structure Cubic where
  V : Type
  [finite : Finite V]
  graph : SimpleGraph V
  degree : ∀ v, (graph.neighborSet v).ncard ≤ 3

attribute [instance] Cubic.finite

namespace Cubic

noncomputable def size (G : Cubic) : ℕ := Nat.card G.V

/-- Cut embeddings of graphs. -/
def Embeds (G H : Cubic) : Prop := CutEmbeds G.graph H.graph

theorem Embeds.size_le {G H : Cubic} (h : G.Embeds H) : G.size ≤ H.size := by
  obtain ⟨f, -⟩ := h
  exact Nat.card_le_card_of_injective f f.injective

/-- The same graph on numbered vertices. -/
noncomputable def number (G : Cubic) : SubcubicGraph where
  size := G.size
  graph := G.graph.comap (Finite.equivFin G.V).symm
  subcubic v := by
    refine (Set.ncard_le_ncard_of_injOn (Finite.equivFin G.V).symm (fun w hw => ?_)
      (Equiv.injective _).injOn).trans (G.degree ((Finite.equivFin G.V).symm v))
    exact hw

theorem embeds_of_number {G H : Cubic} (h : G.number.Embeds H.number) : G.Embeds H := by
  let e := Finite.equivFin G.V
  let e' := Finite.equivFin H.V
  have h₁ : CutEmbeds G.graph G.number.graph :=
    ⟨e.toEmbedding, isCutEmbedding_of_adj _ fun x y adj => by
      change G.graph.Adj (e.symm (e x)) (e.symm (e y))
      simpa using adj⟩
  have h₂ : CutEmbeds H.number.graph H.graph :=
    ⟨e'.symm.toEmbedding, isCutEmbedding_of_adj _ fun x y adj => adj⟩
  exact (h₁.trans (cutEmbeds_of_embeds h)).trans h₂

/-- The disjoint union. -/
def union (G H : Cubic) : Cubic where
  V := G.V ⊕ H.V
  graph := G.graph ⊕g H.graph
  degree
    | .inl v => by
      rw [show (G.graph ⊕g H.graph).neighborSet (.inl v) = Sum.inl '' G.graph.neighborSet v by
        ext (w | w) <;> simp, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact G.degree v
    | .inr v => by
      rw [show (G.graph ⊕g H.graph).neighborSet (.inr v) = Sum.inr '' H.graph.neighborSet v by
        ext (w | w) <;> simp, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact H.degree v

@[simp] theorem size_union (G H : Cubic) : (G.union H).size = G.size + H.size :=
  Nat.card_sum (α := G.V) (β := H.V)

theorem embeds_union_left (G H : Cubic) : G.Embeds (G.union H) :=
  ⟨.inl, isCutEmbedding_of_adj _ fun _ _ => SimpleGraph.sum_adj_inl.mpr⟩

theorem embeds_union_right (G H : Cubic) : H.Embeds (G.union H) :=
  ⟨.inr, isCutEmbedding_of_adj _ fun _ _ => SimpleGraph.sum_adj_inr.mpr⟩

/-- Isolated vertices. -/
def dots (j : ℕ) : Cubic where
  V := Fin j
  graph := ⊥
  degree := by simp

@[simp] theorem size_dots (j : ℕ) : (dots j).size = j := by simp [size, dots]

/-- The code of a labelled tree. -/
noncomputable def ofTree {k : ℕ} (T : LabelledTree k) : Cubic where
  V := Vertex (plan T).Node (k + 6)
  graph := (plan T).code
  degree := Plan.code_degree

theorem size_ofTree_le {k : ℕ} (T : LabelledTree k) :
    (ofTree T).size ≤ (T.size + 1) * (k + 12) := card_le T

/-- A connected graph with at least two vertices does not embed in isolated vertices. -/
theorem not_cutEmbeds_dots {V : Type*} {G : SimpleGraph V} (hG : Linked G) {x y : V} (hxy : x ≠ y)
    (j : ℕ) : ¬ CutEmbeds G (dots j).graph := by
  rintro ⟨f, hf⟩
  have empty : cut (dots j).graph {f x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he => (he.2.2 : False)
  rcases hG _ (hf.cut_preimage_eq_empty empty) with h | h
  · exact h.le (show x ∈ f ⁻¹' {f x} from rfl)
  · exact hxy (f.injective (h.ge (Set.mem_univ y) : f y = f x)).symm

theorem ofTree_not_embeds_dots {k : ℕ} (T : LabelledTree k) (j : ℕ) :
    ¬ (ofTree T).Embeds (dots j) := by
  have ne : (.p ⊥ : Vertex (plan T).Node (k + 6)) ≠ .u ⊥ := nofun
  exact not_cutEmbeds_dots Plan.linked_code ne j

end Cubic

open Cubic

/-- A run of graphs filling the steps k, …, e − 1. -/
abbrev Run (X : Cubic → Prop) (k e : ℕ) : Prop := BadRun size Cubic.Embeds X k e

theorem Run.le_sscg {X : Cubic → Prop} {k e m : ℕ} (run : Run X (k + 1) e)
    (h : k + 1 + m ≤ e) : (m : ℕ∞) ≤ sscg k := by
  obtain ⟨T, bound, bad⟩ := run
  exact le_supOf ⟨fun i => (T (k + 1 + i)).number,
    fun i => ((bound (k + 1 + i) (by omega) (by omega)).1).trans (by omega),
    fun i j hij h => bad (k + 1 + i) (k + 1 + j) (by omega) (Nat.add_lt_add_left hij _) (by omega)
      (embeds_of_number h)⟩

/-- The graphs used for a sequence of trees with k labels. -/
inductive Coded (A : Cubic) (k : ℕ) : Cubic → Prop
  | intro (T : LabelledTree k) (j : ℕ) : Coded A k (A.union ((ofTree T).union (dots j)))

/-- A sequence of m trees with k labels gives (k + 12) m graphs. -/
theorem run_of_trees {A : Cubic} {k m s : ℕ} (hA : ∀ T : LabelledTree k, ¬ (ofTree T).Embeds A)
    (hm : LabelledTree.Admissible k m) (hs : A.size + 3 * (k + 12) ≤ s + 1) :
    Run (Coded A k) s (s + m * (k + 12)) := by
  obtain ⟨T, bound, bad⟩ := hm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [Nat.zero_mul]
    exact .nil A
  generalize hc : k + 12 = c at hs
  have pos : 0 < c := by omega
  let tree (n : ℕ) : LabelledTree k := T ⟨min (n / c) (m - 1), by omega⟩
  let G (n : ℕ) : Cubic := A.union ((ofTree (tree n)).union (dots (c - 1 - n % c)))
  have size_tree {n : ℕ} (hn : n < m * c) : (ofTree (tree n)).size ≤ n / c * c + 2 * c := by
    have h : n / c < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine (size_ofTree_le _).trans ?_
    rw [hc, ← Nat.add_mul]
    refine Nat.mul_le_mul_right c (Nat.add_le_add_right ((bound _).trans ?_) 1)
    exact Nat.add_le_add_right (min_le_left _ _) 1
  refine ⟨fun n => G (n - s), fun n h h' => ⟨?_, .intro _ _⟩, fun i j hi hij hj h => ?_⟩
  · have hn : n - s < m * c := by omega
    have := size_tree hn
    have := Nat.div_add_mod' (n - s) c
    have := Nat.mod_lt (n - s) pos
    simp only [G, size_union, size_dots]
    omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hi.trans hij.le)
    change (G (s + i - s)).Embeds (G (s + j - s)) at h
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
    have hij : i < j := by omega
    have hj : j / c < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    rcases (Nat.div_le_div_right (c := c) hij.le).eq_or_lt with hq | hq
    · -- The tree is the same, and there are fewer isolated vertices.
      have le := h.size_le
      have hi := Nat.div_add_mod' i c
      have hj := Nat.div_add_mod' j c
      have := Nat.mod_lt j pos
      have same : tree i = tree j := by simp only [tree, hq]
      simp only [G, size_union, size_dots, same] at le
      rw [hq] at hi
      omega
    · have code : (ofTree (tree i)).Embeds (G j) :=
        ((embeds_union_left _ _).trans (embeds_union_right _ _)).trans h
      have linked := Plan.linked_code (S := plan (tree i))
      rcases Linked.of_sum linked code with h | h
      · exact hA _ h
      rcases Linked.of_sum linked h with h | h
      · refine bad _ _ ?_ (embeds_of_cutEmbeds h)
        rw [Fin.mk_lt_mk]
        omega
      · exact ofTree_not_embeds_dots _ _ h

/-- Put one run after another. -/
theorem Run.append {X Y Z : Cubic → Prop} {k m e : ℕ} (first : Run X k m)
    (last : Run Y m e) (avoid : ∀ S T, X S → Y T → ¬ S.Embeds T) (hX : ∀ S, X S → Z S)
    (hY : ∀ S, Y S → Z S) : Run Z k e := by
  obtain ⟨S, hS, badS⟩ := first
  obtain ⟨T, hT, badT⟩ := last
  refine ⟨fun n => if n < m then S n else T n, fun n h h' => ?_, fun i j hi hij hj => ?_⟩
  · by_cases hn : n < m
    · simpa only [hn, ite_true] using (hS n h hn).imp_right (hX _)
    · simpa only [hn, ite_false] using (hT n (not_lt.mp hn) h').imp_right (hY _)
  · by_cases hj' : j < m
    · simpa only [hj', hij.trans hj', ite_true] using badS i j hi hij hj'
    by_cases hi' : i < m
    · simpa only [hj', hi', ite_true, ite_false] using
        avoid _ _ (hS i hi hi').2 (hT j (not_lt.mp hj') hj).2
    · simpa only [hj', hi', ite_false] using badT i j (not_lt.mp hi') hij hj

end Googology.SubcubicRun
