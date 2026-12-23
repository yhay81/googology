import Googology.Notation.SmallSubcubic
import Googology.Notation.SubcubicRun
import Googology.Notation.TreeIterates

/-!
# A sequence for SSCG(3) that iterates TREE

The step number is the size budget, and the sequence starts at step 4 with six special graphs:
K₄, K₂,₃, a hexagon with two chords, a heptagon with a chord, a domino with two leaves and a domino
with a cherry. None of them embeds in a later member.

The later members are disjoint unions of a few pieces. A kite is a domino with a path of r
vertices attached.

* Step 10: the kite with r = 4. Steps 11 to 15: the kite with r = 3, first with a pair of adjacent
  vertices, then with 3, 2, 1, 0 isolated vertices.
* Steps 16 to 98: the kite with r = 2, together with 4, 3, 2, 1, 0 pairs. Each time a pair is
  removed, isolated vertices fill the budget and are then removed one by one.
* From step 99 on: the kite with r = 1, a domino, and codes of trees with 17 labels.
* The kite with r = 1 and codes of trees with TREE(17) labels. The step number is then more than
  12 · TREE(TREE(17)).
* Finally b dominoes and codes of trees with k labels, where b decreases to 0. Whenever a domino is
  removed, k is replaced by TREE(k). The step number is always at least 12k, and this pays for the
  codes of trees with k labels. At the start both b + 1 and k are TREE(TREE(17)).

To see that no member embeds in a later one, count the vertices in components that contain a kite
with r = 1, then those in components that contain a domino, then those that are not isolated. The
idea of a decreasing number of dominoes is Goucher's, see
https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/, but the opening and the
coding of trees are different.

At the end of the file, the same way of removing pairs gives TREE(n) < SSCG(n) for n at least 14.
-/

namespace Googology.SubcubicRun

open EdgeCut SmallSubcubic TreeCode

namespace Cubic

/-- A graph on numbered vertices. -/
def small {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ∀ x, out G {x} ≤ 3) :
    Cubic where
  V := Fin n
  graph := G
  degree x := by
    refine le_trans ?_ (h x)
    rw [out, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun y => (x, y)) (fun y hy => ?_)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
    have adj : G.Adj x y := hy
    simp [adj, adj.ne']

@[simp] theorem size_small {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ x, out G {x} ≤ 3) : (small G h).size = n := by simp [size, small]

/-- Two adjacent vertices. -/
def pair : Cubic := small (ofEdges 2 [(0, 1)]) (by decide +kernel)

/-- A domino with a path of r vertices attached. -/
def kiteGraph (r : Fin 5) : Cubic := small (SmallSubcubic.kite r) (by revert r; decide +kernel)

@[simp] theorem size_pair : pair.size = 2 := size_small _ _
@[simp] theorem size_kite (r : Fin 5) : (kiteGraph r).size = 6 + r := size_small _ _

/-- The graphs at steps 4 to 9. -/
def specials : List Cubic := [small tetra (by decide +kernel), small bipartite (by decide +kernel),
  small hexagon (by decide +kernel), small heptagon (by decide +kernel),
  small twoLeaves (by decide +kernel), small cherry (by decide +kernel)]

/-- Disjoint copies of G. -/
def copies (G : Cubic) : ℕ → Cubic
  | 0 => dots 0
  | b + 1 => G.union (copies G b)

@[simp] theorem size_copies (G : Cubic) (b : ℕ) : (copies G b).size = b * G.size := by
  induction b with
  | zero => simp [copies]
  | succ b ih => rw [copies, size_union, ih, Nat.succ_mul, Nat.add_comm]

/-- A connected graph with at least two vertices. -/
structure Piece (X : Cubic) : Prop where
  linked : Linked X.graph
  two_le : 2 ≤ X.size

theorem piece_kite (r : Fin 5) : (kiteGraph r).Piece :=
  ⟨linked_kite (Nat.le_of_lt_succ r.isLt), by rw [size_kite]; omega⟩

theorem piece_pair : pair.Piece :=
  ⟨linked_of_smaller (G := ofEdges 2 [(0, 1)]) (by decide +kernel), by simp⟩

theorem piece_specials {X : Cubic} (hX : X ∈ specials) : X.Piece ∧ 4 ≤ X.size := by
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨⟨?_, by simp⟩, by simp⟩
  exacts [linked_tetra, linked_bipartite, linked_hexagon, linked_heptagon, linked_twoLeaves,
    linked_cherry]

namespace Piece

variable {X G H : Cubic}

theorem of_union (hX : X.Piece) (h : X.Embeds (G.union H)) : X.Embeds G ∨ X.Embeds H :=
  hX.linked.of_sum h

theorem not_dots (hX : X.Piece) (j : ℕ) : ¬ X.Embeds (dots j) := by
  have : Nontrivial X.V := Finite.one_lt_card_iff_nontrivial.mp hX.two_le
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X.V
  exact not_cutEmbeds_dots hX.linked hxy j

theorem not_copies (hX : X.Piece) (h : ¬ X.Embeds G) (b : ℕ) : ¬ X.Embeds (copies G b) := by
  induction b with
  | zero => exact hX.not_dots 0
  | succ b ih => exact fun h' => (hX.of_union h').elim h ih

end Piece

theorem not_embeds_of_size {G H : Cubic} (h : H.size < G.size) : ¬ G.Embeds H :=
  fun h' => h'.size_le.not_gt h

/-- The number of vertices of G in components that contain X. -/
noncomputable def count (X G : Cubic) : ℕ := EdgeCut.weight X.graph G.graph

theorem count_union {X : Cubic} (hX : X.Piece) (G H : Cubic) :
    count X (G.union H) = count X G + count X H := weight_sum hX.linked

theorem count_of_not_embeds {X G : Cubic} (h : ¬ X.Embeds G) : count X G = 0 := weight_eq_zero h

theorem count_of_embeds {X G : Cubic} (hX : X.Piece) (hG : G.Piece) (h : X.Embeds G) :
    count X G = G.size := by
  have : Nonempty X.V := (Nat.card_pos_iff.mp (Nat.zero_lt_two.trans_le hX.two_le)).1
  exact weight_eq_card hG.linked h

theorem count_dots {X : Cubic} (hX : X.Piece) (j : ℕ) : count X (dots j) = 0 :=
  count_of_not_embeds (hX.not_dots j)

theorem count_copies {X : Cubic} (hX : X.Piece) (G : Cubic) (b : ℕ) :
    count X (copies G b) = b * count X G := by
  induction b with
  | zero => rw [copies, count_dots hX, Nat.zero_mul]
  | succ b ih => rw [copies, count_union hX, ih, Nat.succ_mul, Nat.add_comm]

theorem not_embeds_of_count {X G H : Cubic} (h : count X H < count X G) : ¬ G.Embeds H :=
  fun h' => (CutEmbeds.weight_le h').not_gt h

/-! ### Counts for the pieces -/

theorem kite_embeds_kite {r s : Fin 5} (h : r ≤ s) : (kiteGraph r).Embeds (kiteGraph s) :=
  kite_embeds h

theorem kite_not_tree {k : ℕ} (r : Fin 5) (T : LabelledTree k) : ¬ (kiteGraph r).Embeds (ofTree T) :=
  fun h => domino_not_code (plan T) ((kite_embeds (Nat.zero_le r)).trans h)

theorem count_kite {r s : Fin 5} (h : r ≤ s) : count (kiteGraph r) (kiteGraph s) = 6 + s := by
  rw [count_of_embeds (piece_kite r) (piece_kite s) (kite_embeds_kite h), size_kite]

theorem count_kite_one_domino : count (kiteGraph 1) (kiteGraph 0) = 0 :=
  count_of_not_embeds (not_embeds_of_size (by simp))

theorem count_kite_tree {k : ℕ} (r : Fin 5) (T : LabelledTree k) :
    count (kiteGraph r) (ofTree T) = 0 := count_of_not_embeds (kite_not_tree r T)

theorem count_pair_pair : count pair pair = 2 := by
  rw [count_of_embeds piece_pair piece_pair ⟨.refl _, isCutEmbedding_of_adj _ fun _ _ h => h⟩,
    size_pair]

theorem count_pair_kite (r : Fin 5) : count pair (kiteGraph r) = 6 + r := by
  rw [count_of_embeds piece_pair (piece_kite r), size_kite]
  refine CutEmbeds.trans (G := (kiteGraph 0).graph) ?_ (kite_embeds_kite (Fin.zero_le r))
  exact ⟨Fin.castLEEmb (by decide), isCutEmbedding_of_adj _ (by decide +kernel :
    ∀ x y, (ofEdges 2 [(0, 1)]).Adj x y → (SmallSubcubic.kite 0).Adj
      (Fin.castLE (by decide) x) (Fin.castLE (by decide) y))⟩

/-! ### Avoiding the special graphs -/

/-- No graph of the list embeds in H. -/
def Avoids (L : List Cubic) (H : Cubic) : Prop := ∀ X ∈ L, ¬ X.Embeds H

theorem Avoids.union {G H : Cubic} (hG : Avoids specials G) (hH : Avoids specials H) :
    Avoids specials (G.union H) := fun X hX h =>
  ((piece_specials hX).1.of_union h).elim (hG X hX) (hH X hX)

theorem avoids_dots (j : ℕ) : Avoids specials (dots j) := fun _ hX =>
  (piece_specials hX).1.not_dots j

theorem avoids_copies {G : Cubic} (hG : Avoids specials G) (b : ℕ) :
    Avoids specials (copies G b) := fun X hX => (piece_specials hX).1.not_copies (hG X hX) b

theorem avoids_pair : Avoids specials pair := fun X hX =>
  not_embeds_of_size (by have := (piece_specials hX).2; rw [size_pair]; omega)

theorem avoids_kite (r : Fin 5) : Avoids specials (kiteGraph r) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := not_kite (Nat.le_of_lt_succ r.isLt)
  simp only [Avoids, specials, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

theorem avoids_tree {k : ℕ} (T : LabelledTree k) : Avoids specials (ofTree T) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := not_code (plan T)
  simp only [Avoids, specials, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end Cubic

open Cubic

/-! ### Removing pairs -/

/-- The graphs that may follow one in which a vertices count for X and c vertices are not
isolated. -/
def Below (X : Cubic) (L : List Cubic) (a c : ℕ) (H : Cubic) : Prop :=
  Avoids L H ∧ (count X H < a ∨ count X H = a ∧ count pair H < c)

/-- Combine P with j, j − 1, …, 0 isolated vertices. -/
theorem Run.level {X P : Cubic} {L : List Cubic} {c j s e : ℕ} (hX : X.Piece)
    (hP : ∀ i, Avoids L (P.union (dots i))) (hc : count pair P = c) (hs : P.size + j ≤ s)
    (run : Run (Below X L (count X P) c) (s + (j + 1)) e) :
    Run (Below X L (count X P) (c + 1)) s e := by
  have hw (i) : count X (P.union (dots i)) = count X P := by
    rw [count_union hX, count_dots hX, Nat.add_zero]
  have hw' (i) : count pair (P.union (dots i)) = c := by
    rw [count_union piece_pair, count_dots piece_pair, Nat.add_zero, hc]
  have first : Run (fun G => ∃ i, G = P.union (dots i)) s (s + (j + 1)) := by
    refine ⟨fun n => P.union (dots (j - (n - s))), fun n h h' => ⟨?_, _, rfl⟩,
      fun n n' h h' h'' => not_embeds_of_size ?_⟩ <;> simp only [size_union, size_dots] <;> omega
  refine first.append run ?_ ?_ ?_
  · rintro _ H ⟨i, rfl⟩ ⟨-, h | ⟨-, h⟩⟩
    · exact not_embeds_of_count (X := X) (by rwa [hw])
    · exact not_embeds_of_count (X := pair) (by rwa [hw'])
  · rintro _ ⟨i, rfl⟩
    exact ⟨hP i, .inr ⟨hw i, by rw [hw']; exact Nat.lt_succ_self c⟩⟩
  · exact fun H h => ⟨h.1, h.2.imp_right fun h => ⟨h.1, h.2.trans (Nat.lt_succ_self c)⟩⟩

/-- Combine A with b, b − 1, …, 0 pairs, each time with as many isolated vertices as the budget
allows. If u vertices of the budget are unused at first, then 2u + 3 are unused after the first
pair is gone. -/
theorem Run.pairs {X A : Cubic} {L : List Cubic} {e : ℕ} (hX : X.Piece) (hXA : ¬ X.Embeds pair)
    (hL : ∀ b i, Avoids L ((A.union (copies pair b)).union (dots i)))
    (hA : count pair A = A.size) (b u : ℕ)
    (run : Run (Below X L (count X A) A.size) (A.size + 2 * ((u + 3) * 2 ^ b) - 5) e) :
    Run (Below X L (count X A) (A.size + 2 * b + 1)) (A.size + 2 * b + u) e := by
  have hw (b) : count X (A.union (copies pair b)) = count X A := by
    rw [count_union hX, count_copies hX, count_of_not_embeds hXA, Nat.mul_zero, Nat.add_zero]
  have hw' (b) : count pair (A.union (copies pair b)) = A.size + 2 * b := by
    rw [count_union piece_pair, count_copies piece_pair, count_pair_pair, hA, Nat.mul_comm]
  have hs (b) : (A.union (copies pair b)).size = A.size + 2 * b := by
    rw [size_union, size_copies, size_pair, Nat.mul_comm]
  induction b generalizing u with
  | zero =>
    rw [← hw 0]
    refine Run.level (j := u) hX (hL 0) (hw' 0) (by rw [hs]) ?_
    rw [hw]
    convert run using 1
    omega
  | succ b ih =>
    have next := ih (2 * u + 3) (by
      rwa [show 2 * u + 3 + 3 = (u + 3) * 2 by omega, Nat.mul_assoc, ← Nat.pow_succ'])
    rw [← hw (b + 1)]
    refine Run.level (j := u) hX (hL _) (hw' _) (by rw [hs]) ?_
    rw [hw]
    have shift : A.size + 2 * (b + 1) + u + (u + 1) = A.size + 2 * b + (2 * u + 3) := by omega
    rw [shift]
    exact next.mono fun H h => ⟨h.1, h.2.imp_right fun h => ⟨h.1, by omega⟩⟩

/-! ### Codes of trees -/

/-- Codes of trees with k labels, together with dominoes and a graph A. -/
theorem Run.trees {X Y : Cubic → Prop} {A : Cubic} {k m s e : ℕ}
    (hA : ∀ T : LabelledTree k, ¬ (ofTree T).Embeds A) (hm : LabelledTree.Admissible k m)
    (hs : A.size + 3 * (k + 12) ≤ s + 1)
    (hY : ∀ (T : LabelledTree k) j, Y (A.union ((ofTree T).union (dots j))))
    (avoid : ∀ (T : LabelledTree k) j H, X H → ¬ (A.union ((ofTree T).union (dots j))).Embeds H)
    (sub : ∀ H, X H → Y H) (run : Run X (s + m * (k + 12)) e) : Run Y s e :=
  (run_of_trees hA hm hs).append run (by rintro _ H ⟨T, j⟩ hH; exact avoid T j H hH)
    (by rintro _ ⟨T, j⟩; exact hY T j) sub

/-- Codes of trees are larger than the other pieces. -/
theorem tree_not_embeds {k : ℕ} (T : LabelledTree k) {A : Cubic} (hA : A.size < 12) :
    ¬ (ofTree T).Embeds A := not_embeds_of_size (hA.trans_le (le_card T))

theorem piece_tree {k : ℕ} (T : LabelledTree k) : (ofTree T).Piece :=
  ⟨Plan.linked_code, (by decide : 2 ≤ 12).trans (le_card T)⟩

/-- The graphs after the last kite with r = 1. -/
def Dominoes (b : ℕ) (H : Cubic) : Prop :=
  Avoids specials H ∧ count (kiteGraph 1) H = 0 ∧ count (kiteGraph 0) H ≤ 6 * b

/-- With b dominoes we can apply TREE b + 1 times to the number of labels. -/
theorem dominoes_run {g : ℕ → ℕ} (hg : ∀ n, LabelledTree.Admissible n (g n)) (b k s : ℕ)
    (hs : 6 * b + 3 * k + 35 ≤ s) : ∃ e, 12 * g^[b + 1] k ≤ e ∧ Run (Dominoes b) s e := by
  have member (b k) (T : LabelledTree k) (j) :
      Dominoes b ((copies (kiteGraph 0) b).union ((ofTree T).union (dots j))) := by
    refine ⟨(avoids_copies (avoids_kite 0) b).union ((avoids_tree T).union (avoids_dots j)), ?_, ?_⟩
    · rw [count_union (piece_kite 1), count_union (piece_kite 1), count_copies (piece_kite 1),
        count_kite_one_domino, count_kite_tree, count_dots (piece_kite 1), Nat.mul_zero]
    · rw [count_union (piece_kite 0), count_union (piece_kite 0), count_copies (piece_kite 0),
        count_kite le_rfl, count_kite_tree, count_dots (piece_kite 0)]
      change b * 6 + (0 + 0) ≤ _
      omega
  have large (b k) (T : LabelledTree k) : ¬ (ofTree T).Embeds (copies (kiteGraph 0) b) :=
    (piece_tree T).not_copies (tree_not_embeds T (by simp)) b
  have size (b) : (copies (kiteGraph 0) b).size = 6 * b := by
    rw [size_copies, size_kite, Nat.mul_comm]
    rfl
  induction b generalizing k s with
  | zero =>
    refine ⟨s + g k * (k + 12), ?_, Run.trees (X := fun _ => False) (large 0 k) (hg k)
      (by rw [size]; omega) (member 0 k) (fun _ _ _ h => h.elim) (fun _ h => h.elim)
      (.nil pair)⟩
    rw [Nat.zero_add, Function.iterate_one, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left 12 k)).trans (Nat.le_add_left _ _)
  | succ b ih =>
    have grow : 12 * g k ≤ g k * (k + 12) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left 12 k)
    obtain ⟨e, he, run⟩ := ih (g k) (s + g k * (k + 12)) (by omega)
    refine ⟨e, by rwa [Function.iterate_succ_apply], Run.trees (large _ k) (hg k)
      (by rw [size]; omega) (member _ k) (fun T j H hH => ?_)
      (fun H h => ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩) run⟩
    refine not_embeds_of_count (X := kiteGraph 0) (hH.2.2.trans_lt ?_)
    rw [count_union (piece_kite 0), count_copies (piece_kite 0), count_kite le_rfl]
    change 6 * b < (b + 1) * 6 + _
    omega

/-- The whole sequence, as described at the top of this file. -/
theorem exists_run {g : ℕ → ℕ} (hg : ∀ n, LabelledTree.Admissible n (g n))
    (grow : ∀ n, 2 ≤ n → n < g n) :
    ∃ e, 12 * g^[g (g 17)] (g (g 17)) ≤ e ∧ Run (fun _ => True) 4 e := by
  have h₁ := grow 17 (by decide)
  generalize hk : g 17 = k at *
  have h₂ := grow k (by omega)
  obtain ⟨b, hb⟩ : ∃ b, g k = b + 1 := ⟨g k - 1, by omega⟩
  have k1 := piece_kite 1
  have k0 := piece_kite 0
  have w11 : count (kiteGraph 1) (kiteGraph 1) = 7 := count_kite le_rfl
  have w01 : count (kiteGraph 0) (kiteGraph 1) = 7 := count_kite (by decide)
  have w00 : count (kiteGraph 0) (kiteGraph 0) = 6 := count_kite le_rfl
  -- The trees with g 17 labels and then dominoes.
  have size1 : 12 * (b + 1) ≤ (b + 1) * (k + 12) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left 12 k)
  obtain ⟨e, he, run⟩ := dominoes_run hg b (g k) (99 + k * (17 + 12) + g k * (k + 12)) (by
    rw [hb]
    omega)
  rw [← hb] at he
  refine ⟨e, he, ?_⟩
  have run : Run (fun H => Avoids specials H ∧ (count (kiteGraph 1) H = 0 ∨
      count (kiteGraph 1) H ≤ 7 ∧ count (kiteGraph 0) H ≤ 7)) (99 + k * (17 + 12)) e := by
    refine Run.trees (A := kiteGraph 1) (fun T => tree_not_embeds T (by rw [size_kite]; decide))
      (hg k) (by rw [size_kite]; change 7 + _ ≤ _; omega) (fun T j => ?_) (fun T j H hH => ?_)
      (fun H h => ⟨h.1, .inl h.2.1⟩) run
    · refine ⟨(avoids_kite 1).union ((avoids_tree T).union (avoids_dots j)), .inr ?_⟩
      simp only [count_union k1, count_union k0, count_kite_tree, count_dots k1, count_dots k0,
        w11, w01]
      decide
    · refine not_embeds_of_count (X := kiteGraph 1) ?_
      rw [hH.2.1, count_union k1, w11]
      omega
  -- The trees with 17 labels.
  have run : Run (fun H => Avoids specials H ∧ count (kiteGraph 1) H < 8) 99 e := by
    refine Run.trees (A := (kiteGraph 1).union (kiteGraph 0)) (fun T h => ?_) (hk ▸ hg 17)
      (by rw [size_union, size_kite, size_kite]; decide) (fun T j => ?_) (fun T j H hH => ?_)
      (fun H h => ⟨h.1, by omega⟩) run
    · rcases (piece_tree T).of_union h with h | h <;>
        exact tree_not_embeds T (by rw [size_kite]; decide) h
    · refine ⟨((avoids_kite 1).union (avoids_kite 0)).union
        ((avoids_tree T).union (avoids_dots j)), ?_⟩
      simp only [count_union k1, count_kite_tree, count_dots k1, w11, count_kite_one_domino]
      decide
    · rcases hH.2 with h | h
      · refine not_embeds_of_count (X := kiteGraph 1) ?_
        rw [h, count_union k1, count_union k1, w11]
        omega
      · refine not_embeds_of_count (X := kiteGraph 0) (h.2.trans_lt ?_)
        rw [count_union k0, count_union k0, w01, w00]
        omega
  -- The longer kites with pairs.
  have pairs (r : Fin 5) (hr : 1 ≤ r) (b : ℕ) {s : ℕ}
      (run : Run (fun H => Avoids specials H ∧ count (kiteGraph 1) H < 6 + r) s e)
      (hs : s = 6 + r + 2 * (3 * 2 ^ b) - 5) :
      Run (fun H => Avoids specials H ∧ count (kiteGraph 1) H < 6 + r + 1) (6 + r + 2 * b) e := by
    have w := count_kite hr
    have := Run.pairs (A := kiteGraph r) (L := specials) k1
      (not_embeds_of_size (by rw [size_pair, size_kite]; omega))
      (fun b i => ((avoids_kite r).union (avoids_copies avoids_pair b)).union (avoids_dots i))
      (by rw [count_pair_kite, size_kite]) b 0 (e := e)
      (by
        rw [size_kite, w, Nat.zero_add, ← hs]
        exact run.mono fun H h => ⟨h.1, .inl h.2⟩)
    rw [size_kite, w] at this
    exact this.mono fun H ⟨h, h'⟩ => ⟨h, by rcases h' with h' | ⟨h', -⟩ <;> omega⟩
  have run := pairs 2 (by decide) 4 run (by decide)
  have run := pairs 3 (by decide) 1 run (by decide)
  have run := pairs 4 (by decide) 0 run (by decide)
  -- The special graphs.
  have front {L : List Cubic} {X : Cubic} {s : ℕ} (hX : X.size ≤ s) (hL : Avoids L X)
      (run : Run (Avoids (L ++ [X])) (s + 1) e) : Run (Avoids L) s e :=
    BadRun.cons X hX hL (fun H h Y hY => h Y (List.mem_append_left _ hY))
      (fun H h => h X (by simp)) run
  have run : Run (Avoids specials) 10 e := run.mono fun _ h => h.1
  have run : Run (Avoids (specials.take 5)) 9 e := front (X := small cherry (by decide +kernel))
    (by simp) (by simp [Avoids, specials]; exact not_cherry) run
  have run : Run (Avoids (specials.take 4)) 8 e := front (X := small twoLeaves (by decide +kernel))
    (by simp) (by simp [Avoids, specials]; exact not_twoLeaves) run
  have run : Run (Avoids (specials.take 3)) 7 e := front (X := small heptagon (by decide +kernel))
    (by simp) (by
      simp [Avoids, specials]
      exact ⟨tetra_not_heptagon, bipartite_not_heptagon, hexagon_not_heptagon⟩) run
  have run : Run (Avoids (specials.take 2)) 6 e := front (X := small hexagon (by decide +kernel))
    (by simp) (by simp [Avoids, specials]; exact ⟨tetra_not_hexagon, bipartite_not_hexagon⟩) run
  have run : Run (Avoids (specials.take 1)) 5 e := front (X := small bipartite (by decide +kernel))
    (by simp) (by simp [Avoids, specials]; exact tetra_not_bipartite) run
  have run : Run (Avoids []) 4 e := front (X := small tetra (by decide +kernel))
    (by simp) (by simp [Avoids]) run
  exact run.mono fun _ _ => trivial

/-! ### Consequences -/

/-- TREE as a function on the natural numbers, with its longest sequences. -/
theorem exists_longest : ∃ g : ℕ → ℕ, (∀ n, tree n = g n) ∧ (∀ n, 2 ≤ n → n < g n) ∧
    ∀ n, LabelledTree.Admissible n (g n) := by
  obtain ⟨g, hg, grow⟩ := TreeIterates.exists_nat
  refine ⟨g, hg, grow, fun n => by_contra fun h => ?_⟩
  have shorter : tree n ≤ (g n - 1 : ℕ) := supOf_le fun m hm => Nat.cast_le.mpr (by
    have : m ≤ g n := Nat.cast_le.mp ((le_supOf hm).trans_eq (hg n))
    have : m ≠ g n := fun h' => h (h' ▸ hm)
    omega)
  have : g n ≤ g n - 1 := Nat.cast_le.mp ((hg n).symm.trans_le shorter)
  exact h ((by omega : g n = 0) ▸ ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩)

/-- Iterating a function that increases its argument does not lead below the start. -/
theorem iterate_ge {g : ℕ → ℕ} (grow : ∀ n, 2 ≤ n → n < g n) (d n : ℕ) (hn : 2 ≤ n) :
    n ≤ g^[d] n := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grow _ (hn.trans ih)).le

/-- Iterating TREE, starting at TREE(TREE(17)), stays below SSCG(3) for as many steps. -/
theorem iterate_lt_sscg {g : ℕ → ℕ} (hg : ∀ n, LabelledTree.Admissible n (g n))
    (grow : ∀ n, 2 ≤ n → n < g n) :
    ((g^[g (g 17)] (g (g 17)) : ℕ) : ℕ∞) < sscg 3 := by
  obtain ⟨e, he, run⟩ := exists_run hg grow
  have h₁ := grow 17 (by decide)
  have h₂ := grow (g 17) (by omega)
  have h₃ := iterate_ge grow (g (g 17)) (g (g 17)) (by omega)
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le (run.le_sscg (k := 3) (by omega))

/-- For large n a domino with pairs doubles the unused budget often enough to pay for the codes of
trees with n labels. -/
theorem le_sscg_of_large {n m : ℕ} (hn : 14 ≤ n) (hm : LabelledTree.Admissible n m) :
    ((m + 1 : ℕ) : ℕ∞) ≤ sscg n := by
  obtain ⟨b, u, hb, hu, rfl⟩ : ∃ b u, 4 ≤ b ∧ u ≤ 1 ∧ n = 5 + 2 * b + u :=
    ⟨(n - 5) / 2, (n - 5) % 2, by omega, by omega, by omega⟩
  have power : b + 9 ≤ 2 ^ b := by
    clear hm hn
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ b _ ih => rw [Nat.pow_succ]; omega
  have codes := run_of_trees (A := dots 0)
    (s := (kiteGraph 0).size + 2 * ((u + 3) * 2 ^ b) - 5)
    (fun T => (piece_tree T).not_dots 0) hm (by
      have : 3 * 2 ^ b ≤ (u + 3) * 2 ^ b := Nat.mul_le_mul_right _ (Nat.le_add_left 3 u)
      rw [size_dots, size_kite]
      change 0 + _ ≤ 6 + _ - 5 + 1
      omega)
  have run := Run.pairs (X := kiteGraph 0) (A := kiteGraph 0) (L := []) (piece_kite 0)
    (not_embeds_of_size (by rw [size_pair, size_kite]; decide)) (fun b i => by simp [Avoids])
    (by rw [count_pair_kite, size_kite]) b u (codes.mono fun H hH => ⟨by simp [Avoids], .inl ?_⟩)
  · rw [size_kite] at run
    change Run _ (6 + 2 * b + u) (6 + _ - 5 + _) at run
    rw [show 6 + 2 * b + u = 5 + 2 * b + u + 1 by omega] at run
    refine run.le_sscg ?_
    have := Nat.le_mul_of_pos_right m (show 0 < 5 + 2 * b + u + 12 by omega)
    have : 3 * 2 ^ b ≤ (u + 3) * 2 ^ b := Nat.mul_le_mul_right _ (Nat.le_add_left 3 u)
    omega
  · obtain ⟨T, j⟩ := hH
    rw [count_union (piece_kite 0), count_union (piece_kite 0), count_dots (piece_kite 0),
      count_kite_tree, count_dots (piece_kite 0), count_kite le_rfl]
    decide

end Googology.SubcubicRun
