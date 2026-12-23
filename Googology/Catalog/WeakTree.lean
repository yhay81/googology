import Googology.Catalog.Trees
import Googology.Notation.ForkTree
import Googology.Notation.SmallTree
import Googology.Notation.BadSequence
import Googology.Notation.Kruskal

/-!
# Kruskal’s weak tree function

A larger starting budget lets an unlabelled tree sequence grow longer.
-/

namespace Googology

/-- Kruskal's weak tree function tree(n) uses unlabelled rooted trees, represented with a
single possible vertex label. The ith tree may have i+n vertices, counting i from one.
No earlier tree may embed in a later one by an injection preserving lowest common ancestors.
Giroux (2026), Definitions 3–4. Uppercase TREE(n) uses n labels and a different size budget. -/
@[googol_node "Weak tree({})"]
noncomputable def weakTree : Fn := fun n => supOf fun m =>
  ∃ T : Fin m → LabelledTree 1, (∀ i, (T i).size ≤ i.val + 1 + n) ∧
    ∀ i j, i < j → ¬ (T i).Embeds (T j)

@[googol_edge] theorem weakTree_zero_eq_tree_one : weakTree 0 = tree 1 := rfl

@[googol_edge] theorem weakTree_mono : Monotone weakTree := by
  intro k l h
  apply supOf_le
  rintro m ⟨T, bound, bad⟩
  exact le_supOf ⟨T, fun i => (bound i).trans (Nat.add_le_add_left h _), bad⟩

/-- The two-vertex chain followed by a singleton is longest at budget one. -/
@[googol_edge] theorem weakTree_one : weakTree 1 = 2 := by
  change supOf _ = ((2 : ℕ) : ℕ∞)
  apply supOf_eq
  · let T : Fin 2 → LabelledTree 1 := ![.chain 1 0, .singleton 0]
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j h
      have cases₂ : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
      obtain ⟨rfl, rfl⟩ := cases₂ i j h
      rintro ⟨f, _⟩
      exact (by decide : ¬ (T 0).size ≤ (T 1).size) (Fin.le_of_embedding f)
  · rintro m ⟨T, bound, bad⟩
    by_contra! h
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    let c : Fin m := ⟨2, by omega⟩
    have ab : a < b := show (0 : ℕ) < 1 by decide
    have bc : b < c := show (1 : ℕ) < 2 by decide
    have small {i j : Fin m} (ij : i < j) : ¬ (T i).size ≤ 1 := fun s =>
      bad i j ij (LabelledTree.embeds_of_size_one s ⟨0, (T j).inhabited⟩ fun _ => Subsingleton.elim ..)
    have haMax : (T a).size ≤ 2 := bound a
    have ha : (T a).size = 2 := by have := small ab; omega
    have hb : 2 ≤ (T b).size := by have := small bc; omega
    exact bad a b ab (LabelledTree.embeds_of_size_two ha hb fun _ _ => Subsingleton.elim ..)

/-- The cherry followed by paths on 4, 3, 2 and 1 vertices has length five. Conversely, after a
first tree with three vertices the remaining trees embed in one another as soon as their sizes
allow, so sizes strictly decrease from at most four at the second tree. A smaller first tree
ends the sequence sooner. -/
@[googol_edge]
theorem weakTree_two : weakTree 2 = 5 := by
  change supOf _ = ((5 : ℕ) : ℕ∞)
  apply supOf_eq
  · let T : Fin 5 → LabelledTree 1 :=
      ![SmallTree.cherry, .chain 3 0, .chain 2 0, .chain 1 0, .chain 0 0]
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j h emb
      by_cases hi : i = 0
      · subst hi
        have chains : ∀ j : Fin 5, 0 < j → ∃ n, T j = .chain n 0 := by
          intro j hj
          fin_cases j
          · exact absurd hj (by decide)
          all_goals exact ⟨_, rfl⟩
        obtain ⟨n, hn⟩ := chains j h
        exact SmallTree.cherry_not_embeds_chain n (hn ▸ emb)
      · obtain ⟨f, _⟩ := emb
        have sizes : ∀ i j : Fin 5, i ≠ 0 → i < j → (T j).size < (T i).size := by decide
        exact absurd (Fin.le_of_embedding f) (sizes i j hi h).not_ge
  · rintro m ⟨T, bound, bad⟩
    by_contra! h
    let t (i : Fin 6) : Fin m := i.castLE h
    have bad' {i j : Fin 6} (hij : i < j) : ¬ (T (t i)).Embeds (T (t j)) := bad _ _ hij
    have big {i j : Fin 6} (hij : i < j) : 2 ≤ (T (t i)).size := by
      by_contra! s
      exact bad' hij (LabelledTree.embeds_of_size_one (by omega) ⟨0, (T (t j)).inhabited⟩
        fun _ => Subsingleton.elim ..)
    have first : (T (t 0)).size ≤ 3 := bound (t 0)
    have second : (T (t 1)).size ≤ 4 := bound (t 1)
    have three : (T (t 0)).size = 3 := by
      by_contra hne
      have := big (show (0 : Fin 6) < 1 by decide)
      exact bad' (show (0 : Fin 6) < 1 by decide) (LabelledTree.embeds_of_size_two (by omega)
        (big (show (1 : Fin 6) < 2 by decide)) fun _ _ => Subsingleton.elim ..)
    have drop {i j : Fin 6} (hi : 0 < i) (hij : i < j) : (T (t j)).size < (T (t i)).size := by
      by_contra! s
      exact bad' hij (SmallTree.embeds_of_avoid three (bad' hi) (bad' (hi.trans hij)) s)
    have := drop (i := 1) (j := 2) (by decide) (by decide)
    have := drop (i := 2) (j := 3) (by decide) (by decide)
    have := drop (i := 3) (j := 4) (by decide) (by decide)
    have := drop (i := 4) (j := 5) (by decide) (by decide)
    have := (T (t 5)).inhabited
    omega

/-- After two trees with three pairwise incomparable vertices, use forks, which have one branch
vertex and two legs, and then paths. An embedding between forks can shrink neither the stem nor
either leg, so it suffices that (stem, shorter leg, longer leg) decreases lexicographically.
Extending the longer leg to the full budget each time the shorter one loses a vertex doubles the
step number, and this happens 51 times. The sequence is Giroux's. -/
@[googol_edge]
theorem weakTree_three_lower : 844424930131960 ≤ weakTree 3 := by
  obtain ⟨T, bound, bad⟩ := BadRun.toFin (m := 844424930131960) ForkTree.giroux_run
  exact le_supOf (m := 844424930131960) ⟨T, fun i => (bound i).trans (by omega), bad⟩

/-- Every tree(n) is finite, because Kruskal's theorem rules out an infinite bad sequence of trees
and the size bound leaves finitely many candidates at each position. -/
@[googol_edge]
theorem weakTree_finite : Fn.AllFinite weakTree := fun n =>
  BadSequence.supOf_ne_top (S := fun i => {T : LabelledTree 1 | T.size ≤ i + 1 + n})
    Kruskal.wellQuasiOrdered_embeds fun _ => Kruskal.finite_size_le _

end Googology
