import Googology.Graph.Attr
import Googology.Notation.Subcubic
import Mathlib.Data.Fin.Pigeonhole

/-!
# Friedman's subcubic graph numbers

Harvey Friedman defined SSCG in his 2006 note *Subcubic Graph Numbers*. The graphs can be
disconnected and can have isolated vertices. His comparison with TREE(3) singles out SSCG(13).
-/

namespace Googology

/-- SSCG(n) is the maximum length of a sequence of finite simple graphs of maximum degree three.
Graph i may have up to i + n vertices, counting from i = 1. No earlier graph may be drawn inside a
later one by replacing its edges with internally disjoint paths. The empty graph is allowed.
Harvey Friedman, FOM 274, *Subcubic Graph Numbers* (2006). -/
@[googol_node "SSCG({})"]
noncomputable def sscg : Fn := fun k => supOf (SubcubicGraph.Admissible k)

/-- Increasing the vertex budget preserves every admissible sequence. -/
@[googol_edge]
theorem sscg_monotone : Monotone sscg := by
  intro k l h
  apply supOf_le
  rintro m ⟨G, bound, bad⟩
  exact le_supOf ⟨G, fun i => (bound i).trans (Nat.add_le_add_left h _), bad⟩

/-- Use edgeless graphs on k + 1, k, …, 0 vertices. Each is too large to inject into the next. -/
theorem le_sscg (k : ℕ) : ((k + 2 : ℕ) : ℕ∞) ≤ sscg k := by
  apply le_supOf
  refine ⟨fun i => .edgeless (k + 1 - i.val), fun i => ?_, ?_⟩
  · change k + 1 - i.val ≤ i.val + 1 + k
    omega
  · rintro i j hij ⟨f, _⟩
    have h : k + 1 - i.val ≤ k + 1 - j.val := Fin.le_of_injective f f.injective
    have := j.isLt
    change i.val < j.val at hij
    omega

/-- A nonempty sequence exists with one extra vertex. -/
@[googol_edge]
theorem one_le_sscg_one : 1 ≤ sscg 1 := (by decide : (1 : ℕ∞) ≤ 3).trans (le_sscg 1)


private theorem embeds_of_edges {G H : SubcubicGraph}
    (f : Fin G.size ↪ Fin H.size)
    (hf : ∀ {u v}, G.graph.Adj u v → H.graph.Adj (f u) (f v)) : G.Embeds H := by
  refine ⟨f, fun e => (hf e.property.2).toWalk, fun e => (hf e.property.2).isPath_toWalk, ?_, ?_⟩
  · intro e v hv
    simpa only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.mem_nil_iff,
      or_false, f.injective.eq_iff] using hv
  · intro e _ _ v hv _
    simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with he | he
    · exact ⟨e.val.1, he.symm⟩
    · exact ⟨e.val.2, he.symm⟩

private theorem embeds_of_no_edges {G H : SubcubicGraph} (hsize : G.size ≤ H.size)
    (hG : ∀ u v, ¬ G.graph.Adj u v) : G.Embeds H :=
  embeds_of_edges (Fin.castLEEmb hsize) fun h => (hG _ _ h).elim

private theorem embeds_into_an_edge {G H : SubcubicGraph} (hG : G.size ≤ 2)
    {a b : Fin G.size} (hab : a ≠ b) {c d : Fin H.size}
    (hcd : H.graph.Adj c d) : G.Embeds H := by
  have ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have cover (i : Fin G.size) : i = a ∨ i = b := by
    by_contra! hi
    have ha : i.val ≠ a.val := fun h => hi.1 (Fin.ext h)
    have hb : i.val ≠ b.val := fun h => hi.2 (Fin.ext h)
    have := i.isLt
    have := a.isLt
    have := b.isLt
    omega
  let f : Fin G.size ↪ Fin H.size :=
    ⟨fun i => if i = a then c else d, by
      intro i j hij
      rcases cover i with rfl | rfl <;> rcases cover j with rfl | rfl
      · rfl
      · exact (hcd.ne (by simpa [hab, hab.symm] using hij)).elim
      · exact (hcd.ne.symm (by simpa [hab, hab.symm] using hij)).elim
      · rfl⟩
  refine embeds_of_edges f ?_
  intro i j hij
  change H.graph.Adj (if i = a then c else d) (if j = a then c else d)
  rcases cover i with rfl | rfl <;> rcases cover j with rfl | rfl
  · exact (hij.ne rfl).elim
  · simpa [f, hab, hab.symm] using hcd
  · simpa [f, hab, hab.symm] using hcd.symm
  · exact (hij.ne rfl).elim

private def singleEdge : SubcubicGraph where
  size := 2
  graph := ⊤
  subcubic v := (Set.ncard_le_card _).trans (by simp)

private theorem singleEdge_not_embeds_edgeless (n : ℕ) :
    ¬ singleEdge.Embeds (.edgeless n) := by
  rintro ⟨f, p, _⟩
  let e : singleEdge.Edge := ⟨((0 : Fin 2), (1 : Fin 2)), by decide, by
    change (⊤ : SimpleGraph (Fin 2)).Adj 0 1
    simp⟩
  have noWalk {i j : Fin n} (w : (SubcubicGraph.edgeless n).graph.Walk i j) : i = j := by
    cases w with
    | nil => rfl
    | cons h _ => exact (show False from h).elim
  exact (ne_of_lt e.property.1) (f.injective (noWalk (p e)))

/-- An edge followed by the edgeless graphs on three, two, one and zero vertices.
Any admissible sequence has an edgeless tail whose sizes strictly decrease. -/
@[googol_edge]
theorem sscg_one : sscg 1 = 5 := by
  change supOf (SubcubicGraph.Admissible 1) = ((5 : ℕ) : ℕ∞)
  apply supOf_eq
  · let G (i : Fin 5) := if i.val = 0 then singleEdge else SubcubicGraph.edgeless (4 - i.val)
    refine ⟨G, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · simp only [G, hi, ite_true, singleEdge]
        omega
      · simp only [G, ite_eq_right hi, SubcubicGraph.edgeless]
        omega
    · intro i j hij
      have hij' : i.val < j.val := hij
      have hj : j.val ≠ 0 := by omega
      by_cases hi : i.val = 0
      · simpa only [G, hi, hj, ite_true, ite_false] using singleEdge_not_embeds_edgeless (4 - j.val)
      · rintro ⟨f, _⟩
        have hs := Fin.le_of_injective f f.injective
        simp only [G, ite_eq_right hi, ite_eq_right hj, SubcubicGraph.edgeless] at hs
        have := j.isLt
        omega
  · rintro m ⟨G, bound, bad⟩
    by_contra! hm
    let z : Fin m := ⟨0, by omega⟩
    have hz : (G z).size ≤ 2 := bound z
    have tail (i : Fin m) (hi : 0 < i.val) (u v : Fin (G i).size) : ¬ (G i).graph.Adj u v := by
      intro huv
      have hzi : z < i := hi
      by_cases h : ∃ a b, (G z).graph.Adj a b
      · obtain ⟨a, b, hab⟩ := h
        exact bad z i hzi (embeds_into_an_edge hz hab.ne huv)
      · have hlt : (G i).size < (G z).size := lt_of_not_ge fun hle =>
          bad z i hzi (embeds_of_no_edges hle fun a b hab => h ⟨a, b, hab⟩)
        have heq : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
        exact huv.ne heq
    have dec (i j : Fin m) (hi : 0 < i.val) (hij : i < j) : (G j).size < (G i).size :=
      lt_of_not_ge fun hle => bad i j hij (embeds_of_no_edges hle (tail i hi))
    let a : Fin m := ⟨1, by omega⟩
    let b : Fin m := ⟨2, by omega⟩
    let c : Fin m := ⟨3, by omega⟩
    let d : Fin m := ⟨4, by omega⟩
    let e : Fin m := ⟨5, by omega⟩
    have ha : (G a).size ≤ 3 := bound a
    have hab := dec a b (by change 0 < 1; decide) (by change 1 < 2; decide)
    have hbc := dec b c (by change 0 < 2; decide) (by change 2 < 3; decide)
    have hcd := dec c d (by change 0 < 3; decide) (by change 3 < 4; decide)
    have hde := dec d e (by change 0 < 4; decide) (by change 4 < 5; decide)
    omega

/-- With three extra vertices, the descending edgeless sequence has length five. -/
@[googol_edge]
theorem five_le_sscg_three : 5 ≤ sscg 3 := le_sscg 3

end Googology
