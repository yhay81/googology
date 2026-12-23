import Googology.Notation.PathForest
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Edge cuts and embeddings of subcubic graphs

The cut of a set A of vertices consists of the edges that leave A. Suppose G is drawn in H, with
its edges as paths that are disjoint away from the images of vertices. Every edge of G that leaves
the preimage of A is drawn as a path that leaves A, and two of these paths never use the same edge
of H. So the cut of the preimage of A is at most as large as the cut of A.

We keep only this property. A cut embedding is an injection on vertices for which no cut grows
under preimages. The relation is transitive, and sets A with at most two leaving edges are enough
to refute it in all the cases we need.

The weight of X in G is the number of vertices of G in components that contain a copy of X. It
cannot decrease under a cut embedding.
-/

namespace Googology.EdgeCut

variable {U V W : Type*}

/-- The edges of G that leave B, directed outwards. -/
def cut (G : SimpleGraph V) (B : Set V) : Set (V × V) :=
  {e | e.1 ∈ B ∧ e.2 ∉ B ∧ G.Adj e.1 e.2}

/-- The function f does not increase cuts under preimages. -/
def IsCutEmbedding (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W) : Prop :=
  ∀ A, (cut G (f ⁻¹' A)).encard ≤ (cut H A).encard

/-- There is an injection on vertices under which no cut grows. -/
def CutEmbeds (G : SimpleGraph V) (H : SimpleGraph W) : Prop := ∃ f, IsCutEmbedding G H f

theorem IsCutEmbedding.trans {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : U ↪ V} {g : V ↪ W} (hf : IsCutEmbedding F G f) (hg : IsCutEmbedding G H g) :
    IsCutEmbedding F H (f.trans g) := fun A => (hf (g ⁻¹' A)).trans (hg A)

theorem CutEmbeds.trans {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : CutEmbeds F G) (h' : CutEmbeds G H) : CutEmbeds F H := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨_, hf.trans hg⟩

/-- An injective map that preserves edges is a cut embedding. -/
theorem isCutEmbedding_of_adj {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (h : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) : IsCutEmbedding G H f := fun _ =>
  Set.encard_le_encard_of_injOn (f := Prod.map f f) (fun _ he => ⟨he.1, he.2.1, h _ _ he.2.2⟩)
    (f.injective.prodMap f.injective).injOn

/-- A drawing of G in H is a cut embedding. -/
theorem cutEmbeds_of_embeds {G H : SubcubicGraph} (h : G.Embeds H) :
    CutEmbeds G.graph H.graph := by
  obtain ⟨f, path, -, avoid, disjoint⟩ := h
  refine ⟨f, fun A => ?_⟩
  -- The path drawn for an edge that leaves the preimage of A uses an edge that leaves A.
  have leave (e : Fin G.size × Fin G.size) (he : e ∈ cut G.graph (f ⁻¹' A)) :
      ∃ d ∈ cut H.graph A, ∃ e' : G.Edge, (e'.val = e ∨ e'.val = e.swap) ∧
        d.1 ∈ (path e').support ∧ d.2 ∈ (path e').support := by
    obtain ⟨x, y⟩ := e
    obtain ⟨hx, hy, adj⟩ := he
    dsimp only at hx hy adj
    rcases lt_or_gt_of_ne adj.ne with h | h
    · obtain ⟨d, hd, h₁, h₂⟩ := (path ⟨(x, y), h, adj⟩).exists_boundary_dart A hx hy
      exact ⟨d.toProd, ⟨h₁, h₂, d.adj⟩, ⟨(x, y), h, adj⟩, .inl rfl,
        SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd,
        SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd⟩
    · obtain ⟨d, hd, h₁, h₂⟩ :=
        (path ⟨(y, x), h, adj.symm⟩).exists_boundary_dart Aᶜ hy (not_not.mpr hx)
      exact ⟨d.toProd.swap, ⟨not_not.mp h₂, h₁, d.adj.symm⟩, ⟨(y, x), h, adj.symm⟩, .inr rfl,
        SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd,
        SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd⟩
  choose exit mem leave using leave
  refine Function.Embedding.encard_le ⟨fun e => ⟨exit e e.2, mem e e.2⟩, ?_⟩
  rintro ⟨e, he⟩ ⟨d, hd⟩ hed
  replace hed := congrArg Subtype.val hed
  refine Subtype.ext ?_
  dsimp only at hed ⊢
  obtain ⟨e', same, hf, hs⟩ := leave e he
  obtain ⟨d', same', hf', hs'⟩ := leave d hd
  have h₁ := (mem e he).1
  have h₂ := (mem e he).2.1
  rw [← hed] at hf' hs'
  -- An edge on two of the paths would join images of vertices, which are ends of both edges.
  have ends (v) : v = e'.val.1 ∨ v = e'.val.2 ↔ v = e.1 ∨ v = e.2 := by
    rcases same with h | h <;> rw [h]
    exact or_comm
  have ends' (v) : v = d'.val.1 ∨ v = d'.val.2 ↔ v = d.1 ∨ v = d.2 := by
    rcases same' with h | h <;> rw [h]
    exact or_comm
  have ⟨hx, hy, _⟩ := he
  have ⟨hx', hy', _⟩ := hd
  have inside {v} (hv : f v ∈ A) (h : v = e.1 ∨ v = e.2) : v = e.1 :=
    h.resolve_right fun h => hy (h ▸ hv)
  have inside' {v} (hv : f v ∈ A) (h : v = d.1 ∨ v = d.2) : v = d.1 :=
    h.resolve_right fun h => hy' (h ▸ hv)
  have outside {v} (hv : f v ∉ A) (h : v = e.1 ∨ v = e.2) : v = e.2 :=
    h.resolve_left fun h => hv (h ▸ hx)
  have outside' {v} (hv : f v ∉ A) (h : v = d.1 ∨ v = d.2) : v = d.2 :=
    h.resolve_left fun h => hv (h ▸ hx')
  by_cases h : e' = d'
  · have both (v) : v = e.1 ∨ v = e.2 ↔ v = d.1 ∨ v = d.2 := by rw [← ends, h, ends']
    exact Prod.ext (inside' hx ((both _).mp (.inl rfl))) (outside' hy ((both _).mp (.inr rfl)))
  · obtain ⟨v, hv⟩ := disjoint _ _ h _ hf hf'
    obtain ⟨w, hw⟩ := disjoint _ _ h _ hs hs'
    rw [← hv] at hf hf' h₁
    rw [← hw] at hs hs' h₂
    exact Prod.ext
      ((inside h₁ ((ends v).mp (avoid _ _ hf))).symm.trans
        (inside' h₁ ((ends' v).mp (avoid _ _ hf'))))
      ((outside h₂ ((ends w).mp (avoid _ _ hs))).symm.trans
        (outside' h₂ ((ends' w).mp (avoid _ _ hs'))))

/-! ### Counting leaving edges -/

theorem cut_le_one {G : SimpleGraph V} {B : Set V} {a b : V}
    (h : ∀ x y, x ∈ B → y ∉ B → G.Adj x y → x = a ∧ y = b) : (cut G B).encard ≤ 1 :=
  (Set.encard_le_encard (t := {(a, b)}) fun e (he : e ∈ cut G B) =>
    Prod.ext_iff.mpr (h _ _ he.1 he.2.1 he.2.2)).trans_eq (Set.encard_singleton _)

theorem cut_le_two {G : SimpleGraph V} {B : Set V} {a b c d : V}
    (h : ∀ x y, x ∈ B → y ∉ B → G.Adj x y → x = a ∧ y = b ∨ x = c ∧ y = d) :
    (cut G B).encard ≤ 2 :=
  ((Set.encard_le_encard (t := {(a, b), (c, d)}) fun e (he : e ∈ cut G B) =>
    (h _ _ he.1 he.2.1 he.2.2).imp Prod.ext_iff.mpr Prod.ext_iff.mpr).trans
      (Set.encard_insert_le _ _)).trans_eq (by rw [Set.encard_singleton]; rfl)

/-- Two edges leaving a set with a cut of size at most one are equal. -/
theorem eq_of_cut_le_one {G : SimpleGraph V} {B : Set V} (h : (cut G B).encard ≤ 1) {e d : V × V}
    (he : e ∈ cut G B) (hd : d ∈ cut G B) : e = d := Set.encard_le_one_iff.mp h _ _ he hd

/-- Among three edges leaving a set with a cut of size at most two, two are equal. -/
theorem eq_of_cut_le_two {G : SimpleGraph V} {B : Set V} (h : (cut G B).encard ≤ 2)
    {e₁ e₂ e₃ : V × V} (h₁ : e₁ ∈ cut G B) (h₂ : e₂ ∈ cut G B) (h₃ : e₃ ∈ cut G B) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  by_contra! hne
  have three := Set.encard_eq_three.mpr ⟨e₁, e₂, e₃, hne.1, hne.2.1, hne.2.2, rfl⟩
  have := Set.encard_le_encard (s := {e₁, e₂, e₃}) (t := cut G B) (by
    rintro _ (rfl | rfl | rfl) <;> assumption)
  rw [three] at this
  exact absurd (this.trans h) (by decide)

/-! ### Components -/

/-- Only the empty set and the set of all vertices have an empty cut. -/
def Linked (G : SimpleGraph V) : Prop := ∀ B, cut G B = ∅ → B = ∅ ∨ B = Set.univ

/-- If ι maps G onto a union of components of H, then it does not change cuts. -/
theorem cut_image_le {G : SimpleGraph V} {H : SimpleGraph W} (ι : V ↪ W)
    (hι : ∀ x y, H.Adj (ι x) y → ∃ y', y = ι y' ∧ G.Adj x y') (A : Set V) :
    (cut H (ι '' A)).encard ≤ (cut G A).encard := by
  refine (Set.encard_le_encard (t := Prod.map ι ι '' cut G A) ?_).trans_eq
    ((ι.injective.prodMap ι.injective).encard_image _)
  rintro ⟨_, y⟩ ⟨⟨x, hx, rfl⟩, hy, adj⟩
  obtain ⟨y', rfl, adj'⟩ := hι _ _ adj
  exact ⟨(x, y'), ⟨hx, fun h => hy ⟨_, h, rfl⟩, adj'⟩, rfl⟩

/-- If all images lie in the image of ι, whose cuts agree with those of H, then we get an embedding
in G. -/
theorem IsCutEmbedding.restrict {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : U ↪ W} (hf : IsCutEmbedding F H f) (ι : V ↪ W)
    (hι : ∀ x y, H.Adj (ι x) y → ∃ y', y = ι y' ∧ G.Adj x y') (range : ∀ u, f u ∈ Set.range ι) :
    ∃ g, IsCutEmbedding F G g ∧ ∀ u, ι (g u) = f u := by
  choose g hg using range
  refine ⟨⟨g, fun x y h => f.injective (by rw [← hg, h, hg])⟩, fun A => ?_, hg⟩
  have pre : f ⁻¹' (ι '' A) = g ⁻¹' A := by
    ext u
    simp only [Set.mem_preimage, ← hg u, ι.injective.mem_set_image]
  exact (pre ▸ hf (ι '' A)).trans (cut_image_le ι hι A)

theorem IsCutEmbedding.cut_preimage_eq_empty {G : SimpleGraph V} {H : SimpleGraph W} {f : V ↪ W}
    (hf : IsCutEmbedding G H f) {A : Set W} (hA : cut H A = ∅) : cut G (f ⁻¹' A) = ∅ := by
  have := hf A
  rwa [hA, Set.encard_empty, nonpos_iff_eq_zero, Set.encard_eq_zero] at this

theorem sum_adj_inl_right {G : SimpleGraph V} {H : SimpleGraph W} (x : V) (y : V ⊕ W)
    (h : (G ⊕g H).Adj (Function.Embedding.inl x) y) : ∃ y', y = Function.Embedding.inl y' ∧
      G.Adj x y' := by
  cases y with
  | inl y => exact ⟨y, rfl, SimpleGraph.sum_adj_inl.mp h⟩
  | inr y => exact absurd h (SimpleGraph.not_adj_sum_inl_inr _ _)

theorem sum_adj_inr_right {G : SimpleGraph V} {H : SimpleGraph W} (x : W) (y : V ⊕ W)
    (h : (G ⊕g H).Adj (Function.Embedding.inr x) y) : ∃ y', y = Function.Embedding.inr y' ∧
      H.Adj x y' := by
  cases y with
  | inl y => exact absurd h.symm (SimpleGraph.not_adj_sum_inl_inr _ _)
  | inr y => exact ⟨y, rfl, SimpleGraph.sum_adj_inr.mp h⟩

/-- The image of a connected graph in a disjoint union lies on one side. -/
theorem Linked.range_sum {X : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    (hX : Linked X) {f : U ↪ V ⊕ W} (hf : IsCutEmbedding X (G ⊕g H) f) :
    (∀ u, f u ∈ Set.range (Function.Embedding.inl : V ↪ V ⊕ W)) ∨
      ∀ u, f u ∈ Set.range (Function.Embedding.inr : W ↪ V ⊕ W) := by
  have empty : cut (G ⊕g H) (Set.range Sum.inl) = ∅ := by
    ext ⟨_ | _, _ | _⟩ <;> simp [cut]
  rcases hX _ (hf.cut_preimage_eq_empty empty) with h | h
  · refine .inr fun u => ?_
    cases hu : f u with
    | inl v => exact (h.le (show f u ∈ Set.range Sum.inl from ⟨v, hu.symm⟩)).elim
    | inr v => exact ⟨v, rfl⟩
  · exact .inl fun u => h.ge (Set.mem_univ u)

/-- A connected graph embeds into one side of a disjoint union. -/
theorem Linked.of_sum {X : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} (hX : Linked X)
    (h : CutEmbeds X (G ⊕g H)) : CutEmbeds X G ∨ CutEmbeds X H := by
  obtain ⟨f, hf⟩ := h
  refine (hX.range_sum hf).imp (fun h => ?_) fun h => ?_
  · obtain ⟨g, hg, -⟩ := hf.restrict _ sum_adj_inl_right h
    exact ⟨g, hg⟩
  · obtain ⟨g, hg, -⟩ := hf.restrict _ sum_adj_inr_right h
    exact ⟨g, hg⟩

/-! ### Weights -/

/-- The vertex v lies in the same component as some copy of X in G. -/
def Near (X : SimpleGraph U) (G : SimpleGraph V) (v : V) : Prop :=
  ∃ g, IsCutEmbedding X G g ∧ ∃ x, ∀ A, cut G A = ∅ → v ∈ A → g x ∈ A

/-- The number of vertices in components that contain a copy of X. -/
noncomputable def weight (X : SimpleGraph U) (G : SimpleGraph V) : ℕ := {v | Near X G v}.ncard

theorem Near.map {X : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} {f : V ↪ W}
    (hf : IsCutEmbedding G H f) {v : V} (h : Near X G v) : Near X H (f v) := by
  obtain ⟨g, hg, x, hx⟩ := h
  exact ⟨_, hg.trans hf, x, fun A hA hv => hx _ (hf.cut_preimage_eq_empty hA) hv⟩

/-- A graph does not embed in a graph of smaller weight. -/
theorem CutEmbeds.weight_le {X : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} [Finite W]
    (h : CutEmbeds G H) : weight X G ≤ weight X H := by
  obtain ⟨f, hf⟩ := h
  exact Set.ncard_le_ncard_of_injOn f (fun _ hv => hv.map hf) f.injective.injOn

theorem weight_eq_zero {X : SimpleGraph U} {G : SimpleGraph V} (h : ¬ CutEmbeds X G) :
    weight X G = 0 := by
  rw [weight, show {v | Near X G v} = ∅ from
    Set.eq_empty_of_forall_notMem fun v ⟨g, hg, _⟩ => h ⟨g, hg⟩, Set.ncard_empty]

theorem weight_eq_card {X : SimpleGraph U} {G : SimpleGraph V} [Nonempty U] (hG : Linked G)
    (h : CutEmbeds X G) : weight X G = Nat.card V := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨u⟩ := ‹Nonempty U›
  rw [weight, show {v | Near X G v} = Set.univ from Set.eq_univ_of_forall fun v =>
    ⟨g, hg, u, fun A hA hv => (hG A hA).elim (fun h => (h.le hv).elim)
      fun h => h.ge (Set.mem_univ _)⟩, Set.ncard_univ]

/-- A copy of X in the same component as v lies in every union of components that contains v. -/
theorem Near.restrict {X : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} (hX : Linked X)
    (ι : V ↪ W) (hι : ∀ x y, H.Adj (ι x) y → ∃ y', y = ι y' ∧ G.Adj x y') {v : V}
    (h : Near X H (ι v)) : Near X G v := by
  obtain ⟨g, hg, x, hx⟩ := h
  have closed {A : Set V} (hA : cut G A = ∅) : cut H (ι '' A) = ∅ := by
    have := cut_image_le ι hι A
    rwa [hA, Set.encard_empty, nonpos_iff_eq_zero, Set.encard_eq_zero] at this
  have whole := hg.cut_preimage_eq_empty (closed (A := Set.univ) (by simp [cut]))
  have range (u) : g u ∈ Set.range ι := by
    rcases hX _ whole with h | h
    · exact (h.le (hx _ (closed (by simp [cut])) ⟨v, trivial, rfl⟩)).elim
    · obtain ⟨y, -, hy⟩ := h.ge (Set.mem_univ u)
      exact ⟨y, hy⟩
  obtain ⟨g', hg', eq⟩ := hg.restrict ι hι range
  refine ⟨g', hg', x, fun A hA hv => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hx _ (closed hA) ⟨v, hv, rfl⟩
  exact ι.injective (hy'.trans (eq x).symm) ▸ hy

/-- Weights add up over disjoint unions. -/
theorem weight_sum {X : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    [Finite W] (hX : Linked X) : weight X (G ⊕g H) = weight X G + weight X H := by
  have split : {v | Near X (G ⊕g H) v} =
      Sum.inl '' {v | Near X G v} ∪ Sum.inr '' {v | Near X H v} := by
    ext v
    cases v with
    | inl v =>
      simpa using ⟨Near.restrict hX .inl sum_adj_inl_right, Near.map (f := .inl)
        (isCutEmbedding_of_adj _ fun _ _ => SimpleGraph.sum_adj_inl.mpr)⟩
    | inr v =>
      simpa using ⟨Near.restrict hX .inr sum_adj_inr_right, Near.map (f := .inr)
        (isCutEmbedding_of_adj _ fun _ _ => SimpleGraph.sum_adj_inr.mpr)⟩
  rw [weight, split, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  · rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, h⟩
    cases h

end Googology.EdgeCut
