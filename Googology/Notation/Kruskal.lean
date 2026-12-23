import Googology.Notation.LabelledTree
import Mathlib.Data.Set.Card
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.WellFoundedSet

/-!
# Kruskal's tree theorem for finitely many labels

Every infinite sequence of finite rooted trees, with vertex labels from a finite set, has an
earlier tree that embeds in a later one with labels and lowest common ancestors preserved.

The proof is the minimal bad sequence argument of Nash-Williams (*On well-quasi-ordering finite
trees*, 1963). Suppose there is a bad sequence, and choose one whose terms are successively as
small as possible. The subtrees above the children of the roots are then well-quasi-ordered, since
a bad sequence of them could replace a tail of the minimal one by smaller trees. Higman's lemma
extends this to lists of such subtrees. So two trees of the sequence, one before the other, have
equal root labels, and the child subtrees of the first embed in distinct child subtrees of the
second. These embeddings glue to an embedding of the first tree, a contradiction.

A subtree is handled as a tree together with a vertex v, and stands for the vertices above v. This
way the vertices keep their numbers when we pass from a tree to the subtree above a child.
-/

namespace Googology.Kruskal

variable {k : ℕ}

/-! ### Two facts about well-quasi-orders -/

/-- Elements that lie below, and have smaller rank than, terms of a minimal bad sequence are
well-quasi-ordered. -/
theorem partiallyWellOrderedOn_of_minimal {α : Type*} {r : α → α → Prop} [IsTrans α r]
    {rank : α → ℕ} {f : ℕ → α} (bad : Set.PartiallyWellOrderedOn.IsBadSeq r Set.univ f)
    (minimal : ∀ n, Set.PartiallyWellOrderedOn.IsMinBadSeq r rank Set.univ n f) {C : Set α}
    (hC : ∀ c ∈ C, ∃ n, r c (f n) ∧ rank c < rank (f n)) : C.PartiallyWellOrderedOn r := by
  rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
  rintro g ⟨hg, badg⟩
  choose φ below smaller using fun i => hC (g i) (hg i)
  obtain ⟨i₀, first⟩ : ∃ i₀, ∀ i, φ i₀ ≤ φ i := by
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_lt.has_min (Set.range φ) ⟨_, 0, rfl⟩
    exact ⟨i, fun j => not_lt.mp (h _ ⟨j, rfl⟩)⟩
  -- Follow f up to position φ i₀, then continue with g from i₀.
  refine minimal (φ i₀) (fun n => if n < φ i₀ then f n else g (i₀ + (n - φ i₀)))
    (fun m hm => by simp [hm]) (by simpa using smaller i₀) ⟨fun _ => Set.mem_univ _, ?_⟩
  intro m n hmn h
  by_cases hn : n < φ i₀
  · simp only [hn, hmn.trans hn, ite_true] at h
    exact bad.2 m n hmn h
  by_cases hm : m < φ i₀
  · simp only [hn, hm, ite_true, ite_false] at h
    exact bad.2 m _ (hm.trans_le (first _)) (_root_.trans h (below _))
  · simp only [hn, hm, ite_false] at h
    exact badg _ _ (by omega) h

/-- If a list without repetitions is related termwise to a sublist of another one, then an
injective function chooses the related terms. -/
theorem exists_injOn_of_sublistForall₂ {α β : Type*} [Nonempty β] {R : α → β → Prop}
    {l : List α} {l' : List β} (h : List.SublistForall₂ R l l') (hl : l.Nodup) (hl' : l'.Nodup) :
    ∃ g : α → β, (∀ a ∈ l, g a ∈ l' ∧ R a (g a)) ∧ Set.InjOn g {a | a ∈ l} := by
  classical
  induction h with
  | nil => exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | cons_right _ ih =>
    obtain ⟨g, hg, inj⟩ := ih hl hl'.of_cons
    exact ⟨g, fun a ha => ⟨List.mem_cons_of_mem _ (hg a ha).1, (hg a ha).2⟩, inj⟩
  | @cons a b l l' hab _ ih =>
    obtain ⟨g, hg, inj⟩ := ih hl.of_cons hl'.of_cons
    have old {x} (hx : x ∈ l) : Function.update g a b x = g x :=
      Function.update_of_ne (ne_of_mem_of_not_mem hx hl.notMem) _ _
    have new {x} (hx : x ∈ l) : g x ≠ b := ne_of_mem_of_not_mem (hg x hx).1 hl'.notMem
    refine ⟨Function.update g a b, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hab
      · rw [old hx]
        exact ⟨List.mem_cons_of_mem _ (hg x hx).1, (hg x hx).2⟩
    · intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · rw [Function.update_self, old hy'] at hxy
        exact (new hy' hxy.symm).elim
      · rw [Function.update_self, old hx'] at hxy
        exact (new hx' hxy).elim
      · rw [old hx', old hy'] at hxy
        exact inj hx' hy' hxy

/-! ### Vertices and children -/

/-- The vertices of a tree, ordered by ancestry rather than by their numbers. -/
def Vertex (T : LabelledTree k) : Type := Fin T.size

instance (T : LabelledTree k) : SemilatticeInf (Vertex T) := T.ancestry
instance (T : LabelledTree k) : Finite (Vertex T) := inferInstanceAs (Finite (Fin T.size))
instance (T : LabelledTree k) : Nonempty (Vertex T) := ⟨⟨0, T.inhabited⟩⟩

variable {T : LabelledTree k}

/-- At most one child of v lies on the way to a given vertex. -/
theorem child_unique {v c d x : Vertex T} (hc : v ⋖ c) (hd : v ⋖ d) (hcx : c ≤ x) (hdx : d ≤ x) :
    c = d := by
  rcases T.ancestors_linear c d x hcx hdx with h | h
  · exact eq_of_le_of_not_lt (show c ≤ d from h) (hd.2 hc.lt)
  · exact (eq_of_le_of_not_lt (show d ≤ c from h) (hc.2 hd.lt)).symm

/-- Vertices above different children of v meet in v. -/
theorem inf_eq_of_children_ne {v c d x y : Vertex T} (hc : v ⋖ c) (hd : v ⋖ d) (hcx : c ≤ x)
    (hdy : d ≤ y) (hcd : c ≠ d) : x ⊓ y = v := by
  by_contra h
  have hv : v < x ⊓ y :=
    lt_of_le_of_ne (le_inf (hc.le.trans hcx) (hd.le.trans hdy)) (Ne.symm h)
  obtain ⟨e, he, hexy⟩ := exists_covBy_le_of_lt hv
  exact hcd ((child_unique hc he hcx (hexy.trans inf_le_left)).trans
    (child_unique he hd (hexy.trans inf_le_right) hdy))

/-! ### Embeddings of subtrees -/

/-- A tree with a chosen vertex, standing for the subtree of all vertices above it. -/
structure Subtree (k : ℕ) where
  tree : LabelledTree k
  root : Vertex tree

/-- An embedding of subtrees, given by a function on all vertices of the ambient tree of which
only the values above the root matter. -/
structure IsEmbedding (S T : Subtree k) (f : Vertex S.tree → Vertex T.tree) : Prop where
  above : ∀ x, S.root ≤ x → T.root ≤ f x
  label : ∀ x, S.root ≤ x → T.tree.label (f x) = S.tree.label x
  inf : ∀ x y, S.root ≤ x → S.root ≤ y → f (x ⊓ y) = f x ⊓ f y
  inj : Set.InjOn f (Set.Ici S.root)

/-- One subtree embeds in another. -/
def SubtreeEmbeds (S T : Subtree k) : Prop := ∃ f, IsEmbedding S T f

instance : IsPreorder (Subtree k) SubtreeEmbeds where
  refl _ := ⟨id, fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => rfl, Set.injOn_id _⟩
  trans _ _ _ := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨g ∘ f, fun x hx => hg.above _ (hf.above x hx),
      fun x hx => (hg.label _ (hf.above x hx)).trans (hf.label x hx),
      fun x y hx hy => (congrArg g (hf.inf x y hx hy)).trans
        (hg.inf _ _ (hf.above x hx) (hf.above y hy)),
      hg.inj.comp hf.inj hf.above⟩

/-- Embeddings of the child subtrees into different child subtrees glue to an embedding, provided
the roots have the same label. -/
theorem subtreeEmbeds_of_children {S T : Subtree k}
    (hlabel : T.tree.label T.root = S.tree.label S.root) (g : Vertex S.tree → Vertex T.tree)
    (child : ∀ c, S.root ⋖ c → T.root ⋖ g c)
    (emb : ∀ c, S.root ⋖ c → SubtreeEmbeds ⟨S.tree, c⟩ ⟨T.tree, g c⟩)
    (inj : Set.InjOn g {c | S.root ⋖ c}) : SubtreeEmbeds S T := by
  classical
  have emb (c) (hc : S.root ⋖ c) : ∃ f : Vertex S.tree → Vertex T.tree,
      IsEmbedding ⟨S.tree, c⟩ ⟨T.tree, g c⟩ f := emb c hc
  choose! F hF using emb
  have branch (x) (hx : S.root ≤ x) : x = S.root ∨ ∃ c, S.root ⋖ c ∧ c ≤ x :=
    hx.eq_or_lt.imp Eq.symm exists_covBy_le_of_lt
  -- Use the embedding that belongs to the child below x.
  obtain ⟨f, froot, fchild⟩ : ∃ f : Vertex S.tree → Vertex T.tree, f S.root = T.root ∧
      ∀ c x, S.root ⋖ c → c ≤ x → f x = F c x := by
    refine ⟨fun x => if h : ∃ c, S.root ⋖ c ∧ c ≤ x then F h.choose x else T.root, ?_, ?_⟩
    · exact dite_eq_right fun ⟨c, hc, h⟩ => hc.lt.not_ge h
    · intro c x hc hcx
      have h : ∃ c, S.root ⋖ c ∧ c ≤ x := ⟨c, hc, hcx⟩
      refine (dite_eq_left h).trans ?_
      rw [child_unique h.choose_spec.1 hc h.choose_spec.2 hcx]
  have fabove {c x} (hc : S.root ⋖ c) (hcx : c ≤ x) : g c ≤ f x :=
    fchild c x hc hcx ▸ (hF c hc).above x hcx
  have above (x) (hx : S.root ≤ x) : T.root ≤ f x := by
    rcases branch x hx with rfl | ⟨c, hc, hcx⟩
    · exact froot.ge
    · exact (child c hc).le.trans (fabove hc hcx)
  have finf (x y) (hx : S.root ≤ x) (hy : S.root ≤ y) : f (x ⊓ y) = f x ⊓ f y := by
    rcases branch x hx with rfl | ⟨c, hc, hcx⟩
    · rw [inf_eq_left.mpr hy, froot, inf_eq_left.mpr (above y hy)]
    rcases branch y hy with rfl | ⟨d, hd, hdy⟩
    · rw [inf_eq_right.mpr hx, froot, inf_eq_right.mpr (above x hx)]
    by_cases hcd : c = d
    · subst hcd
      rw [fchild c _ hc (le_inf hcx hdy), fchild c x hc hcx, fchild c y hc hdy]
      exact (hF c hc).inf x y hcx hdy
    · rw [inf_eq_of_children_ne hc hd hcx hdy hcd, froot]
      exact (inf_eq_of_children_ne (child c hc) (child d hd) (fabove hc hcx) (fabove hd hdy)
        fun h => hcd (inj hc hd h)).symm
  have fne {c x} (hc : S.root ⋖ c) (hcx : c ≤ x) : f x ≠ T.root :=
    ((child c hc).lt.trans_le (fabove hc hcx)).ne'
  refine ⟨f, above, ?_, finf, ?_⟩
  · intro x hx
    rcases branch x hx with rfl | ⟨c, hc, hcx⟩
    · rw [froot, hlabel]
    · rw [fchild c x hc hcx]
      exact (hF c hc).label x hcx
  · intro x hx y hy hxy
    rcases branch x hx with rfl | ⟨c, hc, hcx⟩ <;> rcases branch y hy with rfl | ⟨d, hd, hdy⟩
    · rfl
    · exact (fne hd hdy (hxy.symm.trans froot)).elim
    · exact (fne hc hcx (hxy.trans froot)).elim
    by_cases hcd : c = d
    · subst hcd
      rw [fchild c x hc hcx, fchild c y hc hdy] at hxy
      exact (hF c hc).inj hcx hdy hxy
    · refine (fne hc hcx ?_).elim
      rw [← froot, ← inf_eq_of_children_ne hc hd hcx hdy hcd, finf x y hx hy, hxy, inf_idem]

/-! ### The theorem -/

/-- Kruskal's theorem for subtrees. -/
theorem wellQuasiOrdered_subtreeEmbeds : WellQuasiOrdered (SubtreeEmbeds (k := k)) := by
  let rank (S : Subtree k) := (Set.Ici S.root).ncard
  rw [← Set.partiallyWellOrderedOn_univ_iff,
    Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq rank]
  rintro ⟨f, bad, minimal⟩
  let C := {S : Subtree k | ∃ n c, (f n).root ⋖ c ∧ S = ⟨(f n).tree, c⟩}
  have hC : C.PartiallyWellOrderedOn SubtreeEmbeds := by
    apply partiallyWellOrderedOn_of_minimal bad minimal
    rintro _ ⟨n, c, hc, rfl⟩
    refine ⟨n, ⟨id, fun _ h => hc.le.trans h, fun _ _ => rfl, fun _ _ _ _ => rfl,
      Set.injOn_id _⟩, Set.ncard_lt_ncard (Set.Ici_ssubset_Ici.mpr hc.lt) (Set.toFinite _)⟩
  let children (n : ℕ) := (Set.toFinite {c | (f n).root ⋖ c}).toFinset.toList
  have mem {n c} : c ∈ children n ↔ (f n).root ⋖ c := by simp [children]
  obtain ⟨i, j, hij, hlabel, hchildren⟩ :=
    ((Set.toFinite (Set.univ : Set (Fin k))).partiallyWellOrderedOn (r := Eq)).prod
      (hC.partiallyWellOrderedOn_sublistForall₂ SubtreeEmbeds) |>.exists_lt
      (f := fun n => ((f n).tree.label (f n).root, (children n).map (Subtree.mk (f n).tree)))
      fun n => ⟨Set.mem_univ _, fun S hS => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hS
        exact ⟨n, c, mem.mp hc, rfl⟩⟩
  rw [List.sublistForall₂_map_left_iff, List.sublistForall₂_map_right_iff] at hchildren
  obtain ⟨g, hg, inj⟩ :=
    exists_injOn_of_sublistForall₂ hchildren (Finset.nodup_toList _) (Finset.nodup_toList _)
  exact bad.2 i j hij (subtreeEmbeds_of_children hlabel.symm g
    (fun c hc => mem.mp (hg c (mem.mpr hc)).1) (fun c hc => (hg c (mem.mpr hc)).2)
    fun c hc d hd => inj (mem.mpr hc) (mem.mpr hd))

/-- Kruskal's tree theorem for trees with k possible labels. -/
theorem wellQuasiOrdered_embeds : WellQuasiOrdered (LabelledTree.Embeds (k := k)) := by
  intro T
  choose root least using fun n => (Set.toFinite (Set.univ : Set (Vertex (T n)))).bddBelow
  obtain ⟨i, j, hij, f, hf⟩ := wellQuasiOrdered_subtreeEmbeds fun n => ⟨T n, root n⟩
  have all (x : Vertex (T i)) : root i ≤ x := least i (Set.mem_univ x)
  exact ⟨i, j, hij, ⟨f, fun x y => hf.inj (all x) (all y)⟩, fun x => hf.label x (all x),
    fun x y => hf.inf x y (all x) (all y)⟩

/-- There are finitely many labelled trees of bounded size on numbered vertices. -/
theorem finite_size_le (n : ℕ) : {T : LabelledTree k | T.size ≤ n}.Finite := by
  let code (T : {T : LabelledTree k // T.size ≤ n}) :
      Σ s : Fin (n + 1), (Fin s → Fin s → Prop) × (Fin s → Fin k) :=
    ⟨⟨T.1.size, Nat.lt_succ_of_le T.2⟩, T.1.ancestry.le, T.1.label⟩
  refine Finite.of_injective code ?_
  rintro ⟨⟨s, _, order, _, _⟩, _⟩ ⟨⟨s', _, order', _, _⟩, _⟩ h
  simp only [code, Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨hle, rfl⟩ := h
  obtain rfl : order = order' := SemilatticeInf.ext fun x y => iff_of_eq (congrFun₂ hle x y)
  rfl

end Googology.Kruskal
