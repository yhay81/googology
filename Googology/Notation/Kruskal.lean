import Googology.Notation.LabelledTree
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Nodup
import Mathlib.Order.KonigLemma
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Choose

/-!
# Kruskal's tree theorem for finitely many colours

First apply the minimal bad sequence argument to a decomposition into lists of
branches. Then implement the decomposition on the ancestry semilattices used by
`LabelledTree`. Finally, use finite branching to bound the lengths of bad sequences
whose tree sizes are bounded at each position.
-/

namespace Googology.LabelledTree

open Set.PartiallyWellOrderedOn

/-- The minimal bad sequence argument for trees with finitely many colours. -/
private theorem kruskal_of_branches {α : Type} {k : ℕ} (R : α → α → Prop) [IsPreorder α R]
    (rank : α → ℕ) (colour : α → Fin k) (children : α → List α)
    (smaller : ∀ a b, b ∈ children a → rank b < rank a)
    (below : ∀ a b, b ∈ children a → R b a)
    (glue : ∀ a b, colour a = colour b →
      List.SublistForall₂ R (children a) (children b) → R a b)
    (f : ℕ → α) : ∃ i j, i < j ∧ R (f i) (f j) := by
  classical
  by_contra! bad
  obtain ⟨a, ha, minimal⟩ := exists_min_bad_of_exists_bad R rank Set.univ
    ⟨f, fun _ => Set.mem_univ _, bad⟩
  have branches : {b | ∃ n, b ∈ children (a n)}.PartiallyWellOrderedOn R := by
    rw [iff_forall_not_isBadSeq]
    rintro g ⟨mem, hbad⟩
    -- Start at the earliest parent that contributes a term to g.
    have occurs : ∃ n, ∃ i, g i ∈ children (a n) := by
      obtain ⟨n, hn⟩ := mem 0
      exact ⟨n, 0, hn⟩
    let n := Nat.find occurs
    obtain ⟨i, hi⟩ := Nat.find_spec occurs
    -- Replacing the tail of a at n by the tail of g at i reduces the rank there.
    let splice (m : ℕ) := if m < n then a m else g (i + (m - n))
    refine minimal n splice (fun m h => (ite_eq_left h).symm) ?_ ⟨fun _ => Set.mem_univ _, ?_⟩
    · simp only [splice, ite_eq_right (lt_irrefl n), Nat.sub_self, Nat.add_zero]
      exact smaller _ _ hi
    intro p q hpq h
    unfold splice at h
    split_ifs at h with hp hq hq'
    · exact ha.2 _ _ hpq h
    · -- An embedding across the splice would extend into the parent at j ≥ n.
      obtain ⟨j, hj⟩ := mem (i + (q - n))
      have hn : n ≤ j := Nat.find_min' occurs ⟨_, hj⟩
      exact ha.2 _ _ (hp.trans_le hn) (_root_.trans h (below _ _ hj))
    · omega
    · exact hbad (i + (p - n)) (i + (q - n)) (by omega) h
  -- Higman compares lists of branches, and the product also matches root colours.
  have lists := partiallyWellOrderedOn_sublistForall₂ R branches
  have colours : (Set.univ : Set (Fin k)).PartiallyWellOrderedOn Eq :=
    Set.finite_univ.partiallyWellOrderedOn
  obtain ⟨i, j, hij, hc, hl⟩ := (colours.prod lists).exists_lt
    (f := fun i => (colour (a i), children (a i)))
    (fun i => ⟨Set.mem_univ _, fun _ h => ⟨i, h⟩⟩)
  exact ha.2 i j hij (glue _ _ hc hl)

/-- A sublist match pairs distinct source branches with distinct target branches. -/
private theorem match_branches {α β γ : Type} [Fintype α] [Fintype β] {f : α → γ} {g : β → γ}
    {R : γ → γ → Prop}
    (h : List.SublistForall₂ R (Finset.univ.toList.map f) (Finset.univ.toList.map g)) :
    ∃ e : α ↪ β, ∀ x, R (f x) (g (e x)) := by
  rw [List.sublistForall₂_map_left_iff, List.sublistForall₂_map_right_iff] at h
  obtain ⟨l, pair, sub⟩ := List.sublistForall₂_iff.mp h
  have distinct := (Finset.univ.nodup_toList.sublist sub).injective_get
  let a := (Finset.univ : Finset α).toList
  have all (x : α) : ∃ i, a.get i = x := List.mem_iff_get.mp (by simp [a])
  let idx (x : α) := (all x).choose
  have hit (x : α) : a.get (idx x) = x := (all x).choose_spec
  let e (x : α) := l.get ((idx x).cast pair.length_eq)
  have inj : Function.Injective e := by
    intro x y he
    have hi : idx x = idx y := Fin.cast_injective pair.length_eq (distinct he)
    exact (hit x).symm.trans ((congrArg a.get hi).trans (hit y))
  refine ⟨⟨e, inj⟩, fun x => ?_⟩
  have rel : R (f (a.get (idx x))) (g (e x)) :=
    pair.get (idx x).isLt ((idx x).cast pair.length_eq).isLt
  rwa [hit] at rel

noncomputable section

open scoped Classical

variable {k : ℕ}

/-- Use the ancestry order on vertices, independently of their numbering. -/
private def Vertex (T : LabelledTree k) := Fin T.size

private instance (T : LabelledTree k) : SemilatticeInf T.Vertex := T.ancestry
private instance (T : LabelledTree k) : Fintype T.Vertex := inferInstanceAs (Fintype (Fin T.size))
private instance (T : LabelledTree k) : Nonempty T.Vertex := ⟨(⟨0, T.inhabited⟩ : Fin T.size)⟩
private instance (T : LabelledTree k) : OrderBot T.Vertex := Fintype.toOrderBot _

/-- The subtree of descendants of a vertex, with the original vertex names. -/
private structure Subtree (k : ℕ) where
  tree : LabelledTree k
  root : tree.Vertex

namespace Subtree

variable {A B : Subtree k}

private def colour (A : Subtree k) := A.tree.label A.root

private def rank (A : Subtree k) : ℕ := (Set.toFinite (Set.Ici A.root)).toFinset.card

private abbrev Child (A : Subtree k) := {x : A.tree.Vertex // A.root ⋖ x}

private def branch (A : Subtree k) (c : A.Child) : Subtree k := ⟨A.tree, c.val⟩

/-- Any enumeration suffices. An ordered sublist match supplies an injection of
children, which is all that the unordered tree embedding will use. -/
private def children (A : Subtree k) : List (Subtree k) := Finset.univ.toList.map A.branch

private theorem smaller (A B : Subtree k) (h : B ∈ A.children) : B.rank < A.rank := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact Finset.card_lt_card (Set.Finite.toFinset_ssubset_toFinset.mpr
    (Set.Ici_ssubset_Ici.mpr c.property.lt))

/-- A map on the ambient vertex sets, constrained only on the source subtree.
Its root may land anywhere in the target subtree. -/
private structure Map (A B : Subtree k) where
  toFun : A.tree.Vertex → B.tree.Vertex
  mem : ∀ x, A.root ≤ x → B.root ≤ toFun x
  label : ∀ x, A.root ≤ x → B.tree.label (toFun x) = A.tree.label x
  inj : ∀ x y, A.root ≤ x → A.root ≤ y → toFun x = toFun y → x = y
  meet : ∀ x y, A.root ≤ x → A.root ≤ y → toFun (x ⊓ y) = toFun x ⊓ toFun y

private def Fits (A B : Subtree k) : Prop := Nonempty (Map A B)

private theorem inclusion {T : LabelledTree k} {x y : T.Vertex} (h : x ≤ y) :
    Fits ⟨T, y⟩ ⟨T, x⟩ :=
  ⟨⟨id, fun _ hx => h.trans hx, fun _ _ => rfl, fun _ _ _ _ he => he,
    fun _ _ _ _ => rfl⟩⟩

private instance : IsPreorder (Subtree k) Fits where
  refl A := inclusion (le_refl A.root)
  trans A B C := by
    rintro ⟨f⟩ ⟨g⟩
    refine ⟨⟨g.toFun ∘ f.toFun, fun x hx => g.mem _ (f.mem x hx),
      fun x hx => (g.label _ (f.mem x hx)).trans (f.label x hx), ?_, ?_⟩⟩
    · exact fun x y hx hy he =>
        f.inj x y hx hy (g.inj _ _ (f.mem x hx) (f.mem y hy) he)
    · intro x y hx hy
      exact (congrArg g.toFun (f.meet x y hx hy)).trans (g.meet _ _ (f.mem x hx) (f.mem y hy))

private theorem below (A B : Subtree k) (h : B ∈ A.children) : Fits B A := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact inclusion c.property.le

private theorem root_or_child {x : A.tree.Vertex} (hx : A.root ≤ x) :
    x = A.root ∨ ∃ c : A.Child, c.val ≤ x := by
  rcases hx.eq_or_lt with he | hl
  · exact Or.inl he.symm
  obtain ⟨c, ⟨hc, hcx⟩, hmin⟩ :=
    (Set.toFinite (Set.Ioc A.root x)).exists_minimal ⟨x, hl, le_rfl⟩
  exact Or.inr ⟨⟨c, hc, fun _ hu hv => hv.not_ge (hmin ⟨hu, hv.le.trans hcx⟩ hv.le)⟩, hcx⟩

private theorem unique_child {c d : A.Child} {x : A.tree.Vertex}
    (hc : c.val ≤ x) (hd : d.val ≤ x) : c = d := by
  apply Subtype.ext
  have cmp : c.val ≤ d.val ∨ d.val ≤ c.val := A.tree.ancestors_linear _ _ _ hc hd
  rcases cmp with h | h
  · exact h.eq_of_not_lt (d.property.2 c.property.lt)
  · exact (h.eq_of_not_lt (c.property.2 d.property.lt)).symm

/-- Vertices in distinct child branches have the root as their lowest common ancestor. -/
private theorem meet_of_ne {c d : A.Child} {x y : A.tree.Vertex}
    (hne : c ≠ d) (hx : c.val ≤ x) (hy : d.val ≤ y) : x ⊓ y = A.root := by
  rcases root_or_child (A := A) (le_inf (c.property.le.trans hx) (d.property.le.trans hy))
    with h | ⟨e, he⟩
  · exact h
  · exact (hne ((unique_child hx (he.trans inf_le_left)).trans
      (unique_child (he.trans inf_le_right) hy))).elim

/-- Assemble the child maps. Off the source subtree the function can take any value. -/
private theorem paste (e : A.Child ↪ B.Child)
    (g : ∀ c, Map (A.branch c) (B.branch (e c))) :
    ∃ f : A.tree.Vertex → B.tree.Vertex, f A.root = B.root ∧
      ∀ (c : A.Child) x, c.val ≤ x → f x = (g c).toFun x := by
  have point (x : A.tree.Vertex) : ∃ y : B.tree.Vertex, (x = A.root → y = B.root) ∧
      ∀ c : A.Child, c.val ≤ x → y = (g c).toFun x := by
    by_cases h : ∃ c : A.Child, c.val ≤ x
    · obtain ⟨c, hc⟩ := h
      refine ⟨(g c).toFun x, fun he => ((c.property.lt.trans_le hc).ne he.symm).elim, ?_⟩
      intro d hd
      rw [unique_child hd hc]
    · exact ⟨B.root, fun _ => rfl, fun c hc => (h ⟨c, hc⟩).elim⟩
  choose f hf hg using point
  exact ⟨f, hf _ rfl, fun c x hx => hg x c hx⟩

/-- Different branches have disjoint images. Within one branch the given map
preserves meets, and across branches both meets are the respective roots. -/
private theorem glue_maps (colour_eq : A.colour = B.colour) (e : A.Child ↪ B.Child)
    (g : ∀ c, Map (A.branch c) (B.branch (e c))) : Fits A B := by
  obtain ⟨f, hroot, hbranch⟩ := paste e g
  have image (c : A.Child) (x : A.tree.Vertex) (hx : c.val ≤ x) : (e c).val ≤ f x := by
    rw [hbranch c x hx]
    exact (g c).mem x hx
  have above (x : A.tree.Vertex) (hx : A.root ≤ x) : B.root ≤ f x := by
    rcases root_or_child hx with rfl | ⟨c, hc⟩
    · exact hroot.ge
    · exact (e c).property.le.trans (image c x hc)
  refine ⟨⟨f, above, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases root_or_child hx with rfl | ⟨c, hc⟩
    · rw [hroot]
      exact colour_eq.symm
    · rw [hbranch c x hc]
      exact (g c).label x hc
  · intro x y hx hy he
    rcases root_or_child hx with rfl | ⟨c, hc⟩ <;>
      rcases root_or_child hy with rfl | ⟨d, hd⟩
    · rfl
    · exact ((lt_of_lt_of_le (e d).property.lt (image d y hd)).ne (hroot.symm.trans he)).elim
    · exact ((lt_of_lt_of_le (e c).property.lt (image c x hc)).ne
        (hroot.symm.trans he.symm)).elim
    · have cd : c = d := e.injective (unique_child ((image c x hc).trans_eq he) (image d y hd))
      subst d
      rw [hbranch c x hc, hbranch c y hd] at he
      exact (g c).inj x y hc hd he
  · intro x y hx hy
    rcases root_or_child hx with rfl | ⟨c, hc⟩
    · rw [inf_eq_left.mpr hy, hroot, inf_eq_left.mpr (above y hy)]
    rcases root_or_child hy with rfl | ⟨d, hd⟩
    · rw [inf_eq_right.mpr hx, hroot, inf_eq_right.mpr (above x hx)]
    by_cases h : c = d
    · subst d
      rw [hbranch c _ (le_inf hc hd), hbranch c x hc, hbranch c y hd]
      exact (g c).meet x y hc hd
    · rw [meet_of_ne h hc hd, hroot,
        meet_of_ne (e.injective.ne h) (image c x hc) (image d y hd)]

private theorem glue (A B : Subtree k) (hc : A.colour = B.colour)
    (h : List.SublistForall₂ Fits A.children B.children) : Fits A B := by
  obtain ⟨e, he⟩ := match_branches (f := A.branch) (g := B.branch) h
  exact glue_maps hc e (fun c => Classical.choice (he c))

end Subtree

/-- Kruskal's tree theorem with finitely many colours, for embeddings preserving
labels and lowest common ancestors. No bound on tree sizes is required. -/
theorem kruskal (T : ℕ → LabelledTree k) : ∃ i j, i < j ∧ (T i).Embeds (T j) := by
  let whole (n : ℕ) : Subtree k := ⟨T n, ⊥⟩
  obtain ⟨i, j, hij, ⟨f⟩⟩ := kruskal_of_branches Subtree.Fits Subtree.rank Subtree.colour
    Subtree.children Subtree.smaller Subtree.below Subtree.glue whole
  exact ⟨i, j, hij, ⟨f.toFun, fun x y => f.inj x y bot_le bot_le⟩, fun x => f.label x bot_le,
    fun x y => f.meet x y bot_le bot_le⟩

end

/-- With bounded size, an ancestry table and a colouring determine a tree. -/
private theorem finite_trees (k m : ℕ) :
    Finite {T : LabelledTree k // T.size ≤ m} := by
  let code (T : {T : LabelledTree k // T.size ≤ m}) :
      Σ n : Fin (m + 1), (Fin n → Fin n → Prop) × (Fin n → Fin k) :=
    ⟨⟨T.val.size, Nat.lt_succ_of_le T.property⟩, T.val.ancestry.le, T.val.label⟩
  apply Finite.of_injective code
  rintro ⟨⟨s, _, S, _, c⟩, hs⟩ ⟨⟨t, _, T, _, d⟩, ht⟩ h
  obtain ⟨hn, htab⟩ := Sigma.mk.inj h
  have : s = t := congrArg Fin.val hn
  subst t
  obtain ⟨hle, hc⟩ := Prod.mk.inj (eq_of_heq htab)
  have : S = T := SemilatticeInf.ext fun x y => by rw [hle]
  subst T
  change c = d at hc
  subst d
  rfl

/-- For any prescribed size budget at each position, bad sequences have bounded
length. Kőnig's lemma turns unbounded lengths into one infinite bad sequence. -/
theorem bounded_length (k : ℕ) (budget : ℕ → ℕ) :
    ∃ n : ℕ, ∀ (m : ℕ) (T : Fin m → LabelledTree k), (∀ i, (T i).size ≤ budget i.val) →
      (∀ i j, i < j → ¬ (T i).Embeds (T j)) → m ≤ n := by
  by_contra! unbounded
  let L (n : ℕ) := {T : Fin n → LabelledTree k // (∀ i, (T i).size ≤ budget i.val) ∧
    ∀ i j, i < j → ¬ (T i).Embeds (T j)}
  have finiteLevel (n : ℕ) : Finite (L n) := by
    have finiteAt (i : Fin n) := finite_trees k (budget i.val)
    let enc (T : L n) (i : Fin n) : {S : LabelledTree k // S.size ≤ budget i.val} :=
      ⟨T.val i, T.property.1 i⟩
    exact Finite.of_injective enc fun _ _ he =>
      Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  let proj {i j : ℕ} (hij : i ≤ j) (T : L j) : L i :=
    ⟨fun x => T.val (x.castLE hij), fun _ => T.property.1 _,
      fun _ _ hlt => T.property.2 _ _ hlt⟩
  have nonemptyLevel (n : ℕ) : Nonempty (L n) := by
    obtain ⟨m, T, size, bad, hnm⟩ := unbounded n
    exact ⟨proj hnm.le ⟨T, size, bad⟩⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := L) proj
    (by intros; rfl) (by intros; rfl) (fun _ _ => Set.toFinite _)
  -- Read each term at the end of its own prefix, then compare both in the longer one.
  obtain ⟨i, j, hij, emb⟩ := kruskal (fun n => (f (n + 1)).val (Fin.last n))
  have hij' : i + 1 ≤ j + 1 := Nat.succ_le_succ hij.le
  apply (f (j + 1)).property.2 ((Fin.last i).castLE hij') (Fin.last j) hij
  have he := congrArg (fun T : L (i + 1) => T.val (Fin.last i)) (hf hij')
  exact he.symm ▸ emb

end Googology.LabelledTree
