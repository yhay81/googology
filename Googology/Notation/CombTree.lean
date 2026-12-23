import Googology.Notation.BadSequence
import Googology.Notation.LabelledTree
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.IntervalCases

/-!
# Words on four letters as trees with three colours

A comb has a spine, on which every vertex carries one chain of three vertices as a side branch,
followed by a bare tail of at least four vertices. The spine and the tail are green. In each side
branch at most one vertex is blue, and its place (none, first, second, third) spells one of four
letters. So a comb spells a word on four letters, and it costs four vertices for each letter.

The vertices where a comb branches are the spine vertices, so an embedding of combs takes the
spine into the spine in order. The side branch at a spine vertex goes to the side branch at its
image, since the tail is too long to fit there. A chain of three fits into a chain of three in
only one way, so the letters agree, and the first word is a subsequence of the second.

Take a word in which no block from i through 2i is a subsequence of a later one. Block i becomes
four combs, with tails of 7, 6, 5 and 4 vertices. No tree embeds into a smaller one, so this gives
a bad sequence with four trees for every two letters. The first comb has 15 vertices and must wait
for position 15. Fourteen small trees fill the earlier positions: a red vertex, a blue pair, a blue
vertex with two green children, and then green vertices with three branches, with fewer and fewer
blue leaves. Combs have no red vertex, no two blue vertices in line, no blue vertex that branches
and no vertex with three branches.
-/

namespace Googology.CombTree

open Finset

/-! ### Trees on a finite set of vertices in an order -/

section OfFinset

variable {V W : Type*} {k : ℕ}

/-- The ancestor order on Fin s.card copied from a set s of vertices that is closed under meets. -/
@[instance_reducible]
noncomputable def order (L : SemilatticeInf V) (s : Finset V)
    (closed : ∀ x ∈ s, ∀ y ∈ s, L.inf x y ∈ s) : SemilatticeInf (Fin s.card) :=
  letI := L
  letI : SemilatticeInf s := Subtype.semilatticeInf fun {x y} hx hy => closed x hx y hy
  s.equivFin.symm.semilatticeInf

/-- The labelled tree on a set of vertices that is closed under meets. -/
noncomputable def ofFinset (L : SemilatticeInf V)
    (linear : ∀ x y z, L.le x z → L.le y z → L.le x y ∨ L.le y x) (s : Finset V)
    (nonempty : s.Nonempty) (closed : ∀ x ∈ s, ∀ y ∈ s, L.inf x y ∈ s) (label : V → Fin k) :
    LabelledTree k where
  size := s.card
  inhabited := nonempty.card_pos
  ancestry := order L s closed
  ancestors_linear := fun x y z =>
    linear (s.equivFin.symm x) (s.equivFin.symm y) (s.equivFin.symm z)
  label := fun x => label (s.equivFin.symm x)

/-- An injective map from s to t that preserves labels and meets. -/
structure IsEmbedding (L : SemilatticeInf V) (M : SemilatticeInf W) (s : Finset V) (t : Finset W)
    (l : V → Fin k) (l' : W → Fin k) (f : V → W) : Prop where
  mem : ∀ {x}, x ∈ s → f x ∈ t
  inj : ∀ {x y}, x ∈ s → y ∈ s → f x = f y → x = y
  label : ∀ {x}, x ∈ s → l' (f x) = l x
  inf : ∀ {x y}, x ∈ s → y ∈ s → f (L.inf x y) = M.inf (f x) (f y)

/-- An embedding of trees given by vertex sets comes from a map between the vertices themselves. -/
theorem exists_isEmbedding {L : SemilatticeInf V} {M : SemilatticeInf W} {hL hM}
    {s : Finset V} {t : Finset W} {hs ht cs ct} {l : V → Fin k} {l' : W → Fin k}
    (h : (ofFinset L hL s hs cs l).Embeds (ofFinset M hM t ht ct l')) :
    ∃ f, IsEmbedding L M s t l l' f := by
  classical
  obtain ⟨f, colors, meets⟩ := h
  let g (x : V) : W := if hx : x ∈ s then t.equivFin.symm (f (s.equivFin ⟨x, hx⟩)) else ht.choose
  have hg {x : V} (hx : x ∈ s) : g x = t.equivFin.symm (f (s.equivFin ⟨x, hx⟩)) := dite_eq_left hx
  refine ⟨g, fun hx => ?_, fun hx hy h => ?_, fun hx => ?_, fun {x y} hx hy => ?_⟩
  · rw [hg hx]; exact Subtype.property _
  · rw [hg hx, hg hy] at h
    have := f.injective (t.equivFin.symm.injective (Subtype.ext h))
    exact congrArg Subtype.val (s.equivFin.injective this)
  · rw [hg hx]
    refine (colors _).trans ?_
    change l (s.equivFin.symm (s.equivFin _)) = _
    rw [Equiv.symm_apply_apply]
  · rw [hg hx, hg hy, hg (cs x hx y hy)]
    have key := meets (s.equivFin ⟨x, hx⟩) (s.equivFin ⟨y, hy⟩)
    have left : (ofFinset L hL s hs cs l).ancestry.inf (s.equivFin ⟨x, hx⟩) (s.equivFin ⟨y, hy⟩) =
        s.equivFin ⟨L.inf x y, cs x hx y hy⟩ := by
      change s.equivFin ⟨L.inf (s.equivFin.symm (s.equivFin _)) (s.equivFin.symm (s.equivFin _)),
        _⟩ = _
      simp only [Equiv.symm_apply_apply]
    rw [left] at key
    rw [key]
    change (t.equivFin.symm (t.equivFin ⟨M.inf _ _, _⟩) : W) = _
    rw [Equiv.symm_apply_apply]

end OfFinset

/-! ### Combs -/

/-- Vertex (i, 0) is number i on the spine and (i, h) is at height h in the side branch there. The
spine vertex is an ancestor of everything in its side branch and further along the spine. -/
def Below (x y : ℕ × ℕ) : Prop := (x.1 = y.1 ∧ x.2 ≤ y.2) ∨ (x.1 < y.1 ∧ x.2 = 0)

/-- The ancestor order of a comb of any size. -/
@[instance_reducible]
def combOrder : SemilatticeInf (ℕ × ℕ) where
  le := Below
  lt x y := Below x y ∧ ¬ Below y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := .inl ⟨rfl, le_rfl⟩
  le_trans x y z := by unfold Below; omega
  le_antisymm x y := by unfold Below; intro h h'; exact Prod.ext (by omega) (by omega)
  inf x y := if x.1 = y.1 then (x.1, min x.2 y.2) else (min x.1 y.1, 0)
  inf_le_left x y := by unfold Below; split_ifs <;> dsimp only <;> omega
  inf_le_right x y := by unfold Below; split_ifs <;> dsimp only <;> omega
  le_inf x y z := by unfold Below; split_ifs <;> dsimp only <;> omega

private theorem combOrder_linear (x y z) (h : combOrder.le x z) (h' : combOrder.le y z) :
    combOrder.le x y ∨ combOrder.le y x := by
  change Below x z at h
  change Below y z at h'
  change Below x y ∨ Below y x
  unfold Below at *
  omega

private theorem combOrder_inf (x y : ℕ × ℕ) :
    combOrder.inf x y = if x.1 = y.1 then (x.1, min x.2 y.2) else (min x.1 y.1, 0) := rfl

/-- A spine of m vertices with side branches of three vertices, then a tail of e vertices. -/
def combSet (m e : ℕ) : Finset (ℕ × ℕ) := range (m + e) ×ˢ {0} ∪ range m ×ˢ {1, 2, 3}

private theorem mem_combSet {m e : ℕ} {x : ℕ × ℕ} :
    x ∈ combSet m e ↔ (x.1 < m + e ∧ x.2 = 0) ∨ (x.1 < m ∧ 0 < x.2 ∧ x.2 ≤ 3) := by
  simp only [combSet, mem_union, mem_product, mem_range, mem_singleton, mem_insert]
  omega

private theorem card_combSet (m e : ℕ) : (combSet m e).card = 4 * m + e := by
  rw [combSet, card_union_of_disjoint, card_product, card_product]
  · simp; omega
  · rw [disjoint_left]
    simp only [mem_product, mem_singleton, mem_insert]
    omega

/-- Blue (colour 1) marks the height given by the letter at that place. The letter 0 leaves its
side branch green (colour 0). -/
def combLabel (w : List (Fin 4)) (x : ℕ × ℕ) : Fin 3 :=
  if x.2 ≠ 0 ∧ w[x.1]?.map Fin.val = some x.2 then 1 else 0

/-- The comb that spells w, with a tail of e + 1 vertices. -/
noncomputable def comb (w : List (Fin 4)) (e : ℕ) : LabelledTree 3 :=
  ofFinset combOrder combOrder_linear (combSet w.length (e + 1))
    ⟨(0, 0), mem_combSet.mpr (by simp)⟩
    (fun x hx y hy => by
      rw [mem_combSet] at hx hy ⊢
      rw [combOrder_inf]
      split_ifs <;> dsimp only <;> omega)
    (combLabel w)

private theorem size_comb (w : List (Fin 4)) (e : ℕ) : (comb w e).size = 4 * w.length + e + 1 :=
  card_combSet _ _

/-- If one comb embeds into another, the word it spells is a subsequence of the word that the other
spells. The tail of the first comb must have at least four vertices. -/
theorem sublist_of_embeds {u v : List (Fin 4)} {d e : ℕ} (hd : 3 ≤ d)
    (h : (comb u d).Embeds (comb v e)) : u.Sublist v := by
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have mem {i k : ℕ} (hi : i < u.length) (hk : k ≤ 3) : (i, k) ∈ combSet u.length (d + 1) :=
    mem_combSet.mpr (by dsimp only; omega)
  have spine {i : ℕ} (hi : i < u.length + d + 1) : (i, 0) ∈ combSet u.length (d + 1) :=
    mem_combSet.mpr (by dsimp only; omega)
  have ne {x y} (hx : x ∈ combSet u.length (d + 1)) (hy : y ∈ combSet u.length (d + 1))
      (hxy : x ≠ y) : (f x).1 ≠ (f y).1 ∨ (f x).2 ≠ (f y).2 := by
    by_contra! h
    exact hxy (hf.inj hx hy (Prod.ext h.1 h.2))
  have inf {x y z} (hx : x ∈ combSet u.length (d + 1)) (hy : y ∈ combSet u.length (d + 1))
      (hz : combOrder.inf x y = z) :
      ((f x).1 = (f y).1 ∧ (f z).1 = (f x).1 ∧ (f z).2 = min (f x).2 (f y).2) ∨
      ((f x).1 ≠ (f y).1 ∧ (f z).1 = min (f x).1 (f y).1 ∧ (f z).2 = 0) := by
    have := hf.inf hx hy
    rw [hz, combOrder_inf] at this
    rw [this]
    split_ifs with h <;> simp [h]
  -- The side branch at i goes to a side branch, height by height.
  have branch {i : ℕ} (hi : i < u.length) : (f (i, 0)).1 < v.length ∧
      ∀ k ≤ 3, f (i, k) = ((f (i, 0)).1, k) := by
    have m0 := mem hi (show 0 ≤ 3 by omega)
    have m1 := mem hi (show 1 ≤ 3 by omega)
    have m2 := mem hi (show 2 ≤ 3 by omega)
    have m3 := mem hi (show 3 ≤ 3 by omega)
    have r1 := spine (show i + 1 < u.length + d + 1 by omega)
    have r2 := spine (show i + 2 < u.length + d + 1 by omega)
    have r3 := spine (show i + 3 < u.length + d + 1 by omega)
    have r4 := spine (show i + 4 < u.length + d + 1 by omega)
    have b1 := mem_combSet.mp (hf.mem m1)
    have b3 := mem_combSet.mp (hf.mem m3)
    have c1 := mem_combSet.mp (hf.mem r1)
    have c2 := mem_combSet.mp (hf.mem r2)
    have c3 := mem_combSet.mp (hf.mem r3)
    have c4 := mem_combSet.mp (hf.mem r4)
    have fork := inf m1 r1 (z := (i, 0)) (by simp [combOrder_inf])
    have n1 := ne m0 m1 (by simp)
    have n2 := ne m0 r1 (by simp)
    -- The rest of the spine is a chain with at least four vertices, too long for a side branch.
    have side : (f (i, 1)).1 < (f (i + 1, 0)).1 := by
      have t2 := inf r1 r2 (z := (i + 1, 0)) (by simp [combOrder_inf])
      have t3 := inf r2 r3 (z := (i + 2, 0)) (by simp [combOrder_inf])
      have t4 := inf r3 r4 (z := (i + 3, 0)) (by simp [combOrder_inf])
      have s2 := ne r1 r2 (by simp)
      have s3 := ne r2 r3 (by simp)
      have s4 := ne r3 r4 (by simp)
      omega
    have t2 := inf m1 m2 (z := (i, 1)) (by simp [combOrder_inf])
    have t3 := inf m2 m3 (z := (i, 2)) (by simp [combOrder_inf])
    have s2 := ne m1 m2 (by simp)
    have s3 := ne m2 m3 (by simp)
    refine ⟨by omega, fun k hk => ?_⟩
    interval_cases k <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  have strict {i j : ℕ} (hij : i < j) (hj : j < u.length) : (f (i, 0)).1 < (f (j, 0)).1 := by
    have hi := hij.trans hj
    have t := inf (mem hi (Nat.zero_le _)) (mem hj (Nat.zero_le _)) (z := (i, 0))
      (by simp [combOrder_inf]; omega)
    have s := ne (mem hi (Nat.zero_le _)) (mem hj (Nat.zero_le _)) (by simp; omega)
    have z := congrArg Prod.snd ((branch hj).2 0 (Nat.zero_le _))
    dsimp only at z
    omega
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨(f (i, 0)).1, (branch i.isLt).1⟩)
    fun i j hij => strict hij j.isLt, fun i => ?_⟩
  have letter (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3) :
      (v[(f (i, 0)).1]'(branch i.isLt).1).val = k ↔ (u[i.val]).val = k := by
    have := hf.label (mem i.isLt hk')
    rw [(branch i.isLt).2 k hk'] at this
    simp only [combLabel, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (branch i.isLt).1, Option.map_some, Option.some.injEq, hk.ne',
      ne_eq, not_false_eq_true, true_and] at this
    split_ifs at this with a b b
    exacts [iff_of_true a b, absurd this (by decide), absurd this (by decide), iff_of_false a b]
  have l1 := letter 1 (by omega) (by omega)
  have l2 := letter 2 (by omega) (by omega)
  have l3 := letter 3 (by omega) (by omega)
  refine Fin.ext ?_
  change (u[i.val]).val = (v[(f (i, 0)).1]'(branch i.isLt).1).val
  omega

/-! ### The trees at the first fourteen positions -/

/-- On 0, 1, 2, 3, … the root is 0. The vertices 1 and 2 are leaves below it, and 3, 4, … is a
chain below it. -/
def SpiderBelow (x y : ℕ) : Prop := x = y ∨ x = 0 ∨ (3 ≤ x ∧ x ≤ y)

/-- The ancestor order of a spider of any size. -/
@[instance_reducible]
def spiderOrder : SemilatticeInf ℕ where
  le := SpiderBelow
  lt x y := SpiderBelow x y ∧ ¬ SpiderBelow y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := .inl rfl
  le_trans x y z := by unfold SpiderBelow; omega
  le_antisymm x y := by unfold SpiderBelow; omega
  inf x y := if x = y then x else if 3 ≤ x ∧ 3 ≤ y then min x y else 0
  inf_le_left x y := by unfold SpiderBelow; split_ifs <;> omega
  inf_le_right x y := by unfold SpiderBelow; split_ifs <;> omega
  le_inf x y z := by unfold SpiderBelow; split_ifs <;> omega

private theorem spiderOrder_linear (x y z) (h : spiderOrder.le x z) (h' : spiderOrder.le y z) :
    spiderOrder.le x y ∨ spiderOrder.le y x := by
  change SpiderBelow x z at h
  change SpiderBelow y z at h'
  change SpiderBelow x y ∨ SpiderBelow y x
  unfold SpiderBelow at *
  omega

private theorem spiderOrder_inf (x y : ℕ) :
    spiderOrder.inf x y = if x = y then x else if 3 ≤ x ∧ 3 ≤ y then min x y else 0 := rfl

/-- The spider with n + 1 vertices. -/
noncomputable def spider (n : ℕ) (label : ℕ → Fin 3) : LabelledTree 3 :=
  ofFinset spiderOrder spiderOrder_linear (range (n + 1)) ⟨0, by simp⟩
    (fun x hx y hy => by
      rw [mem_range] at hx hy ⊢
      rw [spiderOrder_inf]
      split_ifs <;> omega)
    label

private theorem size_spider (n : ℕ) (label : ℕ → Fin 3) : (spider n label).size = n + 1 :=
  card_range _

/-- The vertices 1 to b are blue and all others are green. -/
def starLabel (b x : ℕ) : Fin 3 := if 0 < x ∧ x ≤ b then 1 else 0

private theorem starLabel_eq_one {b x : ℕ} : starLabel b x = 1 ↔ 0 < x ∧ x ≤ b := by
  simp [starLabel]

/-- A blue root with green vertices below it. -/
def rootLabel (x : ℕ) : Fin 3 := if x = 0 then 1 else 0

private theorem combLabel_eq_one {w : List (Fin 4)} {x : ℕ × ℕ} (h : combLabel w x = 1) :
    x.2 ≠ 0 ∧ w[x.1]?.map Fin.val = some x.2 := by
  by_contra h'
  rw [combLabel, ite_eq_right h'] at h
  exact absurd h (by decide)

private theorem rootLabel_eq_one {x : ℕ} : rootLabel x = 1 ↔ x = 0 := by
  simp [rootLabel]

/-- No tree without red contains a red vertex. -/
theorem not_red_embeds {T : LabelledTree 3} (h : ∀ x, T.label x ≠ 2) :
    ¬ (spider 0 fun _ => 2).Embeds T := by
  rintro ⟨f, colors, _⟩
  exact h _ (colors ⟨0, by rw [size_spider]; omega⟩)

/-- A blue root cannot have a blue vertex below it if there is only one blue vertex. -/
theorem not_pair_embeds_root : ¬ (spider 1 fun _ => 1).Embeds (spider 2 rootLabel) := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have h0 := rootLabel_eq_one.mp (hf.label (x := 0) (by simp))
  have h1 := rootLabel_eq_one.mp (hf.label (x := 1) (by simp))
  exact absurd (hf.inj (x := 0) (y := 1) (by simp) (by simp) (h0.trans h1.symm)) (by decide)

/-- In these stars every blue vertex is a child of the root, so no blue vertex is below another. -/
theorem not_pair_embeds_star {n b : ℕ} (hb : b ≤ 3) :
    ¬ (spider 1 fun _ => 1).Embeds (spider n (starLabel b)) := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have h0 := starLabel_eq_one.mp (hf.label (x := 0) (by simp))
  have h1 := starLabel_eq_one.mp (hf.label (x := 1) (by simp))
  have meet := hf.inf (x := 0) (y := 1) (by simp) (by simp)
  have ne := hf.inj (x := 0) (y := 1) (by simp) (by simp)
  change f 0 = _ at meet
  rw [spiderOrder_inf] at meet
  split_ifs at meet <;> omega

/-- In a comb each side branch has at most one blue vertex and the spine has none. -/
theorem not_pair_embeds_comb (w : List (Fin 4)) (e : ℕ) :
    ¬ (spider 1 fun _ => 1).Embeds (comb w e) := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have h0 := combLabel_eq_one (hf.label (x := 0) (by simp))
  have h1 := combLabel_eq_one (hf.label (x := 1) (by simp))
  have meet := hf.inf (x := 0) (y := 1) (by simp) (by simp)
  have ne := hf.inj (x := 0) (y := 1) (by simp) (by simp)
  change f 0 = _ at meet
  rw [combOrder_inf] at meet
  split_ifs at meet with same
  · rw [same] at h0
    exact absurd (ne (Prod.ext same (Option.some.inj (h0.2.symm.trans h1.2)))) (by decide)
  · exact h0.1 (congrArg Prod.snd meet)

/-- In these stars only the root branches, and it is green. -/
theorem not_root_embeds_star {n b : ℕ} :
    ¬ (spider 2 rootLabel).Embeds (spider n (starLabel b)) := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have h0 := starLabel_eq_one.mp (hf.label (x := 0) (by simp))
  have meet := hf.inf (x := 1) (y := 2) (by simp) (by simp)
  have ne1 := hf.inj (x := 0) (y := 1) (by simp) (by simp)
  have ne2 := hf.inj (x := 0) (y := 2) (by simp) (by simp)
  change f 0 = _ at meet
  rw [spiderOrder_inf] at meet
  split_ifs at meet <;> omega

/-- In a comb only spine vertices branch, and they are green. -/
theorem not_root_embeds_comb (w : List (Fin 4)) (e : ℕ) :
    ¬ (spider 2 rootLabel).Embeds (comb w e) := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have h0 := (combLabel_eq_one (hf.label (x := 0) (by simp))).1
  have meet := hf.inf (x := 1) (y := 2) (by simp) (by simp)
  have ne1 := hf.inj (x := 0) (y := 1) (by simp) (by simp)
  have ne2 := hf.inj (x := 0) (y := 2) (by simp) (by simp)
  change f 0 = _ at meet
  rw [combOrder_inf] at meet
  simp only [Prod.ext_iff] at meet ne1 ne2
  split_ifs at meet <;> dsimp only at meet <;> omega

/-- Combs are binary: three vertices cannot have the same meet in pairs, below all of them. -/
theorem not_star_embeds_comb {n b : ℕ} (hn : 3 ≤ n) (w : List (Fin 4)) (e : ℕ) :
    ¬ (spider n (starLabel b)).Embeds (comb w e) := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have mem {x : ℕ} (hx : x ≤ 3) : x ∈ range (n + 1) := mem_range.mpr (by omega)
  have a := hf.inf (mem (show 1 ≤ 3 by omega)) (mem (show 2 ≤ 3 by omega))
  have b := hf.inf (mem (show 1 ≤ 3 by omega)) (mem (show 3 ≤ 3 by omega))
  have c := hf.inf (mem (show 2 ≤ 3 by omega)) (mem (show 3 ≤ 3 by omega))
  have ne1 := hf.inj (mem (show 0 ≤ 3 by omega)) (mem (show 1 ≤ 3 by omega))
  have ne2 := hf.inj (mem (show 0 ≤ 3 by omega)) (mem (show 2 ≤ 3 by omega))
  have ne3 := hf.inj (mem (show 0 ≤ 3 by omega)) (mem (show 3 ≤ 3 by omega))
  change f 0 = _ at a b c
  rw [combOrder_inf] at a b c
  simp only [Prod.ext_iff] at a b c ne1 ne2 ne3
  split_ifs at a b c <;> dsimp only at a b c <;> omega

/-- An embedding cannot lower the number of blue vertices. -/
theorem blue_le_of_star_embeds {n n' b b' : ℕ} (hb : b ≤ n)
    (h : (spider n (starLabel b)).Embeds (spider n' (starLabel b'))) : b ≤ b' := by
  obtain ⟨f, hf⟩ := exists_isEmbedding h
  have mem {x : ℕ} (hx : x ∈ Icc 1 b) : x ∈ range (n + 1) := by
    rw [mem_Icc] at hx; exact mem_range.mpr (by omega)
  have := card_le_card_of_injOn (s := Icc 1 b) (t := Icc 1 b') f
    (fun x hx => mem_Icc.mpr (starLabel_eq_one.mp
      ((hf.label (mem hx)).trans (starLabel_eq_one.mpr (mem_Icc.mp hx)))))
    (fun x hx y hy => hf.inj (mem hx) (mem hy))
  simpa using this

/-! ### The whole sequence -/

private theorem ite_ne {α : Type*} {p : Prop} [Decidable p] {a b c : α} (ha : a ≠ c) (hb : b ≠ c) :
    (if p then a else b) ≠ c := by
  split_ifs <;> assumption

/-- No tree embeds into a smaller one. -/
theorem size_le_of_embeds {k : ℕ} {S T : LabelledTree k} (h : S.Embeds T) : S.size ≤ T.size :=
  Fin.le_of_embedding h.choose

/-- One less than the number of vertices, and the number of blue leaves, in the stars at positions
4 to 14. -/
def stars : Fin 11 → ℕ × ℕ :=
  ![(3, 3), (4, 2), (3, 2), (6, 1), (5, 1), (4, 1), (3, 1), (10, 0), (9, 0), (8, 0), (7, 0)]

/-- The block of w from i + 1 through 2(i + 1), with positions counted from one. -/
def block {k : ℕ} (w : List (Fin k)) (i : ℕ) : List (Fin k) := (w.drop i).take (i + 2)

/-- Fourteen small trees, and then four combs for each block of w. -/
noncomputable def treeSeq (w : List (Fin 4)) : ℕ → LabelledTree 3
  | 0 => spider 0 fun _ => 2
  | 1 => spider 1 fun _ => 1
  | 2 => spider 2 rootLabel
  | t + 3 => if h : t < 11 then spider (stars ⟨t, h⟩).1 (starLabel (stars ⟨t, h⟩).2)
      else comb (block w ((t - 11) / 4)) (6 - (t - 11) % 4)

/-- A word on four letters in which no block is a subsequence of a later block gives a sequence of
trees with three colours that is longer than the word. -/
theorem admissible_of_word {m : ℕ} (w : List (Fin 4)) (hw : w.length = m)
    (bad : ∀ i j, i < j → 2 * (j + 1) ≤ m → ¬ (block w i).Sublist (block w j)) :
    LabelledTree.Admissible 3 (14 + 4 * (m / 2)) := by
  have length {i : ℕ} (hi : 2 * (i + 1) ≤ m) : (block w i).length = i + 2 := by
    simp only [block, List.length_take, List.length_drop]; omega
  have small : ∀ t : Fin 11, (stars t).1 ≤ t + 3 ∧ 3 ≤ (stars t).1 ∧ (stars t).2 ≤ 3 := by decide
  have down : ∀ s t : Fin 11, s < t → (stars t).2 < (stars s).2 ∨ (stars t).1 < (stars s).1 := by
    decide
  refine ⟨fun t => treeSeq w t, fun ⟨t, ht⟩ => ?_, fun ⟨s, hs⟩ ⟨t, ht⟩ hst h => ?_⟩
  · match t with
    | 0 | 1 | 2 => simp [treeSeq, size_spider]
    | t + 3 =>
      by_cases h : t < 11
      · simp only [treeSeq, h, dite_true, size_spider]
        exact Nat.succ_le_succ (small ⟨t, h⟩).1
      · simp only [treeSeq, h, dite_false, size_comb]
        rw [length (by omega)]
        omega
  · replace hst : s < t := hst
    replace h : (treeSeq w s).Embeds (treeSeq w t) := h
    match s, t with
    | 0, 1 => exact not_red_embeds (fun _ => (by decide : (1 : Fin 3) ≠ 2)) h
    | 0, 2 => exact not_red_embeds (fun _ => ite_ne (by decide) (by decide)) h
    | 0, t + 3 =>
      by_cases ht' : t < 11
      · simp only [treeSeq, ht', dite_true] at h
        exact not_red_embeds (fun _ => ite_ne (by decide) (by decide)) h
      · simp only [treeSeq, ht', dite_false] at h
        exact not_red_embeds (fun _ => ite_ne (by decide) (by decide)) h
    | 1, 2 => exact not_pair_embeds_root h
    | 1, t + 3 =>
      by_cases ht' : t < 11
      · simp only [treeSeq, ht', dite_true] at h
        exact not_pair_embeds_star (small _).2.2 h
      · simp only [treeSeq, ht', dite_false] at h
        exact not_pair_embeds_comb _ _ h
    | 2, t + 3 =>
      by_cases ht' : t < 11
      · simp only [treeSeq, ht', dite_true] at h
        exact not_root_embeds_star h
      · simp only [treeSeq, ht', dite_false] at h
        exact not_root_embeds_comb _ _ h
    | s + 3, t + 3 =>
      by_cases ht' : t < 11
      · have hs' : s < 11 := by omega
        simp only [treeSeq, ht', hs', dite_true] at h
        have blue := blue_le_of_star_embeds ((small _).2.2.trans (small _).2.1) h
        have size := size_le_of_embeds h
        rw [size_spider, size_spider] at size
        have := down ⟨s, hs'⟩ ⟨t, ht'⟩ (Fin.mk_lt_mk.mpr (by omega))
        omega
      by_cases hs' : s < 11
      · simp only [treeSeq, ht', hs', dite_true, dite_false] at h
        exact not_star_embeds_comb (small _).2.1 _ _ h
      simp only [treeSeq, ht', hs', dite_false] at h
      by_cases same : (s - 11) / 4 = (t - 11) / 4
      · have size := size_le_of_embeds h
        rw [size_comb, size_comb, same] at size
        omega
      · exact bad _ _ (by omega) (by omega) (sublist_of_embeds (by omega) h)

/-- The blocks of a word on k letters in which no block is a subsequence of a later block are a bad
sequence for Higman's lemma, so such words have bounded length. -/
theorem exists_word_bound (k : ℕ) : ∃ N, ∀ m (w : List (Fin k)),
    (∀ i j, i < j → 2 * (j + 1) ≤ m → ¬ (block w i).Sublist (block w j)) → m ≤ N := by
  obtain ⟨N, hN⟩ := BadSequence.exists_length_bound
    (S := fun i => {w : List (Fin k) | w.length ≤ i + 2})
    BadSequence.wellQuasiOrdered_sublist fun i => List.finite_length_le _ _
  refine ⟨2 * N + 1, fun m w bad => ?_⟩
  have := hN (m / 2) (fun i => block w i)
    ⟨fun i => List.length_take_le _ _, fun i j hij => bad i j hij (by omega)⟩
  omega

end Googology.CombTree
