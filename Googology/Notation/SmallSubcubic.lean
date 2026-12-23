import Googology.Notation.TreeCode
import Mathlib.Tactic.IntervalCases

/-!
# Small subcubic graphs that are not contained in codes of trees

A domino is a cycle of length six with a chord that joins opposite vertices, so both sides of the
chord have two vertices. In the code of a tree one side of each chord has a single vertex. So a
domino does not embed in a code, and neither do K₄, K₂,₃, a hexagon with two parallel short chords,
and a cycle of length seven with a chord that has two and three vertices at its sides.

A kite is a domino with a path attached to one of its vertices. We compare these graphs and a few
other ones by counting vertices of degree three and by looking at sets with at most two leaving
edges. The remaining questions are about the finitely many subsets of a small graph, and are
decided by computation.
-/

namespace Googology.SmallSubcubic

open EdgeCut

variable {n m : ℕ}

/-- The graph on 0, …, n − 1 with the listed edges. Edges with other ends are ignored. -/
def ofEdges (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val, y.val) ∈ l ∨ (y.val, x.val) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (l : List (ℕ × ℕ)) : DecidableRel (ofEdges n l).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x.val, y.val) ∈ l ∨ (y.val, x.val) ∈ l)))

/-- The number of edges that leave B. -/
def out (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n => e.1 ∈ B ∧ e.2 ∉ B ∧ G.Adj e.1 e.2).card

theorem encard_cut (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    (cut G B).encard = out G B := by
  rw [out, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext e
  simp [cut]

/-- The complete graph with four vertices. -/
def tetra := ofEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The complete bipartite graph with parts {0, 4} and {1, 2, 3}. -/
def bipartite := ofEdges 5 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)]

/-- A hexagon with two parallel chords that cut off one vertex each. -/
def hexagon := ofEdges 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 2), (3, 5)]

/-- A heptagon with a chord that has two and three vertices at its sides. -/
def heptagon := ofEdges 7 [(0, 1), (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1)]

/-- A domino with a leaf attached to both vertices at one side of the chord. -/
def twoLeaves := ofEdges 8
  [(0, 1), (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (2, 6), (3, 7)]

/-- A domino with a path of length two attached by its middle vertex. -/
def cherry := ofEdges 9
  [(0, 1), (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (2, 6), (6, 7), (6, 8)]

/-- A domino with a path of r vertices attached to vertex 2, for r at most four. -/
def kite (r : ℕ) := ofEdges (6 + r) [(0, 1), (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1),
  (2, 6), (6, 7), (7, 8), (8, 9)]

instance : DecidableRel tetra.Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)
instance : DecidableRel bipartite.Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)
instance : DecidableRel hexagon.Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)
instance : DecidableRel heptagon.Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)
instance : DecidableRel twoLeaves.Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)
instance : DecidableRel cherry.Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)
instance (r : ℕ) : DecidableRel (kite r).Adj := inferInstanceAs (DecidableRel (ofEdges _ _).Adj)

/-- A graph is connected if every vertex except 0 has a smaller neighbour. -/
theorem linked_of_smaller {G : SimpleGraph (Fin (n + 1))} (h : ∀ x, x ≠ 0 → ∃ y < x, G.Adj x y) :
    Linked G := by
  intro B hB
  have key (x) : x ∈ B ↔ 0 ∈ B := by
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      by_cases hx : x = 0
      · rw [hx]
      obtain ⟨y, hy, adj⟩ := h x hx
      rw [← ih y hy]
      exact ⟨fun h => by_contra fun h' => hB.le (show (x, y) ∈ cut G B from ⟨h, h', adj⟩),
        fun h => by_contra fun h' => hB.le (show (y, x) ∈ cut G B from ⟨h, h', adj.symm⟩)⟩
  by_cases h : 0 ∈ B
  · exact .inr (Set.eq_univ_of_forall fun x => (key x).mpr h)
  · exact .inl (Set.eq_empty_of_forall_notMem fun x hx => h ((key x).mp hx))

theorem linked_tetra : Linked tetra := linked_of_smaller (by decide +kernel)
theorem linked_bipartite : Linked bipartite := linked_of_smaller (by decide +kernel)
theorem linked_hexagon : Linked hexagon := linked_of_smaller (by decide +kernel)
theorem linked_heptagon : Linked heptagon := linked_of_smaller (by decide +kernel)
theorem linked_twoLeaves : Linked twoLeaves := linked_of_smaller (by decide +kernel)
theorem linked_cherry : Linked cherry := linked_of_smaller (by decide +kernel)
theorem linked_kite {r : ℕ} (hr : r ≤ 4) : Linked (kite r) := by
  interval_cases r <;> exact linked_of_smaller (by decide +kernel)

/-- A graph without a bridge: only trivial sets have at most one leaving edge. -/
def Bridgeless (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ B, out G B ≤ 1 → B = ∅ ∨ B = Finset.univ

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Decidable (Bridgeless G) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem bridgeless_tetra : Bridgeless tetra := by decide +kernel
theorem bridgeless_bipartite : Bridgeless bipartite := by decide +kernel
theorem bridgeless_hexagon : Bridgeless hexagon := by decide +kernel
theorem bridgeless_heptagon : Bridgeless heptagon := by decide +kernel
theorem bridgeless_domino : Bridgeless (kite 0) := by decide +kernel

/-! ### Comparing small graphs -/

section

variable {X : SimpleGraph (Fin n)} [DecidableRel X.Adj]

/-- Sets of numbered vertices pull back to sets of numbered vertices. -/
theorem out_preimage_le {Y : SimpleGraph (Fin m)} [DecidableRel Y.Adj] {f : Fin n ↪ Fin m}
    (hf : IsCutEmbedding X Y f) (A : Finset (Fin m)) :
    out X (Finset.univ.filter fun x => f x ∈ A) ≤ out Y A := by
  have := hf A
  rw [encard_cut, show f ⁻¹' (A : Set (Fin m)) =
    (Finset.univ.filter fun x => f x ∈ A : Finset (Fin n)) by ext; simp, encard_cut] at this
  exact Nat.cast_le.mp this

theorem card_preimage_le (f : Fin n ↪ Fin m) (A : Finset (Fin m)) :
    (Finset.univ.filter fun x => f x ∈ A).card ≤ A.card :=
  Finset.card_le_card_of_injOn f (fun _ hx => (Finset.mem_filter.mp hx).2) f.injective.injOn

/-- The vertices of degree at least three. -/
def hubs (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun x => 3 ≤ out X {x}

theorem map_mem_hubs {Y : SimpleGraph (Fin m)} [DecidableRel Y.Adj] {f : Fin n ↪ Fin m}
    (hf : IsCutEmbedding X Y f) {x : Fin n} (hx : x ∈ hubs X) : f x ∈ hubs Y := by
  have := out_preimage_le hf {f x}
  rw [show (Finset.univ.filter fun y => f y ∈ ({f x} : Finset (Fin m))) = {x} by
    ext; simp] at this
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans this⟩

/-- The number of vertices of degree three cannot decrease. -/
theorem not_embeds_of_hubs {Y : SimpleGraph (Fin m)} [DecidableRel Y.Adj]
    (h : (hubs Y).card < (hubs X).card) : ¬ CutEmbeds X Y := fun ⟨f, hf⟩ =>
  h.not_ge (Finset.card_le_card_of_injOn f (fun _ => map_mem_hubs hf) f.injective.injOn)

/-- Suppose that two sets S and T, each with at most two leaving edges, cover Y up to at most q
vertices, and that each of them has at most p vertices outside the sets D and E, which have one
leaving edge. If X has no bridge, then nothing goes to D or E. So the preimages of S and T have at
most p vertices. If in addition such sets with two leaving edges have at most r vertices in X, then
X has at most 2r + q vertices. -/
theorem not_embeds_of_sides (hX : Bridgeless X) {p q r : ℕ}
    (small : ∀ B : Finset (Fin n), B.card ≤ p → out X B ≤ 2 → B.card ≤ r) (hn : 2 * r + q < n)
    {Y : SimpleGraph (Fin m)} [DecidableRel Y.Adj] (S T D E : Finset (Fin m))
    (hY : out Y D ≤ 1 ∧ out Y E ≤ 1 ∧ out Y S ≤ 2 ∧ out Y T ≤ 2 ∧ (S \ (D ∪ E)).card ≤ p ∧
      (T \ (D ∪ E)).card ≤ p ∧ (S ∪ T)ᶜ.card ≤ q) (hD : D.card < n) (hE : E.card < n) :
    ¬ CutEmbeds X Y := by
  rintro ⟨f, hf⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hY
  let pre (A : Finset (Fin m)) := Finset.univ.filter fun x => f x ∈ A
  have avoid {A : Finset (Fin m)} (hA : out Y A ≤ 1) (hA' : A.card < n) (x) : f x ∉ A := by
    rcases hX (pre A) ((out_preimage_le hf A).trans hA) with h | h
    · exact fun hx => Finset.notMem_empty x (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    · have := card_preimage_le f A
      rw [show (Finset.univ.filter fun x => f x ∈ A) = Finset.univ from h, Finset.card_fin] at this
      omega
  have side {A : Finset (Fin m)} (hA : out Y A ≤ 2) (hA' : (A \ (D ∪ E)).card ≤ p) :
      (pre A).card ≤ r := by
    refine small _ (le_trans ?_ hA') ((out_preimage_le hf A).trans hA)
    refine Finset.card_le_card_of_injOn f (fun x hx => ?_) f.injective.injOn
    have := (Finset.mem_filter.mp hx).2
    simp [this, avoid h₁ hD x, avoid h₂ hE x]
  have hS := side h₃ h₅
  have hT := side h₄ h₆
  have rest := (card_preimage_le f (S ∪ T)ᶜ).trans h₇
  have cover : (Finset.univ : Finset (Fin n)) ⊆ (pre S ∪ pre T) ∪ pre (S ∪ T)ᶜ := by
    intro x _
    by_cases h : f x ∈ S <;> by_cases h' : f x ∈ T <;> simp [pre, h, h']
  have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le (pre S) (pre T)
  have rest : (pre (S ∪ T)ᶜ).card ≤ q := rest
  rw [Finset.card_fin] at all
  omega

end

/-! ### Codes of trees -/

/-- Let x and y have degree three in a graph X without bridges that embeds in a code. Then x and y
go to the ends of a chord, and all other vertices, up to one of them, go to one side. So there is
no other vertex of degree three, and the other vertices have at most two edges to the rest. -/
theorem not_embeds_code {X : SimpleGraph (Fin n)} [DecidableRel X.Adj] (hX : Bridgeless X)
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∈ hubs X) (hy : y ∈ hubs X)
    (h : (∃ z ∈ hubs X, z ≠ x ∧ z ≠ y) ∨ ∀ z, 2 < out X {x, y, z}ᶜ) {K : ℕ}
    (T : TreeCode.Plan K) : ¬ CutEmbeds X T.code := by
  classical
  rintro ⟨f, hf⟩
  have trivial_cut {B : Set (Fin n)} (hB : (cut X B).encard ≤ 1) : B = ∅ ∨ B = Set.univ := by
    obtain ⟨B, rfl⟩ : ∃ B' : Finset (Fin n), ↑B' = B := ⟨B.toFinset, by simp⟩
    rw [encard_cut] at hB
    exact (hX B (Nat.cast_le.mp hB)).imp (by simp +contextual) (by simp +contextual)
  have close {x y : Fin n} (B : Set (Fin n)) (hB : (cut X B).encard ≤ 1) : x ∈ B ↔ y ∈ B := by
    rcases trivial_cut hB with rfl | rfl <;> simp
  have chord {x} (hx : x ∈ hubs X) : ∃ w, TreeCode.Plan.IsChord w (f x) := by
    obtain ⟨⟨a, a'⟩, ha, ⟨b, b'⟩, hb, ⟨c, c'⟩, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha hb hc
    obtain ⟨rfl, -, ha⟩ := ha
    obtain ⟨rfl, -, hb⟩ := hb
    obtain ⟨rfl, -, hc⟩ := hc
    exact TreeCode.Plan.exists_isChord hf ha hb hc (by simpa using hab) (by simpa using hac)
      (by simpa using hbc) fun B hB h => ⟨(close B hB).not.mp h, (close B hB).not.mp h,
        (close B hB).not.mp h⟩
  obtain ⟨w, hw⟩ := chord hx
  have same {z} (hz : z ∈ hubs X) : TreeCode.Plan.IsChord w (f z) := by
    obtain ⟨w', hw'⟩ := chord hz
    exact hw.node_eq hf close hw' ▸ hw'
  have hw' := same hy
  -- The vertices x and y already go to the two ends of the chord.
  have only {z} (hz : TreeCode.Plan.IsChord w (f z)) : z = x ∨ z = y := by
    by_contra! h
    have h₁ := f.injective.ne h.1
    have h₂ := f.injective.ne h.2
    have h₃ := f.injective.ne hxy
    rcases hz with hz | hz <;> rcases hw with hw | hw <;> rcases hw' with hw' | hw' <;> simp_all
  rcases h with ⟨z, hz, hne⟩ | h
  · exact (only (same hz)).elim hne.1 hne.2
  have labels (z) : f z ∉ TreeCode.Plan.labels w 0 := by
    have := close (x := z) (y := x) _
      ((hf _).trans (TreeCode.Plan.cut_labels_le (w := w) (.inl rfl)).1)
    refine this.not.mpr ?_
    rintro ⟨i, -, h⟩
    rcases hw with h' | h' <;> cases h'.symm.trans h
  obtain ⟨z, hz, hz'⟩ : ∃ z, (f z = .a w ∨ z = x) ∧ ∀ z', f z' = .a w → z' = z := by
    by_cases h : ∃ z, f z = .a w
    · obtain ⟨z, hz⟩ := h
      exact ⟨z, .inl hz, fun z' hz' => f.injective (hz'.trans hz.symm)⟩
    · exact ⟨x, .inr rfl, fun z' hz' => (h ⟨z', hz'⟩).elim⟩
  have pre : f ⁻¹' TreeCode.Plan.far w = (({x, y, z}ᶜ : Finset (Fin n)) : Set (Fin n)) := by
    ext z'
    simp only [Finset.coe_compl, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hnear, hu, hv⟩ (rfl | rfl | rfl)
      · exact not_or.mpr ⟨hu, hv⟩ hw
      · exact not_or.mpr ⟨hu, hv⟩ hw'
      · rcases hz with h | rfl
        · exact hnear (.inl h)
        · exact not_or.mpr ⟨hu, hv⟩ hw
    · intro h
      refine ⟨?_, not_or.mp fun h' => h ((only h').imp_right .inl)⟩
      rintro (h' | h')
      · exact h (.inr (.inr (hz' _ h')))
      · exact labels _ h'
  have := (hf _).trans (TreeCode.Plan.cut_far_le w)
  rw [pre, encard_cut] at this
  exact absurd (h z) (Nat.cast_le.mp this).not_gt

/-! ### The comparisons we need -/

theorem tetra_not_bipartite : ¬ CutEmbeds tetra bipartite :=
  not_embeds_of_hubs (by decide +kernel)

/-- In K₄ every nonempty proper set has at least three leaving edges. -/
theorem tetra_small : ∀ B, B.card ≤ 3 → out tetra B ≤ 2 → B.card ≤ 0 := by decide +kernel

theorem bipartite_small : ∀ B, B.card ≤ 3 → out bipartite B ≤ 2 → B.card ≤ 1 := by decide +kernel

theorem hexagon_small : ∀ B, B.card ≤ 2 → out hexagon B ≤ 2 → B.card ≤ 1 := by decide +kernel

theorem tetra_not_hexagon : ¬ CutEmbeds tetra hexagon :=
  not_embeds_of_sides (q := 0) bridgeless_tetra tetra_small (by decide)
    {0, 1, 2} {3, 4, 5} ∅ ∅ (by decide +kernel) (by decide) (by decide)

theorem bipartite_not_hexagon : ¬ CutEmbeds bipartite hexagon :=
  not_embeds_of_sides (q := 0) bridgeless_bipartite bipartite_small (by decide)
    {0, 1, 2} {3, 4, 5} ∅ ∅ (by decide +kernel) (by decide) (by decide)

theorem tetra_not_heptagon : ¬ CutEmbeds tetra heptagon :=
  not_embeds_of_hubs (by decide +kernel)

theorem hexagon_not_heptagon : ¬ CutEmbeds hexagon heptagon :=
  not_embeds_of_hubs (by decide +kernel)

theorem bipartite_not_heptagon : ¬ CutEmbeds bipartite heptagon :=
  not_embeds_of_sides (q := 2) bridgeless_bipartite bipartite_small (by decide)
    {2, 3} {4, 5, 6} ∅ ∅ (by decide +kernel) (by decide) (by decide)

/-- The first four graphs have no bridge, and they do not fit around a chord with two vertices at
both sides. -/
theorem not_embeds_domino_like {Y : SimpleGraph (Fin m)} [DecidableRel Y.Adj]
    (S T D E : Finset (Fin m)) (hY : out Y D ≤ 1 ∧ out Y E ≤ 1 ∧ out Y S ≤ 2 ∧ out Y T ≤ 2 ∧
      (S \ (D ∪ E)).card ≤ 2 ∧ (T \ (D ∪ E)).card ≤ 2 ∧ (S ∪ T)ᶜ.card ≤ 2) :
    (D.card < 4 → E.card < 4 → ¬ CutEmbeds tetra Y) ∧
    (D.card < 5 → E.card < 5 → ¬ CutEmbeds bipartite Y) ∧
    (D.card < 6 → E.card < 6 → ¬ CutEmbeds hexagon Y) ∧
    (D.card < 7 → E.card < 7 → ¬ CutEmbeds heptagon Y) :=
  ⟨not_embeds_of_sides bridgeless_tetra (fun B h => tetra_small B (h.trans (by decide)))
      (by decide) S T D E hY,
    not_embeds_of_sides bridgeless_bipartite (fun B h => bipartite_small B (h.trans (by decide)))
      (by decide) S T D E hY,
    not_embeds_of_sides bridgeless_hexagon hexagon_small (by decide) S T D E hY,
    not_embeds_of_sides bridgeless_heptagon (fun _ h _ => h) (by decide) S T D E hY⟩

theorem not_twoLeaves : ¬ CutEmbeds tetra twoLeaves ∧ ¬ CutEmbeds bipartite twoLeaves ∧
    ¬ CutEmbeds hexagon twoLeaves ∧ ¬ CutEmbeds heptagon twoLeaves := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := not_embeds_domino_like (Y := twoLeaves) {2, 3, 6, 7} {4, 5} {6} {7}
    (by decide +kernel)
  exact ⟨h₁ (by decide) (by decide), h₂ (by decide) (by decide), h₃ (by decide) (by decide),
    h₄ (by decide) (by decide)⟩

/-- Four vertices of degree three of the first graph would go to those of the second one, and only
one of them can go beyond the bridge. -/
theorem twoLeaves_not_cherry : ¬ CutEmbeds twoLeaves cherry := by
  rintro ⟨f, hf⟩
  let B := Finset.univ.filter fun x => f x ∈ ({6, 7, 8} : Finset (Fin 9))
  have hB : out twoLeaves B ≤ 1 := (out_preimage_le hf _).trans (by decide +kernel)
  have onto : (hubs twoLeaves).image f = hubs cherry := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact map_mem_hubs hf hx
    · rw [Finset.card_image_of_injective _ f.injective]
      decide +kernel
  obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp
    (onto.symm ▸ (by decide +kernel : (6 : Fin 9) ∈ hubs cherry))
  refine (by decide +kernel : ∀ B, out twoLeaves B ≤ 1 → (hubs twoLeaves ∩ B).card ≠ 1) B hB
    (Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_inter.mpr ⟨hx, by simp [B, hx']⟩, fun y hy => ?_⟩⟩)
  obtain ⟨hy, hyB⟩ := Finset.mem_inter.mp hy
  have := (by decide +kernel : ∀ z ∈ hubs cherry, z ∈ ({6, 7, 8} : Finset (Fin 9)) → z = 6)
    _ (map_mem_hubs hf hy) (Finset.mem_filter.mp hyB).2
  exact f.injective (this.trans hx'.symm)

theorem not_cherry : ¬ CutEmbeds tetra cherry ∧ ¬ CutEmbeds bipartite cherry ∧
    ¬ CutEmbeds hexagon cherry ∧ ¬ CutEmbeds heptagon cherry ∧ ¬ CutEmbeds twoLeaves cherry := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := not_embeds_domino_like (Y := cherry) {2, 3, 6, 7, 8} {4, 5} {6, 7, 8} ∅
    (by decide +kernel)
  exact ⟨h₁ (by decide) (by decide), h₂ (by decide) (by decide), h₃ (by decide) (by decide),
    h₄ (by decide) (by decide), twoLeaves_not_cherry⟩

theorem not_kite {r : ℕ} (hr : r ≤ 4) : ¬ CutEmbeds tetra (kite r) ∧
    ¬ CutEmbeds bipartite (kite r) ∧ ¬ CutEmbeds hexagon (kite r) ∧ ¬ CutEmbeds heptagon (kite r) ∧
    ¬ CutEmbeds twoLeaves (kite r) ∧ ¬ CutEmbeds cherry (kite r) := by
  have sides (S T D : Finset (Fin (6 + r))) (hY : out (kite r) D ≤ 1 ∧ out (kite r) ∅ ≤ 1 ∧
      out (kite r) S ≤ 2 ∧ out (kite r) T ≤ 2 ∧ (S \ (D ∪ ∅)).card ≤ 2 ∧ (T \ (D ∪ ∅)).card ≤ 2 ∧
      (S ∪ T)ᶜ.card ≤ 2) (hD : D.card < 5) :
      ¬ CutEmbeds bipartite (kite r) ∧ ¬ CutEmbeds heptagon (kite r) := by
    obtain ⟨-, h₂, -, h₄⟩ := not_embeds_domino_like S T D ∅ hY
    exact ⟨h₂ hD (Nat.succ_pos _), h₄ (hD.trans (by decide)) (Nat.succ_pos _)⟩
  have sides := sides (Finset.univ.filter fun x => x.val = 2 ∨ x.val = 3 ∨ 6 ≤ x.val)
    (Finset.univ.filter fun x => x.val = 4 ∨ x.val = 5) (Finset.univ.filter fun x => 6 ≤ x.val)
    (by interval_cases r <;> decide +kernel) (by interval_cases r <;> decide +kernel)
  have hubs : (hubs (kite r)).card < 4 := by interval_cases r <;> decide +kernel
  exact ⟨not_embeds_of_hubs (hubs.trans_eq (by decide +kernel)), sides.1,
    not_embeds_of_hubs (hubs.trans_eq (by decide +kernel)), sides.2,
    not_embeds_of_hubs (hubs.trans_eq (by decide +kernel)),
    not_embeds_of_hubs (hubs.trans_eq (by decide +kernel))⟩

/-- The longer kite contains the shorter one. -/
theorem kite_embeds {r s : ℕ} (h : r ≤ s) : CutEmbeds (kite r) (kite s) :=
  ⟨(Fin.castLEEmb (Nat.add_le_add_left h 6)), isCutEmbedding_of_adj _ fun _ _ adj =>
    ⟨fun h' => adj.1 (Fin.castLE_injective (Nat.add_le_add_left h 6) h'), adj.2⟩⟩

section Code

variable {K : ℕ} (T : TreeCode.Plan K)

theorem domino_not_code : ¬ CutEmbeds (kite 0) T.code :=
  not_embeds_code (x := (0 : Fin 6)) (y := (1 : Fin 6)) bridgeless_domino (by decide)
    (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)) T

theorem not_code : ¬ CutEmbeds tetra T.code ∧ ¬ CutEmbeds bipartite T.code ∧
    ¬ CutEmbeds hexagon T.code ∧ ¬ CutEmbeds heptagon T.code ∧ ¬ CutEmbeds twoLeaves T.code ∧
    ¬ CutEmbeds cherry T.code := by
  refine ⟨?_, ?_, ?_, ?_, fun h => domino_not_code T (.trans ?_ h),
    fun h => domino_not_code T (.trans ?_ h)⟩
  · exact not_embeds_code (x := 0) (y := 1) bridgeless_tetra (by decide) (by decide +kernel)
      (by decide +kernel) (.inl (by decide +kernel)) T
  · exact not_embeds_code (x := 0) (y := 4) bridgeless_bipartite (by decide) (by decide +kernel)
      (by decide +kernel) (.inr (by decide +kernel)) T
  · exact not_embeds_code (x := 0) (y := 2) bridgeless_hexagon (by decide) (by decide +kernel)
      (by decide +kernel) (.inl (by decide +kernel)) T
  · exact not_embeds_code (x := 0) (y := 1) bridgeless_heptagon (by decide) (by decide +kernel)
      (by decide +kernel) (.inr (by decide +kernel)) T
  · exact ⟨Fin.castLEEmb (by decide), isCutEmbedding_of_adj _ (by decide +kernel)⟩
  · exact ⟨Fin.castLEEmb (by decide), isCutEmbedding_of_adj _ (by decide +kernel)⟩

end Code

end Googology.SmallSubcubic
