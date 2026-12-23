import Googology.Notation.ForestGame
import Googology.Notation.PathForest

/-!
# From sequences of subcubic graphs to sequences of forests

If a graph of a sequence is replaced by a larger one, it excludes less. The first graph of the
sequence for SSCG(2) has at most three vertices, so it may be taken to be a triangle, and the later
graphs have no cycles. The second graph then is part of a star with three leaves or of a path with
four vertices.

* After the star no vertex has three neighbours, so the components are paths. The third graph is
  part of a path with five vertices, and after it the paths have at most four vertices.
* After the path with four vertices the components are stars.

In both cases a longest path or largest star is a whole component, so a graph splits into such
pieces, and the numbers of the pieces with one to four vertices describe it. If these numbers have
a place in those of a later graph in the sense of `ForestGame`, the graph embeds in the later one.
-/

namespace Googology.SubcubicForests

open SubcubicGraph ForestGame

/-! ## Embeddings -/

/-- An injection of the vertices that preserves edges. -/
def Sub (G H : SubcubicGraph) : Prop :=
  ∃ f : Fin G.size → Fin H.size, f.Injective ∧ ∀ x y, G.graph.Adj x y → H.graph.Adj (f x) (f y)

/-- To replace a graph by a larger one keeps the embeddings. An edge may change its direction. -/
theorem Sub.embeds_of_embeds {G R H : SubcubicGraph} (h : Sub G R) (h' : R.Embeds H) :
    G.Embeds H := by
  obtain ⟨g, inj, adj⟩ := h
  obtain ⟨f, path, isPath, avoid, disjoint⟩ := h'
  have key (e : G.Edge) : ∃ (d : R.Edge) (w : H.graph.Walk (f (g e.val.1)) (f (g e.val.2))),
      (d.val = (g e.val.1, g e.val.2) ∨ d.val = (g e.val.2, g e.val.1)) ∧ w.IsPath ∧
        ∀ v, v ∈ w.support ↔ v ∈ (path d).support := by
    have adj := adj _ _ e.prop.2
    rcases lt_or_gt_of_ne adj.ne with lt | lt
    · exact ⟨⟨(_, _), lt, adj⟩, path ⟨(_, _), lt, adj⟩, .inl rfl, isPath _, fun _ => Iff.rfl⟩
    · exact ⟨⟨(_, _), lt, adj.symm⟩, (path ⟨(_, _), lt, adj.symm⟩).reverse, .inr rfl,
        (isPath _).reverse, fun v => by simp⟩
  choose d w hd hw support using key
  have ends (e : G.Edge) (r) (hr : f r ∈ (w e).support) : r = g e.val.1 ∨ r = g e.val.2 := by
    have := avoid _ _ ((support e _).mp hr)
    rcases hd e with h | h <;> rw [h] at this
    · exact this
    · exact this.symm
  refine ⟨⟨fun x => f (g x), f.injective.comp inj⟩, w, hw,
    fun e v hv => (ends e _ hv).imp (inj ·) (inj ·), fun e e' ne v hv hv' => ?_⟩
  have ne' : d e ≠ d e' := fun h => by
    have lt := e.prop.1
    have lt' := e'.prop.1
    have h1 := hd e
    rw [h] at h1
    rcases hd e' with h2 | h2 <;> rw [h2] at h1 <;> simp only [Prod.mk.injEq] at h1 <;>
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> have a := inj a <;> have b := inj b
    · exact ne (Subtype.ext (Prod.ext a.symm b.symm))
    · rw [a, b] at lt'
      exact lt.asymm lt'
    · rw [a, b] at lt'
      exact lt.asymm lt'
    · exact ne (Subtype.ext (Prod.ext b.symm a.symm))
  obtain ⟨r, rfl⟩ := disjoint _ _ ne' v ((support e v).mp hv) ((support e' v).mp hv')
  rcases ends e r hv with rfl | rfl <;> exact ⟨_, rfl⟩

/-- An edge is a path. -/
theorem exists_walk_of_adj {G : SubcubicGraph} {a b : Fin G.size} (h : G.graph.Adj a b) :
    ∃ w : G.graph.Walk a b, w.IsPath ∧ ∀ v ∈ w.support, v = a ∨ v = b :=
  ⟨.cons h .nil, by simpa using h.ne, fun v hv => by simpa using hv⟩

theorem Sub.embeds {G H : SubcubicGraph} (h : Sub G H) : G.Embeds H := by
  obtain ⟨f, inj, adj⟩ := h
  choose path isPath support using fun e : G.Edge => exists_walk_of_adj (adj _ _ e.prop.2)
  refine ⟨⟨f, inj⟩, path, isPath, fun e v hv => (support e _ hv).imp (inj ·) (inj ·),
    fun e _ _ v hv _ => ?_⟩
  rcases support e v hv with rfl | rfl <;> exact ⟨_, rfl⟩

variable {G : SubcubicGraph}

/-- The path with k vertices. -/
def line (k : ℕ) : SubcubicGraph where
  size := k
  graph :=
    { Adj := fun x y => y.val = x.val + 1 ∨ x.val = y.val + 1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => by omega⟩ }
  subcubic := fun v => by
    have h : ({v.val - 1, v.val + 1} : Set ℕ).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    refine (Set.ncard_le_ncard_of_injOn Fin.val ?_ Fin.val_injective.injOn).trans (h.trans ?_)
    · intro w hw
      have : w.val = v.val + 1 ∨ v.val = w.val + 1 := hw
      change w.val = v.val - 1 ∨ w.val = v.val + 1
      omega
    · decide

/-! ## Pieces -/

/-- The vertices of the list have the edges of a shape, which says what positions are joined. -/
def Piece (E : ℕ → ℕ → Prop) (G : SubcubicGraph) (l : List (Fin G.size)) : Prop :=
  ∀ i j (hi : i < l.length) (hj : j < l.length), E i j → G.graph.Adj l[i] l[j]

/-- A path joins each position to the next one. -/
def Next (i j : ℕ) : Prop := j = i + 1

/-- A star joins the first position to all others. -/
def Center (i j : ℕ) : Prop := i = 0 ∧ 0 < j

theorem line_embeds {l : List (Fin G.size)} (hl : Piece Next G l) (nodup : l.Nodup) :
    (line l.length).Embeds G := by
  refine Sub.embeds ⟨fun i => l[i.val], fun i j h => Fin.ext ((nodup.getElem_inj_iff).mp h),
    fun x y h => ?_⟩
  rcases h with h | h
  · exact hl _ _ x.isLt y.isLt h
  · exact (hl _ _ y.isLt x.isLt h).symm

/-- A vertex with three neighbours. -/
def Fork (G : SubcubicGraph) (c x y z : Fin G.size) : Prop :=
  G.graph.Adj c x ∧ G.graph.Adj c y ∧ G.graph.Adj c z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem Fork.star_embeds {c x y z : Fin G.size} (h : Fork G c x y z) :
    PathForest.star.Embeds G := by
  obtain ⟨hx, hy, hz, xy, xz, yz⟩ := h
  let f : Fin 4 → Fin G.size := ![c, x, y, z]
  have inj : f.Injective := by
    have := hx.ne
    have := hy.ne
    have := hz.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have center : ∀ i : Fin 4, i ≠ 0 → G.graph.Adj (f 0) (f i) := fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | assumption
  refine Sub.embeds ⟨f, inj, ?_⟩
  rintro i j ⟨ne, rfl | rfl⟩
  · exact center j ne.symm
  · exact (center i ne).symm

/-- The way along a path from position i to position j. -/
theorem exists_walk {l : List (Fin G.size)} (hl : Piece Next G l) (nodup : l.Nodup) {j : ℕ}
    (hj : j < l.length) : ∀ k i (h : i + k = j), ∃ w : G.graph.Walk (l[i]'(by omega)) l[j],
      w.IsPath ∧ ∀ v ∈ w.support, ∃ s, ∃ hs : s < l.length, i ≤ s ∧ v = l[s]
  | 0, i, h => by
    obtain rfl : i = j := h
    exact ⟨.nil, .nil, fun v hv => ⟨i, hj, le_rfl, by simpa using hv⟩⟩
  | k + 1, i, h => by
    obtain ⟨w, hw, support⟩ := exists_walk hl nodup hj k (i + 1) (by omega)
    refine ⟨.cons (hl i (i + 1) (by omega) (by omega) rfl) w, hw.cons fun hi => ?_, fun v hv => ?_⟩
    · obtain ⟨s, hs, le, h⟩ := support _ hi
      have := (nodup.getElem_inj_iff).mp h
      omega
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨i, by omega, le_rfl, rfl⟩
      · obtain ⟨s, hs, le, h⟩ := support _ hv
        exact ⟨s, hs, by omega, h⟩

/-- A path closed by one more edge is a cycle, and a triangle can be drawn on every cycle. -/
theorem triangle_embeds {l : List (Fin G.size)} (hl : Piece Next G l) (nodup : l.Nodup) {i j : ℕ}
    (hj : j < l.length) (h : i + 2 ≤ j) (adj : G.graph.Adj (l[i]'(by omega)) l[j]) :
    PathForest.triangle.Embeds G := by
  have first := hl i (i + 1) (by omega) (by omega) rfl
  obtain ⟨w, hw, support⟩ := exists_walk hl nodup hj (j - (i + 1)) (i + 1) (by omega)
  have away {s : ℕ} (hs : s < l.length) (his : i + 1 ≤ s) : l[i]'(by omega) ≠ l[s] := fun e => by
    have := (nodup.getElem_inj_iff).mp e
    omega
  have ne : l[i + 1]'(by omega) ≠ l[j] := fun e => by
    have := (nodup.getElem_inj_iff).mp e
    omega
  let f : Fin 3 ↪ Fin G.size := ⟨![l[i]'(by omega), l[i + 1]'(by omega), l[j]], fun a b hab => by
    have := adj.ne
    have := first.ne
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have key (e : PathForest.triangle.Edge) : ∃ w : G.graph.Walk (f e.val.1) (f e.val.2),
      w.IsPath ∧ (∀ v, f v ∈ w.support → v = e.val.1 ∨ v = e.val.2) ∧
        (e.val ≠ ((1 : Fin 3), (2 : Fin 3)) → ∀ v ∈ w.support, v ∈ Set.range f) := by
    have single {a b : Fin 3} (hab : G.graph.Adj (f a) (f b)) :
        ∃ w : G.graph.Walk (f a) (f b), w.IsPath ∧ (∀ v, f v ∈ w.support → v = a ∨ v = b) ∧
          ∀ v ∈ w.support, v ∈ Set.range f := by
      obtain ⟨w, hw, support⟩ := exists_walk_of_adj hab
      refine ⟨w, hw, fun v hv => (support _ hv).imp (f.injective ·) (f.injective ·), fun v hv => ?_⟩
      rcases support v hv with rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨⟨a, b⟩, lt, -⟩ := e
    change Fin 3 at a b
    change a < b at lt
    fin_cases a <;> fin_cases b <;> try exact absurd lt (by decide)
    · obtain ⟨w, h1, h2, h3⟩ := single (a := 0) (b := 1) first
      exact ⟨w, h1, h2, fun _ => h3⟩
    · obtain ⟨w, h1, h2, h3⟩ := single (a := 0) (b := 2) adj
      exact ⟨w, h1, h2, fun _ => h3⟩
    · refine ⟨w, hw, fun v hv => ?_, fun h => absurd rfl h⟩
      change Fin 3 at v
      fin_cases v
      · obtain ⟨s, hs, le, h⟩ := support _ hv
        exact absurd h (away hs le)
      · exact .inl rfl
      · exact .inr rfl
  choose path isPath avoid inside using key
  refine ⟨f, path, isPath, avoid, fun e d hed v he hd => ?_⟩
  by_cases h : e.val = ((1 : Fin 3), (2 : Fin 3))
  · exact inside d (fun h' => hed (Subtype.ext (h.trans h'.symm))) v hd
  · exact inside e h v he

theorem triangle_of_adj {a b c : Fin G.size} (ab : G.graph.Adj a b) (ac : G.graph.Adj a c)
    (bc : G.graph.Adj b c) : PathForest.triangle.Embeds G := by
  refine triangle_embeds (l := [a, b, c]) (i := 0) (j := 2) ?_ ?_ (by simp) le_rfl ac
  · rintro i j hi hj rfl
    simp only [List.length_cons, List.length_nil] at hj
    have : i < 2 := by omega
    interval_cases i
    · exact ab
    · exact bc
  · have := ab.ne
    have := ac.ne
    have := bc.ne
    simp_all

/-! ## Splitting a graph into pieces -/

/-- The lists split the set S into pieces, and all edges at S are edges of the shape. -/
structure Parts (E : ℕ → ℕ → Prop) (G : SubcubicGraph) (S : Set (Fin G.size))
    (ls : List (List (Fin G.size))) : Prop where
  ne_nil : ∀ l ∈ ls, l ≠ []
  piece : ∀ l ∈ ls, Piece E G l
  nodup : ls.flatten.Nodup
  mem : ∀ x, x ∈ ls.flatten ↔ x ∈ S
  edge : ∀ x ∈ S, ∀ y, G.graph.Adj x y → ∃ l ∈ ls, ∃ i j, ∃ hi : i < l.length, ∃ hj : j < l.length,
    E i j ∧ (x = l[i] ∧ y = l[j] ∨ y = l[i] ∧ x = l[j])

/-- No edge leaves the set. -/
def Closed (G : SubcubicGraph) (S : Set (Fin G.size)) : Prop :=
  ∀ x ∈ S, ∀ y, G.graph.Adj x y → y ∈ S

/-- If every closed set contains a piece of its own, then the whole graph splits into pieces. -/
theorem exists_parts {E : ℕ → ℕ → Prop} (h : ∀ S, Closed G S → S.Nonempty →
    ∃ l : List (Fin G.size), l ≠ [] ∧ Piece E G l ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧
      ∀ x ∈ l, ∀ y, G.graph.Adj x y → ∃ i j, ∃ hi : i < l.length, ∃ hj : j < l.length,
        E i j ∧ (x = l[i] ∧ y = l[j] ∨ y = l[i] ∧ x = l[j])) :
    ∃ ls, Parts E G Set.univ ls := by
  have key : ∀ n (S : Set (Fin G.size)), S.ncard = n → Closed G S → ∃ ls, Parts E G S ls := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro S rfl closed
      rcases S.eq_empty_or_nonempty with rfl | nonempty
      · exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨l, ne, piece, nodup, sub, edge⟩ := h S closed nonempty
      have inside {x y} (hx : x ∈ l) (hy : G.graph.Adj x y) : y ∈ l := by
        obtain ⟨i, j, hi, hj, -, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ := edge x hx y hy <;>
          exact List.getElem_mem _
      let T := {x | x ∈ S ∧ x ∉ l}
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l ne
      obtain ⟨ls, hls⟩ := ih T.ncard (Set.ncard_lt_ncard ⟨fun x hx => hx.1,
        fun h => (h (sub a ha)).2 ha⟩) T rfl
        fun x hx y hy => ⟨closed x hx.1 y hy, fun h => hx.2 (inside h hy.symm)⟩
      refine ⟨l :: ls, ?_, ?_, ?_, fun x => ?_, fun x hx y hy => ?_⟩
      · simpa using ⟨ne, hls.ne_nil⟩
      · simpa using ⟨piece, hls.piece⟩
      · rw [List.flatten_cons, List.nodup_append']
        exact ⟨nodup, hls.nodup, fun x hx hx' => ((hls.mem x).mp hx').2 hx⟩
      · rw [List.flatten_cons, List.mem_append, hls.mem]
        exact ⟨fun h => h.elim (sub x) And.left, fun h => or_iff_not_imp_left.mpr fun h' => ⟨h, h'⟩⟩
      · by_cases hl : x ∈ l
        · exact ⟨l, List.mem_cons_self, edge x hl y hy⟩
        · obtain ⟨l', hl', h⟩ := hls.edge x ⟨hx, hl⟩ y hy
          exact ⟨l', List.mem_cons_of_mem _ hl', h⟩
  exact key _ _ rfl fun _ _ _ _ => trivial

/-- A longest piece in a set. -/
theorem exists_longest {E : ℕ → ℕ → Prop} (hE : ∀ i j, E i j → i < j) {S : Set (Fin G.size)}
    (h : S.Nonempty) : ∃ l : List (Fin G.size), l ≠ [] ∧ Piece E G l ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧
      ∀ l', Piece E G l' → l'.Nodup → (∀ x ∈ l', x ∈ S) → l'.length ≤ l.length := by
  classical
  obtain ⟨a, ha⟩ := h
  let P := fun k => ∃ l : List (Fin G.size), l.length = k ∧ Piece E G l ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ S
  have one : P 1 := by
    refine ⟨[a], rfl, fun i j hi hj hij => ?_, List.nodup_singleton a, by simpa using ha⟩
    have := hE i j hij
    simp only [List.length_singleton] at hi hj
    omega
  have bound {k} (hk : P k) : k ≤ G.size := by
    obtain ⟨l, rfl, -, nodup, -⟩ := hk
    simpa using nodup.length_le_card
  obtain ⟨l, hl, piece, nodup, sub⟩ := Nat.findGreatest_spec (bound one) one
  have longest {k} (hk : P k) := Nat.le_findGreatest (bound hk) hk
  refine ⟨l, ?_, piece, nodup, sub, fun l' h1 h2 h3 => hl ▸ longest ⟨l', rfl, h1, h2, h3⟩⟩
  rintro rfl
  have := longest one
  simp only [List.length_nil] at hl
  omega

/-- Without cycles and without vertices of degree three, the longest paths are components. -/
theorem exists_paths (tri : ¬ PathForest.triangle.Embeds G) (fork : ∀ c x y z, ¬ Fork G c x y z) :
    ∃ ls, Parts Next G Set.univ ls := by
  refine exists_parts fun S closed nonempty => ?_
  obtain ⟨l, ne, piece, nodup, sub, longest⟩ :=
    exists_longest (fun i j (h : j = i + 1) => by omega) nonempty
  refine ⟨l, ne, piece, nodup, sub, fun x hx y adj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hy : y ∈ l
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have ij : i ≠ j := fun h => adj.ne (by simp only [h])
    have h1 : ¬ i + 2 ≤ j := fun h => tri (triangle_embeds piece nodup hj h adj)
    have h2 : ¬ j + 2 ≤ i := fun h => tri (triangle_embeds piece nodup hi h adj.symm)
    rcases Nat.lt_or_ge i j with h | h
    · exact ⟨i, j, hi, hj, show j = i + 1 by omega, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, i, hj, hi, show i = j + 1 by omega, .inr ⟨rfl, rfl⟩⟩
  exfalso
  have hyS := closed _ (sub _ hx) y adj
  have pos : 0 < l.length := by omega
  by_cases first : i = 0
  · subst first
    have := longest (y :: l) ?_ (List.nodup_cons.mpr ⟨hy, nodup⟩)
      (by simpa using ⟨hyS, sub⟩)
    · rw [List.length_cons] at this
      omega
    rintro a b ha hb rfl
    rcases a with _ | a
    · exact adj.symm
    · exact piece a (a + 1) (by simpa using ha) (by simpa using hb) rfl
  by_cases last : i + 1 = l.length
  · have := longest (l ++ [y]) ?_
      (by simpa [List.nodup_append] using ⟨nodup, fun a ha e => hy (e ▸ ha)⟩)
      (by simpa [or_imp, forall_and] using ⟨sub, hyS⟩)
    · rw [List.length_append, List.length_singleton] at this
      omega
    rintro a b ha hb rfl
    rw [List.length_append, List.length_singleton] at hb
    rcases Nat.lt_or_ge (a + 1) l.length with h | h
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h]
      exact piece _ _ _ _ rfl
    · obtain rfl : a = i := by omega
      rw [List.getElem_append_left hi, List.getElem_append_right (by omega)]
      simpa using adj
  have before := piece (i - 1) i (by omega) hi (show i = i - 1 + 1 by omega)
  have after := piece i (i + 1) hi (by omega) rfl
  exact fork _ _ _ _ ⟨before.symm, after, adj,
    fun e => by have := (nodup.getElem_inj_iff).mp e; omega,
    fun e => hy (e ▸ List.getElem_mem _), fun e => hy (e ▸ List.getElem_mem _)⟩

/-- Without triangles and paths with four vertices, the largest stars are components. -/
theorem exists_stars (tri : ¬ PathForest.triangle.Embeds G) (path : ¬ (line 4).Embeds G) :
    ∃ ls, Parts Center G Set.univ ls := by
  refine exists_parts fun S closed nonempty => ?_
  obtain ⟨l, ne, piece, nodup, sub, longest⟩ :=
    exists_longest (E := Center) (fun i j h => h.1 ▸ h.2) nonempty
  refine ⟨l, ne, piece, nodup, sub, fun x hx y adj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have pos : 0 < l.length := by omega
  have center {k : ℕ} (hk : k < l.length) (h : 0 < k) : G.graph.Adj l[0] l[k] :=
    piece 0 k pos hk ⟨rfl, h⟩
  have line {a b c d : Fin G.size} (ab : G.graph.Adj a b) (bc : G.graph.Adj b c)
      (cd : G.graph.Adj c d) (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) : False := by
    refine path (line_embeds (l := [a, b, c, d]) ?_ ?_)
    · rintro i j hi hj rfl
      simp only [List.length_cons, List.length_nil] at hj
      have : i < 3 := by omega
      interval_cases i <;> assumption
    · have := ab.ne
      have := bc.ne
      have := cd.ne
      simp_all
  by_cases hy : y ∈ l
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have ij : i ≠ j := fun h => adj.ne (by simp only [h])
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact ⟨0, j, pos, hj, ⟨rfl, by omega⟩, .inl ⟨rfl, rfl⟩⟩
    rcases Nat.eq_zero_or_pos j with rfl | h2
    · exact ⟨0, i, pos, hi, ⟨rfl, h1⟩, .inr ⟨rfl, rfl⟩⟩
    exact absurd (triangle_of_adj (center hi h1) (center hj h2) adj) tri
  exfalso
  have hyS := closed _ (sub _ hx) y adj
  have new {k : ℕ} (hk : k < l.length) : l[k] ≠ y := fun e => hy (e ▸ List.getElem_mem _)
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · have := longest (l ++ [y]) ?_
      (by simpa [List.nodup_append] using ⟨nodup, fun a ha e => hy (e ▸ ha)⟩)
      (by simpa [or_imp, forall_and] using ⟨sub, hyS⟩)
    · rw [List.length_append, List.length_singleton] at this
      omega
    rintro a b ha hb ⟨rfl, h⟩
    rw [List.length_append, List.length_singleton] at hb
    rw [List.getElem_append_left pos]
    rcases Nat.lt_or_ge b l.length with h' | h'
    · rw [List.getElem_append_left h']
      exact center h' h
    · rw [List.getElem_append_right h']
      simpa using adj
  by_cases long : 2 < l.length
  · obtain ⟨k, hk, h2, h3⟩ : ∃ k < l.length, 0 < k ∧ k ≠ i := by
      rcases eq_or_ne i 1 with rfl | h
      · exact ⟨2, long, by decide, by decide⟩
      · exact ⟨1, by omega, by decide, h.symm⟩
    exact line (center hk h2).symm (center hi h1) adj
      (fun e => h3 ((nodup.getElem_inj_iff).mp e)) (new hk) (new pos)
  · have := longest [l[i], l[0], y] ?_ ?_ (by simp [sub, hyS])
    · simp only [List.length_cons, List.length_nil] at this
      omega
    · rintro a b ha hb ⟨rfl, h⟩
      simp only [List.length_cons, List.length_nil] at hb
      interval_cases b
      · exact (center hi h1).symm
      · exact adj
    · have := (center hi h1).ne
      have := new hi
      have := new pos
      simp_all [eq_comm]

/-! ## Small graphs -/

/-- Put the paths one after another. -/
theorem sub_line {ls : List (List (Fin G.size))} (h : Parts Next G Set.univ ls) {k : ℕ}
    (hk : G.size ≤ k) : Sub G (line k) := by
  have length : ls.flatten.length ≤ k := by
    simpa using h.nodup.length_le_card.trans (by simpa using hk)
  have mem (x) : x ∈ ls.flatten := (h.mem x).mpr trivial
  have one {x y} (adj : G.graph.Adj x y) : ls.flatten.idxOf y = ls.flatten.idxOf x + 1 ∨
      ls.flatten.idxOf x = ls.flatten.idxOf y + 1 := by
    obtain ⟨l, hl, i, _, hi, hj, rfl, h'⟩ := h.edge x trivial y adj
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
    have pos {i : ℕ} (hi : i < l.length) :
        (s ++ l :: t).flatten.idxOf l[i] = s.flatten.length + i := by
      have lt : s.flatten.length + i < (s ++ l :: t).flatten.length := by
        simp only [List.flatten_append, List.flatten_cons, List.length_append]
        omega
      have : (s ++ l :: t).flatten[s.flatten.length + i] = l[i] := by
        simp only [List.flatten_append, List.flatten_cons]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp
      rw [← this, h.nodup.idxOf_getElem]
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [pos hi, pos hj] <;> omega
  exact ⟨fun x => ⟨ls.flatten.idxOf x, (List.idxOf_lt_length_iff.mpr (mem x)).trans_le length⟩,
    fun x y e => (List.idxOf_inj (mem x)).mp (Fin.mk.inj e), fun x y => one⟩

/-- Three vertices have at most the edges of a triangle. -/
theorem sub_triangle (h : G.size ≤ 3) : Sub G PathForest.triangle :=
  ⟨Fin.castLE h, Fin.castLE_injective h, fun _ _ adj => (Fin.castLE_injective h).ne adj.ne⟩

/-- A graph with four vertices and without a triangle is part of a star or of a path. -/
theorem sub_star_or_line (tri : ¬ PathForest.triangle.Embeds G) (hG : G.size ≤ 4) :
    Sub G PathForest.star ∨ Sub G (line 4) := by
  by_cases fork : ∀ c x y z, ¬ Fork G c x y z
  · obtain ⟨ls, h⟩ := exists_paths tri fork
    exact .inr (sub_line h hG)
  push Not at fork
  obtain ⟨c, x, y, z, hx, hy, hz, xy, xz, yz⟩ := fork
  have nodup : [c, x, y, z].Nodup := by
    have := hx.ne
    have := hy.ne
    have := hz.ne
    simp_all
  have all (v) : v ∈ [c, x, y, z] := by
    have card : [c, x, y, z].toFinset.card = 4 := List.toFinset_card_of_nodup nodup
    have : [c, x, y, z].toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
        rw [card, Fintype.card_fin]
        exact hG))
    exact List.mem_toFinset.mp (this ▸ Finset.mem_univ v)
  have center {u v} (h : G.graph.Adj u v) : u = c ∨ v = c := by
    by_contra! no
    have near {w} (hw : w ≠ c) : G.graph.Adj c w := by
      have := all w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [absurd rfl hw, hx, hy, hz]
    exact tri (triangle_of_adj (near no.1) (near no.2) h)
  refine .inl ⟨fun v => (⟨[c, x, y, z].idxOf v, List.idxOf_lt_length_iff.mpr (all v)⟩ : Fin 4),
    fun u v e => (List.idxOf_inj (all u)).mp (Fin.mk.inj e), fun u v h => ⟨fun e =>
      h.ne ((List.idxOf_inj (all u)).mp (Fin.mk.inj e)), ?_⟩⟩
  exact (center h).imp (fun e => Fin.ext (by simp [e])) fun e => Fin.ext (by simp [e])

/-! ## The order of the forests -/

/-- Disjoint pieces with the given numbers of vertices. -/
def Packs (E : ℕ → ℕ → Prop) (G : SubcubicGraph) (L : List ℕ) : Prop :=
  ∃ ls : List (List (Fin G.size)), (ls.map List.length).Perm L ∧ (∀ l ∈ ls, Piece E G l) ∧
    ls.flatten.Nodup

section Packs

variable {E : ℕ → ℕ → Prop}

theorem Packs.perm {L L' : List ℕ} (h : Packs E G L) (hL : L.Perm L') : Packs E G L' := by
  obtain ⟨ls, h1, h2⟩ := h
  exact ⟨ls, h1.trans hL, h2⟩

/-- Take out the piece that belongs to the first number. -/
theorem Packs.exists_cons {k : ℕ} {L : List ℕ} (h : Packs E G (k :: L)) :
    ∃ l ls, l.length = k ∧ (ls.map List.length).Perm L ∧ (∀ l' ∈ l :: ls, Piece E G l') ∧
      (l :: ls).flatten.Nodup := by
  obtain ⟨ls, perm, piece, nodup⟩ := h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr List.mem_cons_self)
  have p := List.perm_cons_erase hl
  exact ⟨l, ls.erase l, rfl, List.Perm.cons_inv ((p.map _).symm.trans perm),
    fun l' h' => piece l' (p.mem_iff.mpr h'), p.flatten.nodup_iff.mp nodup⟩

theorem Packs.tail {k : ℕ} {L : List ℕ} (h : Packs E G (k :: L)) : Packs E G L := by
  obtain ⟨l, ls, -, perm, piece, nodup⟩ := h.exists_cons
  exact ⟨ls, perm, fun l' h' => piece l' (List.mem_cons_of_mem _ h'),
    (List.nodup_append'.mp nodup).2.1⟩

/-- The last vertex of a piece can be cut off. -/
theorem Packs.split (hE : ∀ i j, E i j → i < j) {k : ℕ} {L : List ℕ}
    (h : Packs E G ((k + 1) :: L)) : Packs E G (k :: 1 :: L) := by
  obtain ⟨l, ls, hl, perm, piece, nodup⟩ := h.exists_cons
  have ne : l ≠ [] := by
    rintro rfl
    simp at hl
  refine ⟨l.dropLast :: [l.getLast ne] :: ls, ?_, ?_, ?_⟩
  · simpa [hl] using perm
  · simp only [List.mem_cons, forall_eq_or_imp] at piece ⊢
    refine ⟨fun i j hi hj hij => ?_, fun i j hi hj hij => ?_, piece.2⟩
    · rw [List.length_dropLast] at hi hj
      rw [List.getElem_dropLast, List.getElem_dropLast]
      exact piece.1 i j (by omega) (by omega) hij
    · have := hE i j hij
      simp only [List.length_singleton] at hi hj
      omega
  · rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc, List.dropLast_append_getLast]
    exact nodup

/-- The numbers of vertices of the trees. -/
def lengths (u : Forest) : List ℕ :=
  List.replicate u.d 4 ++ List.replicate u.c 3 ++ List.replicate u.b 2 ++ List.replicate u.a 1

/-- Cut pieces and drop single vertices until the numbers agree. -/
theorem Packs.mono (hE : ∀ i j, E i j → i < j) {u v : Forest} (h : Packs E G (lengths v))
    (le : Fits u v) : Packs E G (lengths u) := by
  have perm {L L' : List ℕ} (h : ∀ k, L.count k = L'.count k) : L.Perm L' :=
    List.perm_iff_count.mpr h
  rw [fits_iff] at le
  obtain ⟨n, hn⟩ : ∃ n, (v.d - u.d) + (v.d + v.c - (u.d + u.c)) +
      (v.d + v.c + v.b - (u.d + u.c + u.b)) + (v.size - u.size) = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero =>
    simp only [Forest.size] at le hn
    obtain rfl : u = v := by
      cases u
      cases v
      simp only [Forest.mk.injEq]
      dsimp only at le hn
      omega
    exact h
  | succ n ih =>
    obtain ⟨d, c, b, a⟩ := v
    simp only [Forest.size] at le hn ih
    by_cases h1 : u.d < d
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      refine ih (v := ⟨d, c + 1, b, a + 1⟩) (((h.perm (perm fun k => ?_)).split
        (k := 3) (L := lengths ⟨d, c, b, a⟩) hE).perm (perm fun k => ?_))
        (by dsimp only; omega) (by dsimp only; omega)
      all_goals simp [lengths, List.count_cons, List.count_replicate]; split_ifs <;> omega
    by_cases h2 : u.d + u.c < d + c
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      refine ih (v := ⟨d, c, b + 1, a + 1⟩) (((h.perm (perm fun k => ?_)).split
        (k := 2) (L := lengths ⟨d, c, b, a⟩) hE).perm (perm fun k => ?_))
        (by dsimp only; omega) (by dsimp only; omega)
      all_goals simp [lengths, List.count_cons, List.count_replicate]; split_ifs <;> omega
    by_cases h3 : u.d + u.c + u.b < d + c + b
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ih (v := ⟨d, c, b, a + 2⟩) (((h.perm (perm fun k => ?_)).split
        (k := 1) (L := lengths ⟨d, c, b, a⟩) hE).perm (perm fun k => ?_))
        (by dsimp only; omega) (by dsimp only; omega)
      all_goals simp [lengths, List.count_cons, List.count_replicate]; split_ifs <;> omega
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ih (v := ⟨d, c, b, a⟩) (h.perm (perm fun k => ?_) : Packs E G (1 :: _)).tail
      (by dsimp only; omega) (by dsimp only; omega)
    simp [lengths, List.count_cons, List.count_replicate]
    split_ifs <;> omega

/-- Map each piece to a piece of the same length. -/
theorem exists_map {V W : Type*} [Nonempty W] : ∀ (ls : List (List V)) (ls' : List (List W)),
    (ls'.map List.length).Perm (ls.map List.length) → ls.flatten.Nodup → ls'.flatten.Nodup →
    ∃ f : V → W, (∀ x ∈ ls.flatten, f x ∈ ls'.flatten) ∧
      (∀ x ∈ ls.flatten, ∀ y ∈ ls.flatten, f x = f y → x = y) ∧
      ∀ l ∈ ls, ∃ l' ∈ ls', ∃ h : l'.length = l.length, ∀ i (hi : i < l.length), f l[i] = l'[i]
  | [], _, _, _, _ => ⟨fun _ => Classical.arbitrary W, by simp, by simp, by simp⟩
  | l :: ls, ls', perm, nodup, nodup' => by
    classical
    obtain ⟨l', hl', len⟩ := List.mem_map.mp (perm.mem_iff.mpr List.mem_cons_self)
    have p := List.perm_cons_erase hl'
    have nodup' := p.flatten.nodup_iff.mp nodup'
    rw [List.flatten_cons, List.nodup_append'] at nodup nodup'
    have perm : ((ls'.erase l').map List.length).Perm (ls.map List.length) := by
      have := (p.map List.length).symm.trans perm
      rw [List.map_cons, List.map_cons, len] at this
      exact this.cons_inv
    obtain ⟨f, maps, inj, same⟩ := exists_map ls _ perm nodup.2.1 nodup'.2.1
    have bound {x} (hx : x ∈ l) : l.idxOf x < l'.length := len ▸ List.idxOf_lt_length_iff.mpr hx
    let g := fun x => if hx : x ∈ l then l'[l.idxOf x]'(bound hx) else f x
    have g_in {x} (hx : x ∈ l) : g x = l'[l.idxOf x]'(bound hx) := dite_eq_left hx
    have g_out {x} (hx : x ∈ ls.flatten) : g x = f x := dite_eq_right fun h => nodup.2.2 h hx
    have g_mem {x} (hx : x ∈ l) : g x ∈ l' := g_in hx ▸ List.getElem_mem _
    refine ⟨g, fun x hx => ?_, fun x hx y hy e => ?_, fun k hk => ?_⟩
    · rw [p.flatten.mem_iff, List.flatten_cons, List.mem_append]
      rw [List.flatten_cons, List.mem_append] at hx
      exact hx.imp g_mem fun h => g_out h ▸ maps x h
    · rw [List.flatten_cons, List.mem_append] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [g_in hx, g_in hy, nodup'.1.getElem_inj_iff] at e
        exact (List.idxOf_inj hx).mp e
      · exact absurd (g_out hy ▸ e ▸ g_mem hx) fun h => nodup'.2.2 h (maps y hy)
      · exact absurd (g_out hx ▸ e ▸ g_mem hy) fun h => nodup'.2.2 h (maps x hx)
      · rw [g_out hx, g_out hy] at e
        exact inj x hx y hy e
    · rcases List.mem_cons.mp hk with rfl | hk
      · refine ⟨l', hl', len, fun i hi => ?_⟩
        rw [g_in (List.getElem_mem hi)]
        simp only [nodup.1.idxOf_getElem]
      · obtain ⟨m, hm, h, eq⟩ := same k hk
        refine ⟨m, List.mem_of_mem_erase hm, h, fun i hi => ?_⟩
        rw [g_out (List.mem_flatten_of_mem hk (List.getElem_mem hi)), eq i hi]

/-- A graph that splits into pieces is part of every graph with disjoint pieces of these sizes. -/
theorem Parts.sub {H : SubcubicGraph} {ls : List (List (Fin G.size))}
    (h : Parts E G Set.univ ls) (h' : Packs E H (ls.map List.length)) : Sub G H := by
  obtain ⟨ls', perm, piece, nodup⟩ := h'
  rcases isEmpty_or_nonempty (Fin H.size) with empty | _
  · have : ls'.flatten = [] := List.eq_nil_iff_forall_not_mem.mpr fun x => (empty.false x).elim
    have eq := congrArg List.length this
    rw [List.length_flatten, perm.sum_eq, ← List.length_flatten, List.length_nil,
      List.length_eq_zero_iff] at eq
    have none (x : Fin G.size) : False := by simpa [eq] using (h.mem x).mpr trivial
    exact ⟨fun x => (none x).elim, fun x => (none x).elim, fun x => (none x).elim⟩
  obtain ⟨f, -, inj, same⟩ := exists_map ls ls' perm h.nodup nodup
  have mem (x) : x ∈ ls.flatten := (h.mem x).mpr trivial
  refine ⟨f, fun x y => inj x (mem x) y (mem y), fun x y adj => ?_⟩
  obtain ⟨l, hl, i, j, hi, hj, hij, h'⟩ := h.edge x trivial y adj
  obtain ⟨l', hl', len, eq⟩ := same l hl
  have := piece l' hl' i j (by omega) (by omega) hij
  rw [← eq i hi, ← eq j hj] at this
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm

end Packs

/-! ## The bound -/

/-- The graph is a disjoint union of pieces with at most four vertices, and u counts them. -/
def IsForest (E : ℕ → ℕ → Prop) (G : SubcubicGraph) (u : Forest) : Prop :=
  ∃ ls, Parts E G Set.univ ls ∧ (ls.map List.length).Perm (lengths u)

theorem IsForest.sub {E : ℕ → ℕ → Prop} (hE : ∀ i j, E i j → i < j) {G H : SubcubicGraph}
    {u v : Forest} (hG : IsForest E G u) (hH : IsForest E H v) (h : Fits u v) : Sub G H := by
  obtain ⟨ls, parts, perm⟩ := hG
  obtain ⟨ls', parts', perm'⟩ := hH
  have pack : Packs E H (lengths v) := ⟨ls', perm', parts'.piece, parts'.nodup⟩
  exact parts.sub ((pack.mono hE h).perm perm.symm)

theorem IsForest.size_eq {E : ℕ → ℕ → Prop} {u : Forest} (h : IsForest E G u) :
    u.size = G.size := by
  obtain ⟨ls, parts, perm⟩ := h
  have all : ls.flatten.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr ((parts.mem x).mpr trivial)
  have := List.toFinset_card_of_nodup parts.nodup
  rw [all, Finset.card_univ, Fintype.card_fin, List.length_flatten, perm.sum_eq] at this
  rw [this]
  simp [lengths, Forest.size]
  omega

theorem exists_isForest {E : ℕ → ℕ → Prop} {ls : List (List (Fin G.size))}
    (h : Parts E G Set.univ ls) (short : ∀ l ∈ ls, l.length ≤ 4) : ∃ u, IsForest E G u := by
  let L := ls.map List.length
  refine ⟨⟨L.count 4, L.count 3, L.count 2, L.count 1⟩, ls, h, List.perm_iff_count.mpr fun k => ?_⟩
  by_cases hk : k ∈ L
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    have := short l hl
    have := List.length_pos_iff.mpr (h.ne_nil l hl)
    generalize l.length = k at *
    interval_cases k <;> simp [L, lengths, List.count_replicate]
  · have none (j : ℕ) (hj : k = j) : L.count j = 0 := List.count_eq_zero.mpr (hj ▸ hk)
    rw [List.count_eq_zero.mpr hk]
    simp only [lengths, List.count_append, List.count_replicate, beq_iff_eq]
    split_ifs <;> simp_all

/-- If all graphs from time n on are forests, the sequence ends in time. -/
theorem le_limit {E : ℕ → ℕ → Prop} (hE : ∀ i j, E i j → i < j) {n m : ℕ} (hn : n ≤ 6)
    (g : ℕ → SubcubicGraph) (forest : ∀ t, n ≤ t → t < m → ∃ u, IsForest E (g t) u)
    (size : ∀ t, n ≤ t → t < m → (g t).size ≤ t)
    (bad : ∀ s t, n ≤ s → s < t → t < m → ¬ (g s).Embeds (g t)) :
    m ≤ limit := by
  have : Nonempty Forest := ⟨0, 0, 0, 0⟩
  choose! u hu using forest
  have := ends_six (m + (6 - n)) ⟨fun t => u (t - (6 - n)), fun t h1 h2 => ⟨rfl, ?_⟩,
    fun s t h1 h2 h3 h => ?_⟩
  · omega
  · have := size (t - (6 - n)) (by omega) (by omega)
    rw [(hu _ (by omega) (by omega)).size_eq]
    omega
  · exact bad _ _ (by omega) (by omega) (by omega)
      ((hu _ (by omega) (by omega)).sub hE (hu (t - (6 - n)) (by omega) (by omega)) h).embeds

/-- A sequence in which graph t has at most t vertices, starting with t = 3, ends in time. -/
theorem end_le_limit {m : ℕ} (g : ℕ → SubcubicGraph)
    (size : ∀ t, 3 ≤ t → t < m → (g t).size ≤ t)
    (bad : ∀ s t, 3 ≤ s → s < t → t < m → ¬ (g s).Embeds (g t)) : m ≤ limit := by
  by_cases hm : m ≤ 5
  · exact hm.trans ((by decide : 5 ≤ 320).trans
      ((CounterBounds.lt_finish 2 320).trans (CounterBounds.lt_finish 2 _)).le)
  have tri (t : ℕ) (h1 : 4 ≤ t) (h2 : t < m) : ¬ PathForest.triangle.Embeds (g t) := fun h =>
    bad 3 t le_rfl h1 h2 ((sub_triangle (size 3 le_rfl (by omega))).embeds_of_embeds h)
  rcases sub_star_or_line (tri 4 le_rfl (by omega)) (size 4 (by decide) (by omega)) with four | four
  · have paths (t : ℕ) (h1 : 5 ≤ t) (h2 : t < m) : ∃ ls, Parts Next (g t) Set.univ ls :=
      exists_paths (tri t (by omega) h2) fun _ _ _ _ h =>
        bad 4 t (by decide) h1 h2 (four.embeds_of_embeds h.star_embeds)
    obtain ⟨_, five⟩ := paths 5 le_rfl (by omega)
    refine le_limit (E := Next) (fun i j (h : j = i + 1) => by omega) le_rfl g
      (fun t h1 h2 => ?_) (fun t h => size t (by omega)) fun s t h => bad s t (by omega)
    obtain ⟨ls, parts⟩ := paths t (by omega) h2
    refine exists_isForest parts fun l hl => ?_
    by_contra! long
    refine bad 5 t (by decide) h1 h2
      ((sub_line five (size 5 (by decide) (by omega))).embeds_of_embeds ?_)
    have := line_embeds (l := l.take 5) (fun i j hi hj hij => ?_)
      ((List.nodup_flatten.mp parts.nodup).1 l hl |>.sublist (List.take_sublist _ _))
    · rwa [List.length_take, min_eq_left long] at this
    · rw [List.length_take] at hi hj
      rw [List.getElem_take, List.getElem_take]
      exact parts.piece l hl i j (by omega) (by omega) hij
  · refine le_limit (E := Center) (fun i j h => h.1 ▸ h.2) (n := 5) (by decide) g
      (fun t h1 h2 => ?_) (fun t h => size t (by omega)) fun s t h => bad s t (by omega)
    obtain ⟨ls, parts⟩ := exists_stars (tri t (by omega) h2) fun h =>
      bad 4 t (by decide) h1 h2 (four.embeds_of_embeds h)
    refine exists_isForest parts fun l hl => ?_
    by_contra! long
    have nodup := (List.nodup_flatten.mp parts.nodup).1 l hl
    let f : Fin 4 → Fin (g t).size := fun i => l[i.val + 1]
    have sub : Set.range f ⊆ (g t).graph.neighborSet l[0] := by
      rintro _ ⟨i, rfl⟩
      exact parts.piece l hl 0 (i.val + 1) (by omega) (by omega) ⟨rfl, by omega⟩
    have card := (Set.ncard_le_ncard sub).trans ((g t).subcubic _)
    rw [Set.ncard_range_of_injective fun i j h => Fin.ext (by
      have := (nodup.getElem_inj_iff).mp h
      omega)] at card
    simp at card

end Googology.SubcubicForests
