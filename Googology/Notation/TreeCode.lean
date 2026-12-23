import Googology.Notation.EdgeCut
import Googology.Notation.Kruskal
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Atoms.Finite

/-!
# Coding labelled rooted trees as subcubic graphs

Trees may branch arbitrarily, but a vertex of a subcubic graph has at most three neighbours. So a
node x of a tree becomes a ring of vertices p, u, a, v, q, followed by one vertex c y for every
child y of x, and back to p. The edges of the rings are given by a rotation σ. A matching μ adds
the remaining edges.

* The chord u–v is what makes a node recognizable. The rest of the ring is divided into the side
  {a} and the side containing p, q and all the vertices c y.
* The edge c y–p y connects the ring of the parent of y with the ring of y.
* The label of x is a chain of two rings, of lengths t and K − t, attached to a.

An embedding of codes gives an embedding of trees, and the proof only uses that cuts do not grow
under preimages. The ends of a chord go to the ends of a chord, which gives a map from nodes to
nodes. The side {a} goes to a side {a}, because the other side of a chord has at least two vertices
on the ring. So the label of x goes to the label of the image of x. Both have K vertices, and a
label can be cut along one edge into t and K − t vertices in only one way, so the labels agree.

The rings of a subtree form a set with one leaving edge, namely the edge c y–p y at its root y. The
preimage also has at most one leaving edge. If it does not contain the root of the first tree, then
it consists of the rings of a subtree, or it is empty. This is enough to show that the map between
nodes preserves lowest common ancestors. To keep the root out of the preimage we add a new root
with a label of its own.
-/

namespace Googology.TreeCode

open EdgeCut

/-- A finite rooted tree, ordered by ancestry, with a number at each node that will be the length
of the first label ring. -/
structure Plan (K : ℕ) where
  Node : Type
  [order : SemilatticeInf Node]
  [root : OrderBot Node]
  [finite : Finite Node]
  linear : ∀ x y z : Node, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x
  rank : Node → ℕ
  rank_injective : rank.Injective
  ring : Node → ℕ
  three_le : ∀ x, 3 ≤ ring x
  add_three_le : ∀ x, ring x + 3 ≤ K

attribute [instance] Plan.order Plan.root Plan.finite

/-- The vertices of the code. The vertex c x lies on the ring of the parent of x. For the root it
is a pendant vertex. -/
inductive Vertex (N : Type) (K : ℕ)
  | p (x : N) | u (x : N) | a (x : N) | v (x : N) | q (x : N) | c (x : N) | g (x : N) (i : Fin K)

variable {K : ℕ}

namespace Plan

variable (T : Plan K)

theorem exists_parent {x : T.Node} (hx : x ≠ ⊥) : ∃ y, y ⋖ x := by
  obtain ⟨y, -, hy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr hx)
  exact ⟨y, hy⟩

open Classical in
/-- The parent of a node. The root is its own parent. -/
noncomputable def parent (x : T.Node) : T.Node :=
  if hx : x = ⊥ then ⊥ else (T.exists_parent hx).choose

variable {T}

theorem parent_covBy {x : T.Node} (hx : x ≠ ⊥) : T.parent x ⋖ x := by
  rw [parent, dite_eq_right hx]
  exact (T.exists_parent hx).choose_spec

theorem le_parent {x y : T.Node} (h : y < x) : y ≤ T.parent x := by
  have cov := parent_covBy (ne_bot_of_gt h)
  rcases T.linear y (T.parent x) x h.le cov.le with h' | h'
  · exact h'
  · exact (eq_of_le_of_not_lt h' fun h'' => cov.2 h'' h).ge

open Classical in
/-- The member of S with the smallest rank, if there is one. -/
noncomputable def least (S : Set T.Node) : Option T.Node :=
  if h : S.Nonempty then some (Function.argminOn T.rank S h) else none

theorem least_eq_none {S : Set T.Node} (h : least S = none) (x : T.Node) : x ∉ S := by
  unfold least at h
  split_ifs at h with hS
  exact fun hx => hS ⟨x, hx⟩

theorem least_eq_some {S : Set T.Node} {x : T.Node} (h : least S = some x) :
    x ∈ S ∧ ∀ y ∈ S, T.rank x ≤ T.rank y := by
  unfold least at h
  split_ifs at h with hS
  obtain rfl := Option.some.inj h
  exact ⟨Function.argminOn_mem .., fun y hy => Function.argminOn_le _ _ hy⟩

variable (T) in
/-- The children of x of rank at least r. -/
def later (x : T.Node) (r : ℕ) : Set T.Node := {y | y ≠ ⊥ ∧ T.parent y = x ∧ r ≤ T.rank y}

variable (T) in
/-- The ring of x continues at its first child of rank at least r, or closes at p x. -/
noncomputable def step (x : T.Node) (r : ℕ) : Vertex T.Node K :=
  match least (T.later x r) with
  | some y => .c y
  | none => .p x

theorem step_eq (x : T.Node) (r : ℕ) :
    (T.step x r = .p x ∧ T.later x r = ∅) ∨
      ∃ y ∈ T.later x r, T.step x r = .c y ∧ ∀ z ∈ T.later x r, T.rank y ≤ T.rank z := by
  unfold step
  cases h : least (T.later x r) with
  | none => exact .inl ⟨rfl, Set.eq_empty_of_forall_notMem (least_eq_none h)⟩
  | some y => exact .inr ⟨y, (least_eq_some h).1, rfl, (least_eq_some h).2⟩

/-- Two starting ranks with the same continuation have no child between them. -/
theorem le_rank_of_step_eq {x x' : T.Node} {r s : ℕ} (h : T.step x r = T.step x' s) :
    x = x' ∧ ∀ y ∈ T.later x r, s ≤ T.rank y := by
  rcases step_eq x r with ⟨hp, empty⟩ | ⟨y, hy, hc, least⟩ <;>
    rcases step_eq x' s with ⟨hp', -⟩ | ⟨y', hy', hc', -⟩
  · exact ⟨Vertex.p.inj (hp.symm.trans (h.trans hp')), by simp [empty]⟩
  · exact absurd (hp.symm.trans (h.trans hc')) (by simp)
  · exact absurd (hc.symm.trans (h.trans hp')) (by simp)
  · obtain rfl := Vertex.c.inj (hc.symm.trans (h.trans hc'))
    exact ⟨hy.2.1.symm.trans hy'.2.1, fun z hz => hy'.2.2.trans (least z hz)⟩

theorem one_lt (x : T.Node) : 1 < K := by have := T.add_three_le x; omega

theorem ring_lt (x : T.Node) : T.ring x < K := by have := T.add_three_le x; omega

/-- The successor of position i on its label ring. -/
def turn (T : Plan K) (x : T.Node) (i : Fin K) : Fin K :=
  if h : i.val + 1 = T.ring x then ⟨0, by have := one_lt x; omega⟩
  else if h' : i.val + 1 = K then ⟨T.ring x, ring_lt x⟩ else ⟨i.val + 1, by omega⟩

open Classical in
/-- The rotation of all rings. -/
noncomputable def σ (T : Plan K) : Vertex T.Node K → Vertex T.Node K
  | .p x => .u x
  | .u x => .a x
  | .a x => .v x
  | .v x => .q x
  | .q x => T.step x 0
  | .c x => if x = ⊥ then .c x else T.step (T.parent x) (T.rank x + 1)
  | .g x i => .g x (T.turn x i)

/-- The matching. -/
def μ (T : Plan K) : Vertex T.Node K → Vertex T.Node K
  | .p x => .c x
  | .c x => .p x
  | .u x => .v x
  | .v x => .u x
  | .q x => .q x
  | .a x => .g x ⟨0, by have := one_lt x; omega⟩
  | .g x i =>
    if i.val = 0 then .a x
    else if i.val = 1 then .g x ⟨T.ring x, ring_lt x⟩
    else if i.val = T.ring x then .g x ⟨1, one_lt x⟩ else .g x i

theorem μ_μ (z : Vertex T.Node K) : T.μ (T.μ z) = z := by
  rcases z with x | x | x | x | x | x | ⟨x, i⟩ <;> try rfl
  have := T.three_le x
  by_cases h₀ : i.val = 0
  · simp [μ, h₀, Fin.ext_iff]
  by_cases h₁ : i.val = 1
  · simp [μ, h₁, Fin.ext_iff, show T.ring x ≠ 0 by omega, show T.ring x ≠ 1 by omega]
  by_cases h₂ : i.val = T.ring x
  · simp [μ, h₂, Fin.ext_iff, show T.ring x ≠ 0 by omega, show T.ring x ≠ 1 by omega]
  · simp [μ, h₀, h₁, h₂]

theorem turn_val (x : T.Node) (i : Fin K) : (T.turn x i).val =
    if i.val + 1 = T.ring x then 0 else if i.val + 1 = K then T.ring x else i.val + 1 := by
  unfold turn
  split_ifs <;> rfl

theorem turn_injective (x : T.Node) : (T.turn x).Injective := fun i j h => by
  have h := congrArg Fin.val h
  have := T.three_le x
  have := T.add_three_le x
  rw [turn_val, turn_val] at h
  apply Fin.ext
  split_ifs at h <;> omega

@[simp] theorem σ_p (x : T.Node) : T.σ (.p x) = .u x := rfl
@[simp] theorem σ_u (x : T.Node) : T.σ (.u x) = .a x := rfl
@[simp] theorem σ_a (x : T.Node) : T.σ (.a x) = .v x := rfl
@[simp] theorem σ_q (x : T.Node) : T.σ (.q x) = T.step x 0 := rfl
@[simp] theorem σ_g (x : T.Node) (i : Fin K) : T.σ (.g x i) = .g x (T.turn x i) := rfl

theorem σ_c {x : T.Node} (hx : x ≠ ⊥) : T.σ (.c x) = T.step (T.parent x) (T.rank x + 1) :=
  ite_eq_right hx

theorem σ_c_bot : T.σ (.c ⊥) = .c ⊥ := ite_eq_left rfl

theorem step_ne (x : T.Node) (r : ℕ) : T.step x r ≠ .c ⊥ ∧ ∀ y, T.step x r ≠ .u y ∧
    T.step x r ≠ .a y ∧ T.step x r ≠ .v y ∧ T.step x r ≠ .q y ∧ ∀ i, T.step x r ≠ .g y i := by
  rcases step_eq x r with ⟨h, -⟩ | ⟨z, hz, h, -⟩
  · simp [h]
  · simp [h, hz.1]

theorem σ_injective : T.σ.Injective := by
  have next {y z} (hz : z ≠ ⊥) (h : T.step (T.parent y) (T.rank y + 1) =
      T.step (T.parent z) (T.rank z + 1)) : ¬ T.rank y < T.rank z := fun hyz => by
    obtain ⟨hp, h⟩ := le_rank_of_step_eq h
    exact absurd (h z ⟨hz, hp.symm, hyz⟩) (by omega)
  have cc {x y : T.Node} (h : T.σ (.c x) = T.σ (.c y)) : x = y := by
    by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥
    · rw [hx, hy]
    · rw [hx, σ_c_bot, σ_c hy] at h
      exact absurd h.symm (step_ne _ _).1
    · rw [hy, σ_c_bot, σ_c hx] at h
      exact absurd h (step_ne _ _).1
    · rw [σ_c hx, σ_c hy] at h
      exact T.rank_injective (le_antisymm (not_lt.mp (next hx h.symm)) (not_lt.mp (next hy h)))
  have qc {x y : T.Node} : T.step x 0 ≠ T.σ (.c y) := fun h => by
    by_cases hy : y = ⊥
    · rw [hy, σ_c_bot] at h
      exact (step_ne _ _).1 h
    · rw [σ_c hy] at h
      obtain ⟨rfl, h⟩ := le_rank_of_step_eq h
      exact absurd (h y ⟨hy, rfl, Nat.zero_le _⟩) (by omega)
  -- The successors of q x and c x are the vertices p y and c y.
  have q (x) : ∃ y, T.step x 0 = .p y ∨ T.step x 0 = .c y := by
    rcases step_eq x 0 with ⟨h, -⟩ | ⟨z, -, h, -⟩
    · exact ⟨_, .inl h⟩
    · exact ⟨_, .inr h⟩
  have c (x : T.Node) : ∃ y, T.σ (.c x) = .p y ∨ T.σ (.c x) = .c y := by
    by_cases hx : x = ⊥
    · subst hx
      exact ⟨⊥, .inr σ_c_bot⟩
    · rw [σ_c hx]
      rcases step_eq (T.parent x) (T.rank x + 1) with ⟨h, -⟩ | ⟨z, -, h, -⟩
      · exact ⟨_, .inl h⟩
      · exact ⟨_, .inr h⟩
  intro y z h
  cases y with
  | q x =>
    obtain ⟨y, h'⟩ := q x
    cases z with
    | q y => exact congrArg _ (le_rank_of_step_eq h).1
    | c y => exact absurd h qc
    | _ => rw [σ_q] at h; rcases h' with h' | h' <;> cases h'.symm.trans h
  | c x =>
    obtain ⟨y, h'⟩ := c x
    cases z with
    | q y => exact absurd h.symm qc
    | c y => exact congrArg _ (cc h)
    | _ => rcases h' with h' | h' <;> cases h'.symm.trans h
  | g x i =>
    cases z with
    | g y j =>
      obtain ⟨rfl, h⟩ := Vertex.g.inj h
      exact congrArg _ (turn_injective _ h)
    | q y => obtain ⟨y, h' | h'⟩ := q y <;> cases h.trans h'
    | c y => obtain ⟨y, h' | h'⟩ := c y <;> cases h.trans h'
    | _ => cases h
  | _ =>
    cases z with
    | q y => obtain ⟨y, h' | h'⟩ := q y <;> cases h.trans h'
    | c y => obtain ⟨y, h' | h'⟩ := c y <;> cases h.trans h'
    | _ => first | (cases h; done) | (cases h; rfl)

/-- No ring has length two. -/
theorem σ_σ_ne {z : Vertex T.Node K} (hz : T.σ z ≠ z) : T.σ (T.σ z) ≠ z := by
  rcases z with x | x | x | x | x | x | ⟨x, i⟩ <;> try simp [σ]; done
  · exact fun h => ((step_ne x 0).2 x).2.2.1 h
  · rcases step_eq x 0 with ⟨h, -⟩ | ⟨z, hz, h, -⟩ <;> rw [show T.σ (.q x) = _ from h]
    · simp [σ]
    · rw [σ_c hz.1]
      exact ((step_ne _ _).2 _).2.2.2.1
  · have hx : x ≠ ⊥ := fun h => hz (h ▸ σ_c_bot)
    rw [σ_c hx]
    rcases step_eq (T.parent x) (T.rank x + 1) with ⟨h, -⟩ | ⟨z, hz, h, -⟩ <;> rw [h]
    · simp [σ]
    · rw [σ_c hz.1]
      rcases step_eq (T.parent z) (T.rank z + 1) with ⟨h, -⟩ | ⟨y, hy, h, -⟩ <;> rw [h]
      · simp
      · intro h
        have := hz.2.2
        have := hy.2.2
        rw [Vertex.c.inj h] at this
        omega
  · have := T.three_le x
    have := T.add_three_le x
    simp only [σ, ne_eq, Vertex.g.injEq, true_and, Fin.ext_iff, turn_val]
    split_ifs <;> omega

/-! ### The code -/

/-- The graph that codes a tree. -/
noncomputable def code (T : Plan K) : SimpleGraph (Vertex T.Node K) where
  Adj x y := x ≠ y ∧ (T.σ x = y ∨ T.σ y = x ∨ T.μ x = y)
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (h ▸ μ_μ x))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_σ {z : Vertex T.Node K} (h : T.σ z ≠ z) : T.code.Adj z (T.σ z) := ⟨h.symm, .inl rfl⟩

theorem adj_μ {z : Vertex T.Node K} (h : T.μ z ≠ z) : T.code.Adj z (T.μ z) :=
  ⟨h.symm, .inr (.inr rfl)⟩

/-- An embedding of the vertices into nodes times K + 6 positions. -/
def Vertex.position {N : Type} : Vertex N K → N × Fin (K + 6)
  | .g x i => (x, i.castAdd 6)
  | .p x => (x, Fin.natAdd K 0)
  | .u x => (x, Fin.natAdd K 1)
  | .a x => (x, Fin.natAdd K 2)
  | .v x => (x, Fin.natAdd K 3)
  | .q x => (x, Fin.natAdd K 4)
  | .c x => (x, Fin.natAdd K 5)

theorem Vertex.position_injective {N : Type} :
    (Vertex.position : Vertex N K → N × Fin (K + 6)).Injective := by
  intro y z h
  rcases y with x | x | x | x | x | x | ⟨x, i⟩ <;> rcases z with y | y | y | y | y | y | ⟨y, j⟩ <;>
    simp [position, Fin.ext_iff] at h ⊢ <;> omega

instance {N : Type} [Finite N] : Finite (Vertex N K) := .of_injective _ Vertex.position_injective

theorem card_vertex_le (N : Type) [Finite N] : Nat.card (Vertex N K) ≤ Nat.card N * (K + 6) :=
  (Nat.card_le_card_of_injective _ Vertex.position_injective).trans_eq (by simp)

theorem code_degree (z : Vertex T.Node K) : (T.code.neighborSet z).ncard ≤ 3 := by
  have sub : T.code.neighborSet z ⊆ insert (T.σ z) (insert (T.μ z) (T.σ ⁻¹' {z})) := by
    rintro y ⟨-, h | h | h⟩
    · exact .inl h.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h.symm)
  have one : (T.σ ⁻¹' {z}).ncard ≤ 1 := by
    rw [Set.ncard_le_one]
    exact fun a ha b hb => σ_injective (ha.trans (Eq.symm hb))
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
  have := Set.ncard_insert_le (T.μ z) (T.σ ⁻¹' {z})
  omega

/-! ### Cuts of size one -/

/-- A set with at most one leaving edge is a union of rings. If one edge of a ring leaves the set,
then another one enters it. -/
theorem σ_mem_iff {B : Set (Vertex T.Node K)} (hB : (cut T.code B).encard ≤ 1)
    (z : Vertex T.Node K) : T.σ z ∈ B ↔ z ∈ B := by
  by_contra h
  have closed : ¬ (T.σ ⁻¹' B ⊆ B ∧ B ⊆ T.σ ⁻¹' B) := fun h' => h ⟨@h'.1 z, @h'.2 z⟩
  have card : (T.σ ⁻¹' B).ncard = B.ncard :=
    Set.ncard_preimage_of_injective_subset_range σ_injective
      (by rw [(Finite.surjective_of_injective σ_injective).range_eq]; exact Set.subset_univ _)
  obtain ⟨y, hy, hy'⟩ : ∃ y, T.σ y ∈ B ∧ y ∉ B := by
    by_contra! h'
    exact closed ⟨h', (Set.eq_of_subset_of_ncard_le (show T.σ ⁻¹' B ⊆ B from h') card.ge).ge⟩
  obtain ⟨x, hx, hx'⟩ : ∃ x, x ∈ B ∧ T.σ x ∉ B := by
    by_contra! h'
    exact closed ⟨(Set.eq_of_subset_of_ncard_le (show B ⊆ T.σ ⁻¹' B from h') card.le).ge, h'⟩
  have ne : T.σ x ≠ x := fun h => hx' (h.symm ▸ hx)
  have ne' : T.σ y ≠ y := fun h => hy' (h ▸ hy)
  have := Prod.ext_iff.mp (eq_of_cut_le_one hB (e := (x, T.σ x)) (d := (T.σ y, y))
    ⟨hx, hx', adj_σ ne⟩ ⟨hy, hy', (adj_σ ne').symm⟩)
  dsimp only at this
  exact σ_σ_ne ne (by rw [this.2, ← this.1])

/-- A union of rings that only one matching edge leaves. -/
theorem cut_le_one_of_rings {B : Set (Vertex T.Node K)} (hB : ∀ z, T.σ z ∈ B ↔ z ∈ B)
    (y : Vertex T.Node K) (hμ : ∀ z, z ∈ B → T.μ z ∉ B → z = y) : (cut T.code B).encard ≤ 1 := by
  refine cut_le_one (a := y) (b := T.μ y) fun x x' hx hx' adj => ?_
  rcases adj.2 with rfl | rfl | rfl
  · exact absurd ((hB x).mpr hx) hx'
  · exact absurd ((hB x').mp hx) hx'
  · obtain rfl := hμ x hx hx'
    exact ⟨rfl, rfl⟩

/-- The same for the complement. -/
theorem compl_cut_le_one_of_rings {B : Set (Vertex T.Node K)} (hB : ∀ z, T.σ z ∈ B ↔ z ∈ B)
    (y : Vertex T.Node K) (hμ : ∀ z, z ∈ B → T.μ z ∉ B → z = y) : (cut T.code Bᶜ).encard ≤ 1 := by
  refine cut_le_one_of_rings (fun z => not_congr (hB z)) (T.μ y) fun z hz hz' => ?_
  rw [← hμ (T.μ z) (not_not.mp hz') (by rwa [μ_μ]), μ_μ]

/-- The node whose ring contains z. The vertices of the label rings of x also belong to x. -/
noncomputable def home (T : Plan K) : Vertex T.Node K → T.Node
  | .p x | .u x | .a x | .v x | .q x | .g x _ => x
  | .c x => T.parent x

theorem home_step (x : T.Node) (r : ℕ) : T.home (T.step x r) = x := by
  rcases step_eq x r with ⟨h, -⟩ | ⟨z, hz, h, -⟩ <;> rw [h]
  · rfl
  · exact hz.2.1

theorem home_σ (z : Vertex T.Node K) : T.home (T.σ z) = T.home z := by
  rcases z with x | x | x | x | x | x | ⟨x, i⟩ <;> try rfl
  · exact home_step x 0
  · by_cases hx : x = ⊥
    · rw [hx, σ_c_bot]
    · rw [σ_c hx, home_step]
      rfl

/-- The rings of the nodes above w, with their label rings. -/
def sub (w : T.Node) : Set (Vertex T.Node K) := {z | w ≤ T.home z ∧ z ≠ .c ⊥}

theorem sub_rings (w : T.Node) (z : Vertex T.Node K) : T.σ z ∈ sub w ↔ z ∈ sub w := by
  refine and_congr (by rw [home_σ]) (not_congr ⟨fun h => ?_, ?_⟩)
  · exact σ_injective (h.trans σ_c_bot.symm)
  · rintro rfl
    exact σ_c_bot

theorem cut_sub_le (w : T.Node) : (cut T.code (sub w)).encard ≤ 1 ∧
    (cut T.code (sub w)ᶜ).encard ≤ 1 := by
  have matching (z : Vertex T.Node K) (hz : z ∈ sub w) (hz' : T.μ z ∉ sub w) : z = .p w := by
    obtain ⟨hw, hz⟩ := hz
    rcases z with x | x | x | x | x | x | ⟨x, i⟩
    · refine congrArg _ (by_contra fun hx => hz' ?_)
      have hx := lt_of_le_of_ne hw (Ne.symm hx)
      exact ⟨le_parent hx, fun h => (ne_bot_of_gt hx) (Vertex.c.inj h)⟩
    · exact (hz' ⟨hw, nofun⟩).elim
    · exact (hz' ⟨hw, nofun⟩).elim
    · exact (hz' ⟨hw, nofun⟩).elim
    · exact (hz' ⟨hw, nofun⟩).elim
    · exact (hz' ⟨le_trans hw (parent_covBy fun h => hz (congrArg _ h)).le, nofun⟩).elim
    · refine (hz' ?_).elim
      simp only [μ]
      split_ifs <;> exact ⟨hw, nofun⟩
  exact ⟨cut_le_one_of_rings (sub_rings w) _ matching,
    compl_cut_le_one_of_rings (sub_rings w) _ matching⟩

/-- The label rings of w from position r on. -/
def labels (w : T.Node) (r : ℕ) : Set (Vertex T.Node K) := {z | ∃ i : Fin K, r ≤ i ∧ z = .g w i}

theorem a_notMem_labels (x w : T.Node) (r : ℕ) : .a x ∉ labels w r := fun ⟨_, _, h⟩ => nomatch h

theorem cut_labels_le {w : T.Node} {r : ℕ} (hr : r = 0 ∨ r = T.ring w) :
    (cut T.code (labels w r)).encard ≤ 1 ∧ (cut T.code (labels w r)ᶜ).encard ≤ 1 := by
  have three := T.three_le w
  have := T.add_three_le w
  have rings (z : Vertex T.Node K) : T.σ z ∈ labels w r ↔ z ∈ labels w r := by
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨j, hj⟩ := (Finite.surjective_of_injective (turn_injective w)) i
      obtain rfl : z = .g w j := σ_injective (h.trans (congrArg (Vertex.g w) hj.symm))
      refine ⟨j, ?_, rfl⟩
      rw [← hj, turn_val] at hi
      split_ifs at hi <;> omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [turn_val]
      split_ifs <;> omega
  have matching (z : Vertex T.Node K) (hz : z ∈ labels w r) (hz' : T.μ z ∉ labels w r) :
      z = .g w ⟨r, by omega⟩ := by
    obtain ⟨i, hi, rfl⟩ := hz
    simp only [Vertex.g.injEq, true_and, Fin.ext_iff]
    by_contra hne
    refine hz' ?_
    simp only [μ]
    split_ifs
    · omega
    · exact ⟨_, by dsimp only; omega, rfl⟩
    · exact ⟨_, by dsimp only; omega, rfl⟩
    · exact ⟨_, hi, rfl⟩
  exact ⟨cut_le_one_of_rings rings _ matching, compl_cut_le_one_of_rings rings _ matching⟩

/-! ### Cuts of size two -/

/-- Apart from the ends of chords, every vertex that is matched to another one is matched by an
edge whose removal disconnects the graph. -/
theorem exists_beyond (z : Vertex T.Node K) (hz : ∀ w, z ≠ .u w ∧ z ≠ .v w) :
    ∃ D, (cut T.code D).encard ≤ 1 ∧ z ∉ D ∧ (T.μ z = z ∧ D = ∅ ∨ T.μ z ∈ D) := by
  have fixed (z) (h : T.μ z = z) :
      ∃ D, (cut T.code D).encard ≤ 1 ∧ z ∉ D ∧ (T.μ z = z ∧ D = ∅ ∨ T.μ z ∈ D) :=
    ⟨∅, by simp [cut], id, .inl ⟨h, rfl⟩⟩
  rcases z with x | x | x | x | x | x | ⟨x, i⟩
  · refine ⟨(sub x)ᶜ, (cut_sub_le x).2, not_not.mpr ⟨le_rfl, nofun⟩, .inr fun h => ?_⟩
    have hx : x ≠ ⊥ := fun h' => h.2 (congrArg _ h')
    exact (parent_covBy hx).lt.not_ge h.1
  · exact absurd rfl (hz x).1
  · refine ⟨labels x 0, (cut_labels_le (.inl rfl)).1, a_notMem_labels x x 0, .inr ?_⟩
    exact ⟨_, Nat.zero_le _, rfl⟩
  · exact absurd rfl (hz x).2
  · exact fixed _ rfl
  · refine ⟨sub x, (cut_sub_le x).1, fun h => ?_, .inr ⟨le_rfl, nofun⟩⟩
    have hx : x ≠ ⊥ := fun h' => h.2 (congrArg _ h')
    exact (parent_covBy hx).lt.not_ge h.1
  · have three := T.three_le x
    by_cases h₀ : i.val = 0
    · refine ⟨(labels x 0)ᶜ, (cut_labels_le (.inl rfl)).2, not_not.mpr ⟨i, Nat.zero_le _, rfl⟩,
        .inr ?_⟩
      rw [show T.μ (.g x i) = .a x by simp [μ, h₀]]
      exact a_notMem_labels x x 0
    by_cases h₁ : i.val = 1
    · refine ⟨labels x (T.ring x), (cut_labels_le (.inr rfl)).1, ?_, .inr ?_⟩
      · rintro ⟨j, hj, h⟩
        cases h
        omega
      · rw [show T.μ (.g x i) = .g x ⟨T.ring x, ring_lt x⟩ by simp [μ, h₁]]
        exact ⟨_, le_rfl, rfl⟩
    by_cases h₂ : i.val = T.ring x
    · refine ⟨(labels x (T.ring x))ᶜ, (cut_labels_le (.inr rfl)).2,
        not_not.mpr ⟨i, h₂.ge, rfl⟩, .inr ?_⟩
      rw [show T.μ (.g x i) = .g x ⟨1, one_lt x⟩ by simp [μ, h₂, show T.ring x ≠ 0 by omega,
        show T.ring x ≠ 1 by omega]]
      rintro ⟨j, hj, h⟩
      cases h
      dsimp only at hj
      omega
    · exact fixed _ (by simp [μ, h₀, h₁, h₂])

/-- Adding the near end of a bridge to the far side leaves the two ring edges at that end. -/
theorem cut_insert_le {z : Vertex T.Node K} {D : Set (Vertex T.Node K)}
    (hD : (cut T.code D).encard ≤ 1) (hz : z ∉ D) (h : T.μ z = z ∧ D = ∅ ∨ T.μ z ∈ D) :
    (cut T.code (insert z D)).encard ≤ 2 := by
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective σ_injective z
  refine cut_le_two (a := z) (b := T.σ z) (c := z) (d := y) fun x x' hx hx' adj => ?_
  rw [Set.mem_insert_iff, not_or] at hx'
  rcases hx with rfl | hx
  · rcases adj.2 with h' | h' | h'
    · exact .inl ⟨rfl, h'.symm⟩
    · exact .inr ⟨rfl, σ_injective (h'.trans hy.symm)⟩
    · rcases h with ⟨h, -⟩ | h
      · exact absurd (h'.symm.trans h) hx'.1
      · exact absurd (h' ▸ h) hx'.2
  · rcases h with ⟨-, rfl⟩ | h
    · exact hx.elim
    · refine absurd (Prod.ext_iff.mp (eq_of_cut_le_one hD (e := (x, x')) (d := (T.μ z, z))
        ⟨hx, hx'.2, adj⟩ ⟨h, hz, (adj_μ (z := z) fun h' => hz (by rwa [h'] at h)).symm⟩)).2 hx'.1

/-- The side of the chord at w that contains a w and the label. -/
def near (w : T.Node) : Set (Vertex T.Node K) := insert (.a w) (labels w 0)

theorem cut_near_le (w : T.Node) : (cut T.code (near w)).encard ≤ 2 :=
  cut_insert_le (cut_labels_le (.inl rfl)).1 (a_notMem_labels w w 0)
    (.inr ⟨_, Nat.zero_le _, rfl⟩)

/-- The other side of the chord at w. -/
def far (w : T.Node) : Set (Vertex T.Node K) := {z | z ∉ near w ∧ z ≠ .u w ∧ z ≠ .v w}

theorem cut_far_le (w : T.Node) : (cut T.code (far w)).encard ≤ 2 := by
  refine cut_le_two (a := .p w) (b := .u w) (c := .q w) (d := .v w) fun x y hx hy adj => ?_
  obtain ⟨hx, hu, hv⟩ := hx
  have ha : x ≠ .a w := fun h => hx (.inl h)
  by_cases hyu : y = .u w
  · subst hyu
    rcases adj.2 with h | h | h
    · exact .inl ⟨σ_injective (h.trans (σ_p w).symm), rfl⟩
    · exact absurd h.symm ha
    · exact absurd ((μ_μ x).symm.trans (congrArg T.μ h)) hv
  by_cases hyv : y = .v w
  · subst hyv
    rcases adj.2 with h | h | h
    · exact absurd (σ_injective (h.trans (σ_a w).symm)) ha
    · exact .inr ⟨h.symm, rfl⟩
    · exact absurd ((μ_μ x).symm.trans (congrArg T.μ h)) hu
  have hy : y ∈ near w := by_contra fun h => hy ⟨h, hyu, hyv⟩
  rcases hy with rfl | hy
  · rcases adj.2 with h | h | h
    · exact absurd (σ_injective (h.trans (σ_u w).symm)) hu
    · exact absurd h.symm hv
    · exact absurd (.inr ⟨_, Nat.zero_le _, (μ_μ x).symm.trans (congrArg T.μ h)⟩) hx
  · have only := eq_of_cut_le_one (cut_labels_le (w := w) (.inl rfl)).1 (e := (y, x))
      (d := (T.μ (.a w), .a w)) ⟨hy, fun h => hx (.inr h), adj.symm⟩
      ⟨⟨_, Nat.zero_le _, rfl⟩, a_notMem_labels w w 0,
        (adj_μ (z := .a w) (by simp [μ])).symm⟩
    exact absurd (Prod.ext_iff.mp only).2 ha

/-! ### Where a chord can go -/

/-- An end of a chord at w. -/
def IsChord (w : T.Node) (z : Vertex T.Node K) : Prop := z = .u w ∨ z = .v w

/-- A vertex with three neighbours, none of which can be separated from it by a set with one
leaving edge, goes to an end of a chord. -/
theorem exists_isChord {V : Type*} {G : SimpleGraph V} {f : V ↪ Vertex T.Node K}
    (hf : IsCutEmbedding G T.code f) {x y₁ y₂ y₃ : V} (h₁ : G.Adj x y₁) (h₂ : G.Adj x y₂)
    (h₃ : G.Adj x y₃) (h₁₂ : y₁ ≠ y₂) (h₁₃ : y₁ ≠ y₃) (h₂₃ : y₂ ≠ y₃)
    (close : ∀ B, (cut G B).encard ≤ 1 → x ∉ B → y₁ ∉ B ∧ y₂ ∉ B ∧ y₃ ∉ B) :
    ∃ w, IsChord w (f x) := by
  by_contra! h
  obtain ⟨D, hD, hx, hμ⟩ := exists_beyond (f x) fun w => not_or.mp (h w)
  have hy := close _ ((hf D).trans hD) hx
  have out {y} (hy : y ∉ f ⁻¹' D) (adj : G.Adj x y) : (x, y) ∈ cut G (f ⁻¹' insert (f x) D) :=
    ⟨.inl rfl, by rintro (h | h); exacts [adj.ne (f.injective h).symm, hy h], adj⟩
  have := eq_of_cut_le_two ((hf _).trans (cut_insert_le hD hx hμ)) (out hy.1 h₁) (out hy.2.1 h₂)
    (out hy.2.2 h₃)
  simp [h₁₂, h₁₃, h₂₃] at this

/-- Chords at different nodes can be separated by a set with one leaving edge. -/
theorem IsChord.node_eq {V : Type*} {G : SimpleGraph V} {f : V ↪ Vertex T.Node K}
    (hf : IsCutEmbedding G T.code f) {x y : V}
    (close : ∀ B, (cut G B).encard ≤ 1 → (x ∈ B ↔ y ∈ B)) {w w' : T.Node}
    (hx : IsChord w (f x)) (hy : IsChord w' (f y)) : w = w' := by
  have mem {z z'} {v : Vertex T.Node K} (hv : IsChord z v) : v ∈ sub z' ↔ z' ≤ z := by
    rcases hv with rfl | rfl <;> exact ⟨fun h => h.1, fun h => ⟨h, nofun⟩⟩
  have key (z) : z ≤ w ↔ z ≤ w' := by
    rw [← mem hx, ← mem hy]
    exact close _ ((hf _).trans (cut_sub_le z).1)
  exact le_antisymm ((key w).mp le_rfl) ((key w').mpr le_rfl)

/-! ### Embeddings of codes -/

section Embedding

variable {S : Plan K} {f : Vertex S.Node K ↪ Vertex T.Node K}

/-- A set with one leaving edge contains all of the ring of x or nothing of it. -/
theorem ring_mem {B : Set (Vertex S.Node K)} (hB : (cut S.code B).encard ≤ 1) (x : S.Node) :
    (.p x ∈ B ↔ .u x ∈ B) ∧ (.a x ∈ B ↔ .u x ∈ B) ∧ (.v x ∈ B ↔ .u x ∈ B) ∧
      (.q x ∈ B ↔ .u x ∈ B) :=
  have hu := σ_mem_iff hB (.u x)
  have ha := (σ_mem_iff hB (.a x)).trans hu
  ⟨(σ_mem_iff hB (.p x)).symm, hu, ha, (σ_mem_iff hB (.v x)).trans ha⟩

theorem c_mem {B : Set (Vertex S.Node K)} (hB : (cut S.code B).encard ≤ 1) {x : S.Node}
    (hx : x ≠ ⊥) : .c x ∈ B ↔ .u (S.parent x) ∈ B := by
  have wf : WellFounded fun y z : S.Node => S.rank z < S.rank y :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ h h' => h'.trans h⟩
      ⟨fun _ => lt_irrefl _⟩
  induction x using wf.induction with
  | _ x ih =>
    rw [← σ_mem_iff hB, σ_c hx]
    rcases step_eq (S.parent x) (S.rank x + 1) with ⟨h, -⟩ | ⟨y, hy, h, -⟩ <;> rw [h]
    · exact (ring_mem hB _).1
    · exact (ih y hy.2.2 hy.1).trans (by rw [hy.2.1])

theorem exists_node (hf : IsCutEmbedding S.code T.code f) (x : S.Node) :
    ∃ w, IsChord w (f (.u x)) ∧ IsChord w (f (.v x)) := by
  have close (B) (hB : (cut S.code B).encard ≤ 1) := ring_mem hB x
  obtain ⟨w, hw⟩ := exists_isChord hf (x := .u x) (y₁ := .p x) (y₂ := .a x) (y₃ := .v x)
    ⟨nofun, .inr (.inl rfl)⟩ ⟨nofun, .inl rfl⟩ ⟨nofun, .inr (.inr rfl)⟩ nofun nofun nofun
    fun B hB hx => by simp [close B hB, hx]
  obtain ⟨w', hw'⟩ := exists_isChord hf (x := .v x) (y₁ := .q x) (y₂ := .a x) (y₃ := .u x)
    ⟨nofun, .inl rfl⟩ ⟨nofun, .inr (.inl rfl)⟩ ⟨nofun, .inr (.inr rfl)⟩ nofun nofun nofun
    fun B hB hx => by simpa [close B hB] using hx
  obtain rfl := hw.node_eq hf (fun B hB => (close B hB).2.2.1.symm) hw'
  exact ⟨w, hw, hw'⟩

/-- The two label rings of x are connected. -/
theorem label_mem {B : Set (Vertex S.Node K)} {x : S.Node}
    (h₀ : .g x ⟨0, by have := one_lt x; omega⟩ ∈ B)
    (h : ∀ i j, S.code.Adj (.g x i) (.g x j) → .g x i ∈ B → .g x j ∈ B) (i : Fin K) :
    .g x i ∈ B := by
  have three := S.three_le x
  obtain ⟨j, hj⟩ := i
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · exact h₀
    by_cases hr : j + 1 = S.ring x
    · refine h _ _ ⟨?_, .inr (.inr ?_)⟩ (ih 1 (by omega) (by omega))
      · simp; omega
      · simp [μ, hr]
    · refine h ⟨j, by omega⟩ _ ⟨by simp, .inl ?_⟩ (ih j (by omega) (by omega))
      simp only [σ_g, Vertex.g.injEq, true_and, Fin.ext_iff, turn_val, hr, ite_false]
      split_ifs <;> omega

/-- The side {a} of a chord goes to a side {a}, and the label rings go to label rings. -/
theorem label_image (hf : IsCutEmbedding S.code T.code f) {x : S.Node} {w : T.Node}
    (hu : IsChord w (f (.u x))) (hv : IsChord w (f (.v x))) :
    f (.a x) = .a w ∧ ∀ i, ∃ j, f (.g x i) = .g w j := by
  have hlab := (hf _).trans (cut_labels_le (w := w) (.inl rfl)).1
  have hu' : .u x ∉ f ⁻¹' labels w 0 := by
    rintro ⟨i, -, h⟩
    rcases hu with h' | h' <;> cases h'.symm.trans h
  have ring := ring_mem hlab x
  -- The two ends of the chord at w are in use.
  have used {z} (hz : z ≠ .u x) (hz' : z ≠ .v x) : ¬ IsChord w (f z) := by
    intro h
    have h₁ := f.injective.ne hz
    have h₂ := f.injective.ne hz'
    have h₃ := f.injective.ne (show Vertex.u x ≠ .v x by nofun)
    rcases h with h | h <;> rcases hu with h' | h' <;> rcases hv with h'' | h'' <;> simp_all
  have unear : .u x ∉ f ⁻¹' near w := by
    rintro (h | h)
    · rcases hu with h' | h' <;> cases h'.symm.trans h
    · exact hu' h
  have vnear : .v x ∉ f ⁻¹' near w := by
    rintro (h | h)
    · rcases hv with h' | h' <;> cases h'.symm.trans h
    · exact hu' (ring.2.2.1.mp h)
  have side {z} (hz : z ≠ .u x) (hz' : z ≠ .v x) (h : f z ∉ near w) : z ∈ f ⁻¹' far w :=
    ⟨h, not_or.mp (used hz hz')⟩
  have cutfar := (hf _).trans (cut_far_le w)
  have ufar : .u x ∉ f ⁻¹' far w := fun h => not_or.mpr h.2 hu
  have vfar : .v x ∉ f ⁻¹' far w := fun h => not_or.mpr h.2 hv
  have au : S.code.Adj (.a x) (.u x) := ⟨nofun, .inr (.inl rfl)⟩
  have av : S.code.Adj (.a x) (.v x) := ⟨nofun, .inl rfl⟩
  have anear : .a x ∈ f ⁻¹' near w := by
    by_contra ha
    have ha := side (z := .a x) nofun nofun ha
    have one {z z'} (hz : z ∈ f ⁻¹' far w) (hz' : z' ∉ f ⁻¹' far w) (adj : S.code.Adj z z') :=
      eq_of_cut_le_two cutfar (e₁ := (.a x, .u x)) (e₂ := (.a x, .v x)) (e₃ := (z, z'))
        ⟨ha, ufar, au⟩ ⟨ha, vfar, av⟩ ⟨hz, hz', adj⟩
    have hp : f (.p x) = .a w := by
      by_contra h
      refine absurd (one (z := .p x) (side nofun nofun fun h' => ?_) ufar ⟨nofun, .inl rfl⟩)
        (by simp)
      exact hu' (ring.1.mp (h'.resolve_left h))
    have hq : f (.q x) = .a w := by
      by_contra h
      refine absurd (one (z := .q x) (side nofun nofun fun h' => ?_) vfar
        ⟨nofun, .inr (.inl rfl)⟩) (by simp)
      exact hu' (ring.2.2.2.mp (h'.resolve_left h))
    exact absurd (f.injective (hp.trans hq.symm)) (by simp)
  have ha : f (.a x) = .a w := anear.resolve_right fun h => hu' (ring.2.1.mp h)
  -- No other edge leaves the preimage of this side.
  have stay {z z'} (hz : z ∈ f ⁻¹' near w) (hu : z' ≠ .u x) (hv : z' ≠ .v x)
      (adj : S.code.Adj z z') : z' ∈ f ⁻¹' near w := by
    by_contra hz'
    have := eq_of_cut_le_two ((hf _).trans (cut_near_le w)) (e₁ := (.a x, .u x))
      (e₂ := (.a x, .v x)) (e₃ := (z, z')) ⟨anear, unear, au⟩ ⟨anear, vnear, av⟩ ⟨hz, hz', adj⟩
    simp [hu.symm, hv.symm] at this
  have all := label_mem (stay anear nofun nofun ⟨nofun, .inr (.inr rfl)⟩)
    fun i j adj hi => stay hi nofun nofun adj
  refine ⟨ha, fun i => ?_⟩
  obtain h | ⟨j, -, h⟩ := all i
  · exact absurd (f.injective (h.trans ha.symm)) (by simp)
  · exact ⟨j, h⟩

theorem card_filter_le (m : ℕ) : (Finset.univ.filter fun i : Fin K => m ≤ i.val).card = K - m := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
    fun i => i.val < m
  simp only [not_lt, Finset.card_fin, Fin.card_filter_val_lt] at this
  omega

/-- Embeddings of codes preserve the length of the first label ring. -/
theorem ring_image (hf : IsCutEmbedding S.code T.code f) {x : S.Node} {w : T.Node}
    (hu : IsChord w (f (.u x))) (hv : IsChord w (f (.v x))) : T.ring w = S.ring x := by
  obtain ⟨ha, hg⟩ := label_image hf hu hv
  choose e he using hg
  have inj : e.Injective := fun i j h => (Vertex.g.inj (f.injective (by rw [he, he, h]))).2
  have three := S.three_le x
  have three' := T.three_le w
  have := S.add_three_le x
  have := T.add_three_le w
  let B := f ⁻¹' labels w (T.ring w)
  have hB : (cut S.code B).encard ≤ 1 := (hf _).trans (cut_labels_le (.inr rfl)).1
  have mem (i) : .g x i ∈ B ↔ T.ring w ≤ e i := by
    change f (.g x i) ∈ labels w (T.ring w) ↔ _
    rw [he]
    exact ⟨fun ⟨j, hj, h⟩ => (Vertex.g.inj h).2 ▸ hj, fun h => ⟨_, h, rfl⟩⟩
  -- The second label ring at w has K − ring w vertices, and so has its preimage.
  have card : (Finset.univ.filter fun i => T.ring w ≤ (e i).val).card = K - T.ring w := by
    rw [← card_filter_le (T.ring w), ← Finset.card_image_of_injective _ inj]
    congr 1
    ext j
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective inj j
    simp [inj.eq_iff]
  -- Membership in the preimage is constant on both label rings of x.
  have const (i : Fin K) : .g x i ∈ B ↔
      .g x (if i.val < S.ring x then ⟨0, by omega⟩ else ⟨S.ring x, ring_lt x⟩) ∈ B := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => rw [ite_eq_left (by simp; omega)]
    | succ i ih =>
      by_cases h : i + 1 = S.ring x
      · simp [h]
      · have step : S.σ (.g x ⟨i, by omega⟩) = .g x ⟨i + 1, hi⟩ := by
          simp only [σ_g, Vertex.g.injEq, true_and, Fin.ext_iff, turn_val, h, ite_false]
          split_ifs <;> omega
        rw [← step, σ_mem_iff hB, ih]
        have : i < S.ring x ↔ i + 1 < S.ring x := by omega
        simp only [this]
  have ha' : .a x ∉ B := fun ⟨j, _, h⟩ => nomatch ha.symm.trans h
  by_cases h₀ : .g x ⟨0, by omega⟩ ∈ B
  · by_cases h₁ : .g x ⟨S.ring x, ring_lt x⟩ ∈ B
    · have : (Finset.univ.filter fun i => T.ring w ≤ (e i).val) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => (mem i).mp ((const i).mpr (by split_ifs <;> assumption))
      rw [this, Finset.card_fin] at card
      omega
    · -- Both connections of the first ring would leave the preimage.
      have h₂ : .g x ⟨1, one_lt x⟩ ∈ B := by
        rw [const, ite_eq_left (by simp; omega)]
        exact h₀
      have := eq_of_cut_le_one hB (e := (.g x ⟨0, by omega⟩, .a x))
        (d := (.g x ⟨1, one_lt x⟩, .g x ⟨S.ring x, ring_lt x⟩))
        ⟨h₀, ha', nofun, .inr (.inr (by simp [μ]))⟩
        ⟨h₂, h₁, by simp; omega, .inr (.inr (by simp [μ]))⟩
      simp at this
  · have iff (i) : T.ring w ≤ (e i).val ↔
        S.ring x ≤ i.val ∧ .g x ⟨S.ring x, ring_lt x⟩ ∈ B := by
      rw [← mem, const]
      by_cases hi : i.val < S.ring x
      · simp [hi, h₀]
      · simp [hi, not_lt.mp hi]
    by_cases h₁ : .g x ⟨S.ring x, ring_lt x⟩ ∈ B
    · rw [Finset.filter_congr fun i _ => (iff i).trans (and_iff_left h₁), card_filter_le] at card
      omega
    · rw [Finset.filter_false_of_mem fun i _ h => h₁ ((iff i).mp h).2, Finset.card_empty] at card
      omega

theorem exists_step {P : S.Node → Prop} {x y : S.Node} (hyx : y ≤ x) (hx : P x) (hy : ¬ P y) :
    ∃ z, y < z ∧ z ≤ x ∧ P z ∧ ¬ P (S.parent z) := by
  obtain ⟨z, ⟨hz, hzx, hyz⟩, least⟩ :=
    (Set.toFinite {z | P z ∧ z ≤ x ∧ y ≤ z}).exists_minimal ⟨x, hx, le_rfl, hyx⟩
  have hyz : y < z := lt_of_le_of_ne hyz fun h => hy (h ▸ hz)
  have cov := parent_covBy (ne_bot_of_gt hyz)
  exact ⟨z, hyz, hzx, hz, fun h =>
    cov.lt.not_ge (least ⟨h, cov.le.trans hzx, le_parent hyz⟩ cov.le)⟩

/-- An embedding of codes gives an embedding of trees, if the label of the root is unique. -/
theorem exists_map (h : CutEmbeds S.code T.code) (root : S.ring ⊥ = T.ring ⊥)
    (unique : ∀ w, T.ring w = T.ring ⊥ → w = ⊥) :
    ∃ φ : S.Node → T.Node, φ.Injective ∧ (∀ x, T.ring (φ x) = S.ring x) ∧
      ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y := by
  obtain ⟨f, hf⟩ := h
  choose φ hu hv using exists_node hf
  have label (x) : T.ring (φ x) = S.ring x := ring_image hf (hu x) (hv x)
  have bot : φ ⊥ = ⊥ := unique _ ((label ⊥).trans root)
  have mem (w x) : .u x ∈ f ⁻¹' sub w ↔ w ≤ φ x := by
    change f _ ∈ sub w ↔ _
    rcases hu x with h | h <;> rw [h] <;> exact ⟨fun h => h.1, fun h => ⟨h, nofun⟩⟩
  have cut_le (w : T.Node) := (hf (sub w)).trans (cut_sub_le w).1
  -- The edge from the ring of y to the ring of its parent.
  have p_mem (w y) : .p y ∈ f ⁻¹' sub w ↔ w ≤ φ y := (ring_mem (cut_le w) y).1.trans (mem w y)
  have c_mem (w) {y} (hy : y ≠ ⊥) : .c y ∈ f ⁻¹' sub w ↔ w ≤ φ (S.parent y) :=
    (c_mem (cut_le w) hy).trans (mem w _)
  have enter {w y} (hy : y ≠ ⊥) (h : w ≤ φ y) (h' : ¬ w ≤ φ (S.parent y)) :
      (.p y, .c y) ∈ cut S.code (f ⁻¹' sub w) :=
    ⟨(p_mem w y).mpr h, (not_congr (c_mem w hy)).mpr h', nofun, .inr (.inr rfl)⟩
  have leave {w y} (hy : y ≠ ⊥) (h : ¬ w ≤ φ y) (h' : w ≤ φ (S.parent y)) :
      (.c y, .p y) ∈ cut S.code (f ⁻¹' sub w) :=
    ⟨(c_mem w hy).mpr h', (not_congr (p_mem w y)).mpr h, nofun, .inr (.inr rfl)⟩
  have mono {x y} (hxy : x ≤ y) : φ x ≤ φ y := by
    by_contra hy
    have hx : ¬ φ x ≤ φ ⊥ := fun h => hy (h.trans (bot ▸ bot_le))
    obtain ⟨z, hz, -, h₁, h₂⟩ := exists_step (P := fun y => φ x ≤ φ y) bot_le le_rfl hx
    obtain ⟨z', hz', -, h₃, h₄⟩ :=
      exists_step (P := fun y => ¬ φ x ≤ φ y) hxy hy (not_not.mpr le_rfl)
    have := eq_of_cut_le_one (cut_le (φ x)) (enter (ne_bot_of_gt hz) h₁ h₂)
      (leave (ne_bot_of_gt hz') h₃ (not_not.mp h₄))
    cases this
  refine ⟨φ, fun x y h => ?_, label, fun x y => le_antisymm
    (le_inf (mono inf_le_left) (mono inf_le_right)) ?_⟩
  · have h₁ := hu x
    have h₂ := hv x
    have h₃ := hu y
    rw [h] at h₁ h₂
    have hne := f.injective.ne (show Vertex.u x ≠ .v x by nofun)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
      first
      | exact absurd (h₁.trans h₂.symm) hne
      | exact Vertex.u.inj (f.injective (h₁.trans h₃.symm))
      | cases f.injective (h₂.trans h₃.symm)
  · by_contra h
    obtain ⟨z, hz, hzx, h₁, h₂⟩ :=
      exists_step (P := fun z => φ x ⊓ φ y ≤ φ z) inf_le_left inf_le_left h
    obtain ⟨z', hz', hzy, h₃, h₄⟩ :=
      exists_step (P := fun z => φ x ⊓ φ y ≤ φ z) inf_le_right inf_le_right h
    have := eq_of_cut_le_one (cut_le (φ x ⊓ φ y)) (enter (ne_bot_of_gt hz) h₁ h₂)
      (enter (ne_bot_of_gt hz') h₃ h₄)
    obtain rfl := Vertex.p.inj (Prod.ext_iff.mp this).1
    exact hz.not_ge (le_inf hzx hzy)

/-- Codes are connected. -/
theorem linked_code : Linked S.code := by
  intro B empty
  have hB : (cut S.code B).encard ≤ 1 := by simp [empty]
  have closed {z z'} (adj : S.code.Adj z z') : z ∈ B ↔ z' ∈ B :=
    ⟨fun h => by_contra fun h' => empty.le (show (z, z') ∈ cut S.code B from ⟨h, h', adj⟩),
      fun h => by_contra fun h' => empty.le (show (z', z) ∈ cut S.code B from ⟨h, h', adj.symm⟩)⟩
  have edge (x) : .p x ∈ B ↔ .c x ∈ B := closed ⟨nofun, .inr (.inr rfl)⟩
  have ring (x) : .u x ∈ B ↔ .u ⊥ ∈ B := by
    have parent {y} (hy : y ≠ ⊥) : .u y ∈ B ↔ .u (S.parent y) ∈ B :=
      (ring_mem hB y).1.symm.trans ((edge y).trans (c_mem hB hy))
    constructor <;> refine fun h => by_contra fun h' => ?_
    · obtain ⟨z, hz, -, h₁, h₂⟩ := exists_step (P := fun x => .u x ∈ B) bot_le h h'
      exact h₂ ((parent (ne_bot_of_gt hz)).mp h₁)
    · obtain ⟨z, hz, -, h₁, h₂⟩ := exists_step (P := fun x => .u x ∉ B) bot_le h' (not_not.mpr h)
      exact h₂ fun h => h₁ ((parent (ne_bot_of_gt hz)).mpr h)
  have all (z) : z ∈ B ↔ .u ⊥ ∈ B := by
    rcases z with x | x | x | x | x | x | ⟨x, i⟩
    · exact (ring_mem hB x).1.trans (ring x)
    · exact ring x
    · exact (ring_mem hB x).2.1.trans (ring x)
    · exact (ring_mem hB x).2.2.1.trans (ring x)
    · exact (ring_mem hB x).2.2.2.trans (ring x)
    · exact (edge x).symm.trans ((ring_mem hB x).1.trans (ring x))
    · have start : .a x ∈ B ↔ .g x ⟨0, by have := one_lt x; omega⟩ ∈ B :=
        closed ⟨nofun, .inr (.inr rfl)⟩
      rw [← ring x, ← (ring_mem hB x).2.1, start]
      exact ⟨fun h => by_contra fun h' =>
        label_mem (B := Bᶜ) h' (fun i j adj => (not_congr (closed adj)).mp) i h,
        fun h => label_mem h (fun i j adj => (closed adj).mp) i⟩
  by_cases h : .u ⊥ ∈ B
  · exact .inr (Set.eq_univ_of_forall fun z => (all z).mpr h)
  · exact .inl (Set.eq_empty_of_forall_notMem fun z hz => h ((all z).mp hz))

end Embedding

end Plan

/-! ### Labelled trees -/

/-- A labelled tree with a new root below the old one. The label ring of the new root has length 3,
and label i gives length i + 4. -/
noncomputable def plan {k : ℕ} (T : LabelledTree k) : Plan (k + 6) where
  Node := WithBot (Kruskal.Vertex T)
  finite := inferInstanceAs (Finite (Option (Fin T.size)))
  linear x y z hx hy := by
    cases x with
    | bot => exact .inl bot_le
    | coe x =>
    cases y with
    | bot => exact .inr bot_le
    | coe y =>
    cases z with
    | bot => exact absurd hx (WithBot.not_coe_le_bot _)
    | coe z =>
      have hx : x ≤ z := WithBot.coe_le_coe.mp hx
      have hy : y ≤ z := WithBot.coe_le_coe.mp hy
      have h : x ≤ y ∨ y ≤ x := T.ancestors_linear x y z hx hy
      exact h.imp WithBot.coe_le_coe.mpr WithBot.coe_le_coe.mpr
  rank := WithBot.recBotCoe 0 fun x : Fin T.size => x.val + 1
  rank_injective x y h := by
    cases x <;> cases y
    · rfl
    · exact absurd h (Nat.succ_ne_zero _).symm
    · exact absurd h (Nat.succ_ne_zero _)
    · exact congrArg _ (Fin.ext (Nat.succ.inj h))
  ring := WithBot.recBotCoe 3 fun x => (T.label x).val + 4
  three_le x := by
    cases x
    · exact le_rfl
    · exact Nat.le_add_left 3 (_ + 1)
  add_three_le x := by
    cases x with
    | bot => exact Nat.le_add_left 6 k
    | coe x =>
      have := (T.label x).isLt
      change (T.label x).val + 4 + 3 ≤ k + 6
      omega

theorem card_node {k : ℕ} (T : LabelledTree k) : Nat.card (plan T).Node = T.size + 1 :=
  (Nat.card_congr (Equiv.refl _ : (plan T).Node ≃ Option (Fin T.size))).trans
    (show Nat.card (Option (Fin T.size)) = _ by simp)

/-- An embedding of the codes of two labelled trees gives an embedding of the trees. -/
theorem embeds_of_cutEmbeds {k : ℕ} {S T : LabelledTree k}
    (h : CutEmbeds (plan S).code (plan T).code) : S.Embeds T := by
  obtain ⟨φ, inj, label, meet⟩ := Plan.exists_map h rfl fun w (hw : (plan T).ring w = 3) => by
    change WithBot (Kruskal.Vertex T) at w
    cases w with
    | bot => rfl
    | coe w => exact absurd hw (Nat.ne_of_gt (Nat.lt_add_left _ (by decide : 3 < 4)))
  change WithBot (Kruskal.Vertex S) → WithBot (Kruskal.Vertex T) at φ
  have some (x : Kruskal.Vertex S) : ∃ y : Kruskal.Vertex T, φ x = y := by
    have := label (x : WithBot (Kruskal.Vertex S))
    cases h : φ x with
    | bot =>
      rw [h] at this
      exact absurd this (Nat.ne_of_lt (Nat.lt_add_left _ (by decide : 3 < 4)))
    | coe y => exact ⟨y, rfl⟩
  choose g hg using some
  have g_inj : g.Injective := fun x y h => WithBot.coe_injective (inj (by rw [hg, hg, h]))
  have g_label (x : Kruskal.Vertex S) : T.label (g x) = S.label x := by
    have := label (x : WithBot (Kruskal.Vertex S))
    rw [hg] at this
    exact Fin.ext (Nat.add_right_cancel this)
  have g_meet (x y : Kruskal.Vertex S) : g (x ⊓ y) = g x ⊓ g y := by
    have := meet (x : WithBot (Kruskal.Vertex S)) (y : WithBot (Kruskal.Vertex S))
    rw [hg, hg] at this
    exact WithBot.coe_injective ((hg _).symm.trans this)
  exact ⟨⟨g, g_inj⟩, g_label, g_meet⟩

theorem card_le {k : ℕ} (T : LabelledTree k) :
    Nat.card (Vertex (plan T).Node (k + 6)) ≤ (T.size + 1) * (k + 12) :=
  (Plan.card_vertex_le _).trans_eq (by rw [card_node])

theorem le_card {k : ℕ} (T : LabelledTree k) : 12 ≤ Nat.card (Vertex (plan T).Node (k + 6)) := by
  have := Nat.card_le_card_of_injective
    (fun z : (plan T).Node × Fin 6 => (.g z.1 (z.2.castLE (by omega)) : Vertex _ (k + 6)))
    fun y z h => Prod.ext (Vertex.g.inj h).1 (Fin.castLE_injective _ (Vertex.g.inj h).2)
  rw [Nat.card_prod, card_node, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have := T.inhabited
  omega

end Googology.TreeCode
