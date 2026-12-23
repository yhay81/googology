import Googology.Notation.BadRun
import Googology.Notation.Subcubic
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Tactic.SplitIfs

/-!
# Disjoint unions of short paths

A path forest is given by the numbers p, d, c, b and a of its paths with 5, 4, 3, 2 and 1
vertices. An embedding sends the vertices of one path injectively into one path. So for every t it
maps the vertices on paths with at least t vertices into vertices of the same kind. Comparing the
numbers of these vertices for t = 5, 4, 3, 2, 1 in turn shows that no forest embeds in a
lexicographically smaller one.

Goucher starts his sequence for SSCG(2) with a triangle and a star, neither of which embeds in a
path forest, and continues with path forests, choosing the lexicographically largest one that the
size budget allows. Removing a path with two vertices then about doubles the step number, and
removing a path with three vertices replaces the step number by an exponential of it.
https://cp4space.hatsya.com/2013/01/13/graph-minors/
-/

namespace Googology
namespace PathForest

/-- The number of vertices on the path through vertex x. Longer paths come first. -/
def len (p d c b x : ℕ) : ℕ :=
  if x < 5 * p then 5 else if x < 5 * p + 4 * d then 4 else if x < 5 * p + 4 * d + 3 * c then 3
  else if x < 5 * p + 4 * d + 3 * c + 2 * b then 2 else 1

/-- The first vertex of the path through vertex x. -/
def first (p d c b x : ℕ) : ℕ :=
  if x < 5 * p then x - x % 5
  else if x < 5 * p + 4 * d then x - (x - 5 * p) % 4
  else if x < 5 * p + 4 * d + 3 * c then x - (x - (5 * p + 4 * d)) % 3
  else if x < 5 * p + 4 * d + 3 * c + 2 * b then x - (x - (5 * p + 4 * d + 3 * c)) % 2
  else x

theorem first_le (p d c b x : ℕ) : first p d c b x ≤ x := by
  unfold first
  split_ifs <;> omega

theorem lt_first_add_len (p d c b x : ℕ) : x < first p d c b x + len p d c b x := by
  unfold first len
  split_ifs <;> omega

theorem first_add_len_le {p d c b a x : ℕ} (hx : x < 5 * p + 4 * d + 3 * c + 2 * b + a) :
    first p d c b x + len p d c b x ≤ 5 * p + 4 * d + 3 * c + 2 * b + a := by
  unfold first len
  split_ifs <;> omega

/-- The vertices of the path through x are consecutive. -/
theorem first_eq {p d c b x i : ℕ} (hi : i < len p d c b x) :
    first p d c b (first p d c b x + i) = first p d c b x := by
  unfold len at hi
  unfold first
  split_ifs at * <;> omega

/-- Vertices on the same path agree on its length. -/
theorem len_eq {p d c b x y : ℕ} (h : first p d c b x = first p d c b y) :
    len p d c b x = len p d c b y := by
  have start (z : ℕ) : len p d c b (first p d c b z) = len p d c b z := by
    unfold first len
    split_ifs <;> omega
  rw [← start x, h, start y]

/-- Vertices are adjacent when they are consecutive and lie on the same path. -/
def forest (p d c b a : ℕ) : SubcubicGraph where
  size := 5 * p + 4 * d + 3 * c + 2 * b + a
  graph :=
    { Adj := fun x y => (y.val = x.val + 1 ∨ x.val = y.val + 1) ∧
        first p d c b x.val = first p d c b y.val
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => by omega⟩ }
  subcubic := fun v => by
    have h : ({v.val - 1, v.val + 1} : Set ℕ).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    refine (Set.ncard_le_ncard_of_injOn Fin.val ?_ Fin.val_injective.injOn).trans (h.trans ?_)
    · intro w hw
      have : w.val = v.val + 1 ∨ v.val = w.val + 1 := hw.1
      change w.val = v.val - 1 ∨ w.val = v.val + 1
      omega
    · decide

/-- A walk in a path forest passes through every vertex between its endpoints. -/
theorem mem_support_of_between {p d c b a : ℕ} {u v : Fin (forest p d c b a).size}
    (w : (forest p d c b a).graph.Walk u v) {m : Fin (forest p d c b a).size}
    (h : u ≤ m ∧ m ≤ v ∨ v ≤ m ∧ m ≤ u) : m ∈ w.support := by
  induction w with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact Fin.ext (by omega)
  | @cons u u' v adj w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    by_cases hm : m = u
    · exact .inl hm
    · have := Fin.val_ne_of_ne hm
      have : u'.val = u.val + 1 ∨ u.val = u'.val + 1 := adj.1
      exact .inr (ih (by omega))

/-- A walk in a path forest stays on one path. -/
theorem first_eq_of_walk {p d c b a : ℕ} {u v : Fin (forest p d c b a).size}
    (w : (forest p d c b a).graph.Walk u v) : first p d c b u.val = first p d c b v.val := by
  induction w with
  | nil => rfl
  | cons adj _ ih => exact adj.2.trans ih

/-- An embedding draws each edge, in either direction, as a walk avoiding all other images. -/
theorem exists_walk {G H : SubcubicGraph} {f : Fin G.size ↪ Fin H.size}
    {path : (e : G.Edge) → H.graph.Walk (f e.val.1) (f e.val.2)}
    (avoid : ∀ e v, f v ∈ (path e).support → v = e.val.1 ∨ v = e.val.2)
    {x y : Fin G.size} (adj : G.graph.Adj x y) :
    ∃ w : H.graph.Walk (f x) (f y), ∀ v, f v ∈ w.support → v = x ∨ v = y := by
  rcases lt_or_gt_of_ne adj.ne with h | h
  · exact ⟨path ⟨(x, y), h, adj⟩, avoid ⟨(x, y), h, adj⟩⟩
  · refine ⟨(path ⟨(y, x), h, adj.symm⟩).reverse, fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact (avoid ⟨(y, x), h, adj.symm⟩ v hv).symm

/-- The path through a vertex cannot be longer than the path through its image. -/
theorem len_le {p d c b a p' d' c' b' a' : ℕ}
    {f : Fin (forest p d c b a).size ↪ Fin (forest p' d' c' b' a').size}
    (walk : ∀ x y, (forest p d c b a).graph.Adj x y →
      Nonempty ((forest p' d' c' b' a').graph.Walk (f x) (f y)))
    (x : Fin (forest p d c b a).size) : len p d c b x.val ≤ len p' d' c' b' (f x).val := by
  have bound {i : ℕ} (hi : i < len p d c b x.val) :
      first p d c b x.val + i < (forest p d c b a).size :=
    (Nat.add_lt_add_left hi _).trans_le (first_add_len_le x.isLt)
  -- The image of the i-th vertex of the path of x lies on the same path as the image of its start.
  have same (i : ℕ) (hi : i < len p d c b x.val) :
      first p' d' c' b' (f ⟨first p d c b x.val + i, bound hi⟩).val =
        first p' d' c' b' (f ⟨first p d c b x.val + 0, bound (by omega)⟩).val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨w⟩ := walk ⟨first p d c b x.val + i, bound (by omega)⟩
        ⟨first p d c b x.val + (i + 1), bound hi⟩
        ⟨.inl rfl, (first_eq (by omega)).trans (first_eq hi).symm⟩
      exact (first_eq_of_walk w).symm.trans (ih (by omega))
  obtain ⟨j, hj, hx⟩ : ∃ j, ∃ hj : j < len p d c b x.val,
      (⟨first p d c b x.val + j, bound hj⟩ : Fin (forest p d c b a).size) = x := by
    have := first_le p d c b x.val
    have := lt_first_add_len p d c b x.val
    exact ⟨x.val - first p d c b x.val, by omega, Fin.ext (by dsimp only; omega)⟩
  have all (i : ℕ) (hi : i < len p d c b x.val) :
      first p' d' c' b' (f ⟨first p d c b x.val + i, bound hi⟩).val =
        first p' d' c' b' (f x).val := by
    rw [same i hi, ← same j hj, hx]
  have room (i : ℕ) (hi : i < len p d c b x.val) :
      first p' d' c' b' (f x).val ≤ (f ⟨first p d c b x.val + i, bound hi⟩).val ∧
        (f ⟨first p d c b x.val + i, bound hi⟩).val <
          first p' d' c' b' (f x).val + len p' d' c' b' (f x).val := by
    rw [← len_eq (all i hi), ← all i hi]
    exact ⟨first_le .., lt_first_add_len ..⟩
  refine Fin.le_of_injective (fun i : Fin (len p d c b x.val) =>
    (⟨(f ⟨first p d c b x.val + i.val, bound i.isLt⟩).val - first p' d' c' b' (f x).val, by
      have := room i.val i.isLt
      omega⟩ : Fin (len p' d' c' b' (f x).val))) fun i j hij => ?_
  have hi := room i.val i.isLt
  have hj := room j.val j.isLt
  have := Fin.mk.inj hij
  have := Fin.mk.inj (f.injective (Fin.ext (by omega :
    (f ⟨first p d c b x.val + i.val, bound i.isLt⟩).val =
      (f ⟨first p d c b x.val + j.val, bound j.isLt⟩).val)))
  exact Fin.ext (by omega)

/-- What may follow the forest with p, d, c, b and a paths of 5, 4, 3, 2 and 1 vertices in the
sequence, namely the lexicographically smaller forests. -/
inductive After (p d c b a : ℕ) : SubcubicGraph → Prop
  | intro {p' d' c' b' a' : ℕ} (less : p' < p ∨ p' = p ∧ (d' < d ∨ d' = d ∧ (c' < c ∨ c' = c ∧
      (b' < b ∨ b' = b ∧ a' < a)))) : After p d c b a (forest p' d' c' b' a')

theorem After.not_embeds {p d c b a : ℕ} {G : SubcubicGraph} (h : After p d c b a G) :
    ¬ (forest p d c b a).Embeds G := by
  obtain @⟨p', d', c', b', a', less⟩ := h
  rintro ⟨f, path, _, avoid, _⟩
  have longer := len_le fun x y adj => ⟨(exists_walk avoid adj).choose⟩
  -- The vertices on paths with at least t vertices are those below some bound N.
  have count {N N' : ℕ} (hN : N ≤ 5 * p + 4 * d + 3 * c + 2 * b + a)
      (h : ∀ x : Fin (forest p d c b a).size, x.val < N → (f x).val < N') : N ≤ N' :=
    Fin.le_of_injective (fun i : Fin N => (⟨f ⟨i.val, i.isLt.trans_le hN⟩, h _ i.isLt⟩ : Fin N'))
      fun i j hij => Fin.ext (Fin.mk.inj (f.injective (Fin.ext (Fin.mk.inj hij))))
  have := count (N := 5 * p) (N' := 5 * p') (by omega) fun x hx => by
    have := longer x
    unfold len at this
    split_ifs at this <;> omega
  have := count (N := 5 * p + 4 * d) (N' := 5 * p' + 4 * d') (by omega) fun x hx => by
    have := longer x
    unfold len at this
    split_ifs at this <;> omega
  have := count (N := 5 * p + 4 * d + 3 * c) (N' := 5 * p' + 4 * d' + 3 * c') (by omega)
    fun x hx => by
      have := longer x
      unfold len at this
      split_ifs at this <;> omega
  have := count (N := 5 * p + 4 * d + 3 * c + 2 * b) (N' := 5 * p' + 4 * d' + 3 * c' + 2 * b')
    (by omega) fun x hx => by
      have := longer x
      unfold len at this
      split_ifs at this <;> omega
  have := count (N' := 5 * p' + 4 * d' + 3 * c' + 2 * b' + a') le_rfl fun x _ => (f x).isLt
  omega

/-- A vertex is not its own neighbour. -/
theorem degree_lt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : (G.neighborSet v).ncard < n :=
  (Set.ncard_lt_card fun h => G.irrefl (Set.eq_univ_iff_forall.mp h v)).trans_eq (Nat.card_fin n)

/-- The triangle on the vertices 0, 1 and 2. -/
def triangle : SubcubicGraph where
  size := 3
  graph := ⊤
  subcubic := fun v => (degree_lt _ v).le

/-- The star with centre 0 and the leaves 1, 2 and 3. -/
def star : SubcubicGraph where
  size := 4
  graph :=
    { Adj := fun x y => x ≠ y ∧ (x = 0 ∨ y = 0)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  subcubic := fun v => Nat.le_of_lt_succ (degree_lt _ v)

/-- The centre of the star. -/
def center : Fin star.size := (0 : Fin 4)

/-- On a line, the middle one of three vertices blocks the way between the other two. -/
theorem triangle_not_embeds_forest (p d c b a : ℕ) : ¬ triangle.Embeds (forest p d c b a) := by
  rintro ⟨f, path, _, avoid, _⟩
  have blocked {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
      ¬ (f i ≤ f k ∧ f k ≤ f j) := fun h => by
    obtain ⟨w, hw⟩ := exists_walk avoid (x := i) (y := j) hij
    exact (hw k (mem_support_of_between w (.inl h))).elim hik.symm hkj
  have h₁ := blocked (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h₂ := blocked (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
  have h₃ := blocked (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  have h₄ := blocked (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have h₅ := blocked (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have h₆ := blocked (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
  omega

/-- Two leaves of the star lie on the same side of its centre, so the nearer one blocks the way
from the centre to the other. -/
theorem star_not_embeds_forest (p d c b a : ℕ) : ¬ star.Embeds (forest p d c b a) := by
  rintro ⟨f, path, _, avoid, _⟩
  have blocked {i j : Fin 4} (hi : 0 ≠ i) (hj : 0 ≠ j) (hij : i ≠ j) :
      ¬ (f (0 : Fin 4) ≤ f i ∧ f i ≤ f j ∨ f j ≤ f i ∧ f i ≤ f (0 : Fin 4)) := fun h => by
    obtain ⟨w, hw⟩ := exists_walk avoid (x := (0 : Fin 4)) (y := j) ⟨hj, .inl rfl⟩
    exact (hw i (mem_support_of_between w h)).elim hi.symm hij
  have h₁ := blocked (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have h₂ := blocked (i := 2) (j := 1) (by decide) (by decide) (by decide)
  have h₃ := blocked (i := 1) (j := 3) (by decide) (by decide) (by decide)
  have h₄ := blocked (i := 3) (j := 1) (by decide) (by decide) (by decide)
  have h₅ := blocked (i := 2) (j := 3) (by decide) (by decide) (by decide)
  have h₆ := blocked (i := 3) (j := 2) (by decide) (by decide) (by decide)
  omega

/-- A walk between two leaves of the star passes through the centre. -/
theorem center_mem_support {u v : Fin star.size} (w : star.graph.Walk u v) (h : u ≠ v) :
    center ∈ w.support := by
  cases w with
  | nil => exact absurd rfl h
  | cons adj w =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    obtain rfl | rfl := adj.2
    · exact .inl rfl
    · exact .inr w.start_mem_support

/-- Two sides of the triangle would both pass through the centre of the star, so the centre is the
image of a vertex, which then blocks the opposite side. -/
theorem triangle_not_embeds_star : ¬ triangle.Embeds star := by
  rintro ⟨f, path, _, avoid, disjoint⟩
  obtain ⟨k, hk⟩ : center ∈ Set.range f :=
    disjoint ⟨((0 : Fin 3), (1 : Fin 3)), by decide, show (0 : Fin 3) ≠ 1 by decide⟩
      ⟨((0 : Fin 3), (2 : Fin 3)), by decide, show (0 : Fin 3) ≠ 2 by decide⟩
      (by intro h; exact absurd (congrArg (fun e => e.val.2) h) (by decide : (1 : Fin 3) ≠ 2)) center
      (center_mem_support _ (f.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
      (center_mem_support _ (f.injective.ne (by decide : (0 : Fin 3) ≠ 2)))
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j :=
    (by decide : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j) k
  obtain ⟨w, hw⟩ := exists_walk avoid (x := i) (y := j) hij
  exact (hw k (hk ▸ center_mem_support w (f.injective.ne hij))).elim hi hj

/-- A run of subcubic graphs filling the steps k, …, e − 1. -/
abbrev Run (X : SubcubicGraph → Prop) (k e : ℕ) : Prop :=
  BadRun SubcubicGraph.size SubcubicGraph.Embeds X k e

theorem After.mono {p d c b a p₁ d₁ c₁ b₁ a₁ : ℕ} (h : p < p₁ ∨ p = p₁ ∧ (d < d₁ ∨ d = d₁ ∧
    (c < c₁ ∨ c = c₁ ∧ (b < b₁ ∨ b = b₁ ∧ a ≤ a₁)))) {G : SubcubicGraph}
    (hG : After p d c b a G) : After p₁ d₁ c₁ b₁ a₁ G := by
  obtain ⟨less⟩ := hG
  exact ⟨by omega⟩

/-- Put a forest in front of a run of smaller ones. -/
theorem Run.forest {p d c b a p₁ d₁ c₁ b₁ a₁ k e : ℕ}
    (hk : 5 * p + 4 * d + 3 * c + 2 * b + a ≤ k)
    (h : p₁ < p ∨ p₁ = p ∧ (d₁ < d ∨ d₁ = d ∧ (c₁ < c ∨ c₁ = c ∧ (b₁ < b ∨ b₁ = b ∧ a₁ ≤ a))))
    (run : Run (After p₁ d₁ c₁ b₁ a₁) (k + 1) e) : Run (After p d c b (a + 1)) k e :=
  run.cons (PathForest.forest p d c b a) hk ⟨by omega⟩ (fun _ => After.mono (by omega))
    fun _ hG => (hG.mono h).not_embeds

/-- Remove n isolated vertices one at a time. -/
theorem Run.singles {p d c b k e : ℕ} (n : ℕ) (hk : 5 * p + 4 * d + 3 * c + 2 * b + n ≤ k)
    (run : Run (After p d c b 1) (k + n) e) : Run (After p d c b (n + 1)) k e := by
  induction n generalizing k with
  | zero => exact run
  | succ n ih =>
    exact .forest hk (by omega) (ih (k := k + 1) (by omega) (by rwa [Nat.add_assoc, Nat.add_comm 1]))

/-- Remove b paths with two vertices, starting with the whole size budget in use. Each removal
allows three more isolated vertices than there are unused vertices in the budget, and after r
removals 6 · 2^r − 6 vertices of the budget are unused. -/
theorem Run.pairs {p d c k l e : ℕ} (b : ℕ) (hk : k = 5 * p + 4 * d + 3 * c + 2 * b)
    (hl : l = 5 * p + 4 * d + 3 * c + (6 * 2 ^ b - 6)) (run : Run (After p d c 0 1) l e) :
    Run (After p d c b 1) k e := by
  subst hk hl
  have key (u : ℕ) (run : Run (After p d c 0 1) (5 * p + 4 * d + 3 * c + ((u + 6) * 2 ^ b - 6)) e) :
      Run (After p d c b 1) (5 * p + 4 * d + 3 * c + 2 * b + u) e := by
    clear * - run
    induction b generalizing u with
    | zero => simpa using run
    | succ b ih =>
      have next := ih (2 * u + 6) (by
        rwa [show (2 * u + 6 + 6) * 2 ^ b = (u + 6) * 2 ^ (b + 1) by
          rw [show 2 * u + 6 + 6 = (u + 6) * 2 by omega, Nat.mul_assoc, Nat.pow_succ']])
      refine .forest (p₁ := p) (d₁ := d) (c₁ := c) (b₁ := b) (a₁ := u + 3 + 1) (by omega) (by omega)
        (.singles (u + 3) (by omega) ?_)
      rwa [show 5 * p + 4 * d + 3 * c + 2 * (b + 1) + u + 1 + (u + 3) =
        5 * p + 4 * d + 3 * c + 2 * b + (2 * u + 6) by omega]
  exact key 0 (by rwa [Nat.zero_add])

/-- Goucher's sequence, where the step number is the size budget. After the triangle, the star and
the path with five vertices come a path with four vertices and one with two at step 6, three paths
with three vertices at step 15, two of them and five paths with two vertices at step 16, one of
them and 95 paths with two vertices at step 193, and finally n paths with two vertices, where
2n = 6 · 2^95 − 2 is the step number. The last isolated vertex is at step 6 · 2^n − 7. -/
theorem goucher_run {n : ℕ} (hn : n + 1 = 3 * 2 ^ 95) :
    Run (fun _ => True) 3 (6 * 2 ^ n - 6) := by
  have run : Run (After 0 0 0 0 1) (6 * 2 ^ n - 6) (6 * 2 ^ n - 6) := .nil star
  have run : Run (After 0 0 0 n 1) (2 * n) (6 * 2 ^ n - 6) := .pairs n (by omega) (by omega) run
  generalize 6 * 2 ^ n - 6 = e at run ⊢
  rw [show 2 * n = 6 * 2 ^ 95 - 3 + 1 by omega] at run
  have run : Run (After 0 0 1 0 1) (6 * 2 ^ 95 - 3) e := .forest (by omega) (by omega) run
  have run : Run (After 0 0 1 95 1) 193 e := .pairs 95 rfl (by omega) run
  have run : Run (After 0 0 2 0 1) 192 e := .forest (by omega) (by omega) run
  have run : Run (After 0 0 2 5 1) 16 e := .pairs 5 rfl rfl run
  have run : Run (After 0 0 3 0 1) 15 e := .forest (by omega) (by omega) run
  have run : Run (After 0 0 3 1 1) 11 e := .pairs 1 rfl rfl run
  have run : Run (After 0 1 0 0 1) 10 e := .forest (by omega) (by omega) run
  have run : Run (After 0 1 0 1 1) 6 e := .pairs 1 rfl rfl run
  have run : Run (After 1 0 0 0 1) 5 e := .forest (by omega) (by omega) run
  have run : Run (fun G => G = star ∨ After 1 0 0 0 1 G) 4 e :=
    run.cons star le_rfl (.inl rfl) (fun _ => .inr) fun _ hG => by
      obtain ⟨_⟩ := hG
      exact star_not_embeds_forest _ _ _ _ _
  refine run.cons triangle le_rfl trivial (fun _ _ => trivial) ?_
  rintro _ (rfl | hG)
  · exact triangle_not_embeds_star
  obtain ⟨_⟩ := hG
  exact triangle_not_embeds_forest _ _ _ _ _

end PathForest
end Googology
