import Googology.Notation.CounterRuns
import Googology.Notation.LabelledTree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Words as unlabelled trees

A caterpillar has a spine and side branches that are paths. To write the letter j < k at a spine
vertex, hang two side paths there, of j + 1 and 2k - 1 - j vertices. A letter always costs 2k + 1
vertices, and neither path can grow without the other getting shorter. After the last letter the
spine goes on for at least 2k vertices, which is too long for a side path.

An embedding takes a vertex where three branches meet to another such vertex. So it takes a spine
vertex with a letter to a spine vertex with a letter, the rest of the spine to the rest of the
spine, and the two side paths to the two side paths. Then the letters agree, and the first word is
a subsequence of the second.

Position i of the word problem has words of length i + 1, whose trees have about 2k (i + 1)
vertices. So each word is used 2k + 1 times, with a tail that gets shorter by one vertex. The first
tree can only be placed near position 7k. Before that come stars with at least four branches, one of
which is a path. No vertex of a caterpillar for a word has four branches.
-/

namespace Googology.ForestWord

open Finset CounterRuns

/-! ### Caterpillars -/

/-- Vertex (i, 0) is number i on the spine and (i, c) with c > 0 lies beside it. The function b
says to which side path at the spine vertex it belongs. -/
def Below (b : ℕ → ℕ) (x y : ℕ × ℕ) : Prop :=
  x = y ∨ (x.2 = 0 ∧ x.1 ≤ y.1) ∨ (x.1 = y.1 ∧ x.2 < y.2 ∧ b x.2 = b y.2)

/-- The last common vertex on the ways from the root. -/
def meet (b : ℕ → ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = y.1 then (x.1, if b x.2 = b y.2 then min x.2 y.2 else 0) else (min x.1 y.1, 0)

@[instance_reducible]
def order (b : ℕ → ℕ) : SemilatticeInf (ℕ × ℕ) where
  le := Below b
  lt x y := Below b x y ∧ ¬ Below b y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := .inl rfl
  le_trans := by rintro ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩; simp only [Below, Prod.mk.injEq]; grind
  le_antisymm := by rintro ⟨x, x'⟩ ⟨y, y'⟩; simp only [Below, Prod.mk.injEq]; grind
  inf := meet b
  inf_le_left := by rintro ⟨x, x'⟩ ⟨y, y'⟩; simp only [Below, meet]; grind
  inf_le_right := by rintro ⟨x, x'⟩ ⟨y, y'⟩; simp only [Below, meet]; grind
  le_inf := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩; simp only [Below, meet, Prod.mk.injEq]; grind

theorem order_linear (b : ℕ → ℕ) :
    ∀ x y z, Below b x z → Below b y z → Below b x y ∨ Below b y x := by
  rintro ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩; simp only [Below, Prod.mk.injEq]; grind

/-- A finite set of vertices that is closed under meets, as a tree. -/
noncomputable def tree (b : ℕ → ℕ) (s : Finset (ℕ × ℕ)) (ne : s.Nonempty)
    (closed : ∀ x ∈ s, ∀ y ∈ s, meet b x y ∈ s) : LabelledTree 1 where
  size := s.card
  inhabited := ne.card_pos
  ancestry :=
    letI := order b
    letI : SemilatticeInf s := Subtype.semilatticeInf fun {x y} hx hy => closed x hx y hy
    s.equivFin.symm.semilatticeInf
  ancestors_linear := fun x y z =>
    order_linear b (s.equivFin.symm x) (s.equivFin.symm y) (s.equivFin.symm z)
  label := fun _ => 0

/-- An embedding between two such trees is an injective map of vertices that preserves meets. -/
theorem exists_map {b b' : ℕ → ℕ} {s t : Finset (ℕ × ℕ)} {hs ht cs ct}
    (h : (tree b s hs cs).Embeds (tree b' t ht ct)) : ∃ f : ℕ × ℕ → ℕ × ℕ, (∀ x ∈ s, f x ∈ t) ∧
      (∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) ∧
      ∀ x ∈ s, ∀ y ∈ s, f (meet b x y) = meet b' (f x) (f y) := by
  classical
  obtain ⟨f, -, meets⟩ := h
  let g (x : ℕ × ℕ) : ℕ × ℕ := if hx : x ∈ s then t.equivFin.symm (f (s.equivFin ⟨x, hx⟩)) else x
  have hg {x} (hx : x ∈ s) : g x = t.equivFin.symm (f (s.equivFin ⟨x, hx⟩)) := dite_eq_left hx
  refine ⟨g, fun x hx => ?_, fun x hx y hy h => ?_, fun x hx y hy => ?_⟩
  · rw [hg hx]; exact Subtype.property _
  · rw [hg hx, hg hy] at h
    exact congrArg Subtype.val
      (s.equivFin.injective (f.injective (t.equivFin.symm.injective (Subtype.ext h))))
  · rw [hg hx, hg hy, hg (cs x hx y hy)]
    have key := meets (s.equivFin ⟨x, hx⟩) (s.equivFin ⟨y, hy⟩)
    have left : (tree b s hs cs).ancestry.inf (s.equivFin ⟨x, hx⟩) (s.equivFin ⟨y, hy⟩) =
        s.equivFin ⟨meet b x y, cs x hx y hy⟩ := by
      change s.equivFin ⟨meet b (s.equivFin.symm (s.equivFin _)) (s.equivFin.symm (s.equivFin _)),
        _⟩ = _
      simp only [Equiv.symm_apply_apply]
    rw [left] at key
    rw [key]
    change (t.equivFin.symm (t.equivFin ⟨meet b' _ _, _⟩) : ℕ × ℕ) = _
    rw [Equiv.symm_apply_apply]

/-- A tree does not embed into a proper part of itself. -/
theorem not_embeds_of_ssubset {b b' : ℕ → ℕ} {s t : Finset (ℕ × ℕ)} {hs ht cs ct} (h : t ⊂ s) :
    ¬ (tree b s hs cs).Embeds (tree b' t ht ct) := by
  rintro ⟨f, -⟩
  exact absurd (Fin.le_of_embedding f) (not_le.mpr (card_lt_card h))

/-- The branch at the spine vertex z that leads to x. The rest of the spine is branch 0. -/
def branch (b : ℕ → ℕ) (z x : ℕ × ℕ) : ℕ := if x.1 = z.1 then b x.2 else 0

theorem meet_comm (b : ℕ → ℕ) (x y : ℕ × ℕ) : meet b x y = meet b y x := by
  simp only [meet]
  grind

/-- Two vertices that meet below both of them meet on the spine. -/
theorem fork_spine {b : ℕ → ℕ} {x y z : ℕ × ℕ} (h : z = meet b x y) (hx : x ≠ z) (hy : y ≠ z) :
    z.2 = 0 ∧ z.1 ≤ x.1 ∧ (x.1 = z.1 → x.2 ≠ 0) := by
  obtain ⟨x, x'⟩ := x; obtain ⟨y, y'⟩ := y; obtain ⟨z, z'⟩ := z
  simp only [meet, Prod.mk.injEq, ne_eq] at *
  grind

/-- They lie in different branches there. -/
theorem fork_branch {b : ℕ → ℕ} {x y z : ℕ × ℕ} (h : z = meet b x y) (hx : x ≠ z) (hy : y ≠ z)
    (bx : x.2 ≠ 0 → 1 ≤ b x.2) (by' : y.2 ≠ 0 → 1 ≤ b y.2) : branch b z x ≠ branch b z y := by
  have sx := fork_spine h hx hy
  have sy := fork_spine (b := b) (x := y) (y := x) (h.trans (meet_comm _ _ _)) hy hx
  obtain ⟨x, x'⟩ := x; obtain ⟨y, y'⟩ := y; obtain ⟨z, z'⟩ := z
  simp only [branch, meet, Prod.mk.injEq, ne_eq] at *
  grind

/-! ### Stars -/

/-- D leaves at the first spine vertex, and t more spine vertices. -/
def starSet (D t : ℕ) : Finset (ℕ × ℕ) := range (t + 1) ×ˢ {0} ∪ {0} ×ˢ Icc 1 D

theorem mem_starSet {D t : ℕ} {x : ℕ × ℕ} :
    x ∈ starSet D t ↔ (x.1 ≤ t ∧ x.2 = 0) ∨ (x.1 = 0 ∧ 1 ≤ x.2 ∧ x.2 ≤ D) := by
  obtain ⟨x, x'⟩ := x
  simp only [starSet, mem_union, mem_product, mem_range, mem_singleton, mem_Icc]
  omega

noncomputable def star (D t : ℕ) : LabelledTree 1 :=
  tree id (starSet D t) ⟨(0, 0), by simp [mem_starSet]⟩ (by
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
    simp only [mem_starSet, meet, id] at *
    grind)

theorem size_star_le (D t : ℕ) : (star D t).size ≤ t + 1 + D := by
  refine (card_union_le _ _).trans ?_
  simp

theorem star_not_embeds_shorter {D t t' : ℕ} (h : t' < t) : ¬ (star D t).Embeds (star D t') := by
  refine not_embeds_of_ssubset ((ssubset_iff_of_subset fun x hx => ?_).mpr ⟨(t, 0), ?_, ?_⟩)
  · rw [mem_starSet] at *; omega
  · rw [mem_starSet]; simp
  · rw [mem_starSet]; simp; omega

/-- The children of the first vertex of a star: number 0 is the path and the others are leaves. -/
def child (c : ℕ) : ℕ × ℕ := if c = 0 then (1, 0) else (0, c)

theorem meet_child {c d : ℕ} (h : c ≠ d) : meet id (child c) (child d) = (0, 0) := by
  simp only [child, meet, id]
  grind

theorem child_ne (c : ℕ) : child c ≠ (0, 0) := by
  simp only [child]
  grind

/-- A star with D leaves and a path does not embed if every spine vertex has fewer than D side
branches. -/
theorem star_not_embeds {D t B : ℕ} (hD : 2 ≤ D) (ht : 1 ≤ t) (hB : B < D) {b : ℕ → ℕ}
    {s : Finset (ℕ × ℕ)} {hs cs} (side : ∀ x ∈ s, x.2 ≠ 0 → 1 ≤ b x.2 ∧ b x.2 ≤ B) :
    ¬ (star D t).Embeds (tree b s hs cs) := by
  intro h
  obtain ⟨f, mem, inj, meets⟩ := exists_map h
  have hc {c : ℕ} (h : c ≤ D) : child c ∈ starSet D t := by
    rw [mem_starSet]
    simp only [child]
    grind
  have h0 : ((0, 0) : ℕ × ℕ) ∈ starSet D t := by rw [mem_starSet]; simp
  have fork {c d : ℕ} (hc' : c ≤ D) (hd : d ≤ D) (ne : c ≠ d) :
      f (0, 0) = meet b (f (child c)) (f (child d)) := by
    rw [← meets _ (hc hc') _ (hc hd), meet_child ne]
  have off {c : ℕ} (h : c ≤ D) : f (child c) ≠ f (0, 0) := fun e => child_ne c (inj _ (hc h) _ h0 e)
  have low {c : ℕ} (h : c ≤ D) := side _ (mem _ (hc h))
  have := card_le_card_of_injOn (s := range (D + 1)) (t := range (B + 1))
    (fun c => branch b (f (0, 0)) (f (child c)))
    (fun c hc' => by
      have hc' : c ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hc')
      obtain ⟨d, hd, ne⟩ : ∃ d ≤ D, c ≠ d := by
        rcases Nat.eq_zero_or_pos c with rfl | h
        exacts [⟨1, by omega, by decide⟩, ⟨0, Nat.zero_le _, h.ne'⟩]
      refine mem_range.mpr (Nat.lt_succ_of_le ?_)
      simp only [branch]
      split_ifs with same
      · exact (low hc' ((fork_spine (fork hc' hd ne) (off hc') (off hd)).2.2 same)).2
      · exact Nat.zero_le _)
    (fun c hc' d hd e => by
      have hc' : c ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hc')
      have hd : d ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hd)
      by_contra ne
      exact fork_branch (fork hc' hd ne) (off hc') (off hd) (fun h => (low hc' h).1)
        (fun h => (low hd h).1) e)
  simp only [card_range] at this
  omega

/-! ### Words -/

/-- The first side path at a letter has the heights 1, …, k, and the second one those after k. -/
def pathOf (k c : ℕ) : ℕ := if c ≤ k then 1 else 2

/-- The spine for the word w with 2k + e more vertices, and two side paths for each letter. -/
def wordSet (k : ℕ) (w : List ℕ) (e : ℕ) : Finset (ℕ × ℕ) :=
  range (w.length + 2 * k + e) ×ˢ {0} ∪ (range w.length).biUnion fun i =>
    {i} ×ˢ (Icc 1 (w.getD i 0 + 1) ∪ Icc (k + 1) (3 * k - 1 - w.getD i 0))

theorem mem_wordSet {k e : ℕ} {w : List ℕ} {x : ℕ × ℕ} : x ∈ wordSet k w e ↔
    (x.1 < w.length + 2 * k + e ∧ x.2 = 0) ∨ (x.1 < w.length ∧
      ((1 ≤ x.2 ∧ x.2 ≤ w.getD x.1 0 + 1) ∨ (k + 1 ≤ x.2 ∧ x.2 ≤ 3 * k - 1 - w.getD x.1 0))) := by
  obtain ⟨x, y⟩ := x
  simp only [wordSet, mem_union, mem_product, mem_range, mem_singleton, mem_biUnion, mem_Icc]
  constructor
  · rintro (h | ⟨i, hi, rfl, h⟩)
    exacts [.inl h, .inr ⟨hi, h⟩]
  · rintro (h | ⟨hi, h⟩)
    exacts [.inl h, .inr ⟨x, hi, rfl, h⟩]

noncomputable def wordTree (k : ℕ) (hk : 1 ≤ k) (w : List ℕ) (e : ℕ) : LabelledTree 1 :=
  tree (pathOf k) (wordSet k w e) ⟨(0, 0), by rw [mem_wordSet]; simp; omega⟩ (by
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
    simp only [mem_wordSet, meet] at *
    grind)

theorem size_wordTree_le {k : ℕ} (hk : 1 ≤ k) {w : List ℕ} (hw : ∀ i, w.getD i 0 < k) (e : ℕ) :
    (wordTree k hk w e).size ≤ w.length * (2 * k + 1) + 2 * k + e := by
  refine (card_union_le _ _).trans ?_
  have sides := card_biUnion_le_card_mul (range w.length) (fun i =>
    ({i} : Finset ℕ) ×ˢ (Icc 1 (w.getD i 0 + 1) ∪ Icc (k + 1) (3 * k - 1 - w.getD i 0))) (2 * k)
    fun i _ => by
      rw [card_product, card_singleton, one_mul]
      refine (card_union_le _ _).trans ?_
      have := hw i
      simp only [Nat.card_Icc]
      omega
  rw [card_product, card_range, card_singleton, mul_one]
  rw [card_range] at sides
  rw [Nat.mul_succ]
  omega

theorem wordTree_not_embeds_shorter {k : ℕ} (hk : 1 ≤ k) (w : List ℕ) {e e' : ℕ} (h : e' < e) :
    ¬ (wordTree k hk w e).Embeds (wordTree k hk w e') := by
  refine not_embeds_of_ssubset ((ssubset_iff_of_subset fun x hx => ?_).mpr
    ⟨(w.length + 2 * k + e', 0), ?_, ?_⟩)
  · rw [mem_wordSet] at *; omega
  · rw [mem_wordSet]; simp; omega
  · rw [mem_wordSet]; simp

/-- A path that starts beside the spine stays in one side path and gains height at every step. -/
theorem side_path {b : ℕ → ℕ} {g : ℕ → ℕ × ℕ} {n : ℕ} (start : (g 0).2 ≠ 0)
    (up : ∀ h < n, g h = meet b (g h) (g (h + 1)) ∧ g h ≠ g (h + 1)) :
    ∀ h ≤ n, (g h).1 = (g 0).1 ∧ b (g h).2 = b (g 0).2 ∧ (g 0).2 + h ≤ (g h).2 := by
  intro h
  induction h with
  | zero => exact fun _ => ⟨rfl, rfl, le_rfl⟩
  | succ h ih =>
    intro hn
    have now := ih (by omega)
    have next := up h (by omega)
    generalize g h = x at *
    generalize g (h + 1) = y at *
    obtain ⟨x, x'⟩ := x; obtain ⟨y, y'⟩ := y
    simp only [meet, Prod.mk.injEq, ne_eq] at *
    grind

/-- If the tree of u embeds into a tree of v, then u is a subsequence of v. -/
theorem sublist_of_embeds {k : ℕ} (hk : 1 ≤ k) {u v : List ℕ} (hu : ∀ i, u.getD i 0 < k)
    (hv : ∀ i, v.getD i 0 < k) {d e : ℕ}
    (h : (wordTree k hk u d).Embeds (wordTree k hk v e)) : u.Sublist v := by
  obtain ⟨f, mem, inj, meets⟩ := exists_map h
  have positive (c : ℕ) : c ≠ 0 → 1 ≤ pathOf k c := by intro; simp only [pathOf]; split_ifs <;> simp
  have key {i : ℕ} (hi : i < u.length) : (f (i, 0)).1 < v.length ∧
      (f (i, 0)).1 < (f (i + 1, 0)).1 ∧ u.getD i 0 = v.getD (f (i, 0)).1 0 := by
    have hui := hu i
    have ms {j : ℕ} (hj : j ≤ 2 * k) : (i + j, 0) ∈ wordSet k u d := by
      rw [mem_wordSet]; simp; omega
    have mp {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ u.getD i 0 + 1) : (i, c) ∈ wordSet k u d :=
      mem_wordSet.mpr (.inr ⟨hi, .inl ⟨h1, h2⟩⟩)
    have mq {c : ℕ} (h1 : k + 1 ≤ c) (h2 : c ≤ 3 * k - 1 - u.getD i 0) : (i, c) ∈ wordSet k u d :=
      mem_wordSet.mpr (.inr ⟨hi, .inr ⟨h1, h2⟩⟩)
    -- The first vertices of the three branches at the letter.
    have m0 := ms (Nat.zero_le _)
    have m1 := mp le_rfl (by omega)
    have m2 := mq le_rfl (by omega)
    have m3 := ms (show 1 ≤ 2 * k by omega)
    have e12 : f (i, 0) = meet (pathOf k) (f (i, 1)) (f (i, k + 1)) := by
      rw [← meets _ m1 _ m2]; congr 1; simp [meet, pathOf, hk]
    have e13 : f (i, 0) = meet (pathOf k) (f (i, 1)) (f (i + 1, 0)) := by
      rw [← meets _ m1 _ m3]; congr 1; simp [meet]
    have e23 : f (i, 0) = meet (pathOf k) (f (i, k + 1)) (f (i + 1, 0)) := by
      rw [← meets _ m2 _ m3]; congr 1; simp [meet]
    have n1 : f (i, 1) ≠ f (i, 0) := fun e => by simpa using inj _ m1 _ m0 e
    have n2 : f (i, k + 1) ≠ f (i, 0) := fun e => by simpa using inj _ m2 _ m0 e
    have n3 : f (i + 1, 0) ≠ f (i, 0) := fun e => by simpa using inj _ m3 _ m0 e
    have b12 := fork_branch e12 n1 n2 (positive _) (positive _)
    have b13 := fork_branch e13 n1 n3 (positive _) (positive _)
    have b23 := fork_branch e23 n2 n3 (positive _) (positive _)
    have s1 := fork_spine e12 n1 n2
    have s2 := fork_spine (e12.trans (meet_comm _ _ _)) n2 n1
    have s3 := fork_spine (e13.trans (meet_comm _ _ _)) n3 n1
    -- The three branches as paths.
    have r := side_path (b := pathOf k) (g := fun h => f (i + 1 + h, 0)) (n := 2 * k - 1)
    have p := side_path (b := pathOf k) (g := fun h => f (i, 1 + h)) (n := u.getD i 0)
    have q := side_path (b := pathOf k) (g := fun h => f (i, k + 1 + h))
      (n := 2 * k - 2 - u.getD i 0)
    have r := fun start => r start (fun h hh => by
      have x := ms (show 1 + h ≤ 2 * k by omega)
      have y := ms (show 1 + (h + 1) ≤ 2 * k by omega)
      rw [← Nat.add_assoc] at x y
      exact ⟨by rw [← meets _ x _ y]; congr 1; simp [meet],
        fun e => by simpa using inj _ x _ y e⟩) _ le_rfl
    have p := fun start => p start (fun h hh => by
      have x := mp (show 1 ≤ 1 + h by omega) (by omega)
      have y := mp (show 1 ≤ 1 + (h + 1) by omega) (by omega)
      exact ⟨by rw [← meets _ x _ y]; congr 1; simp only [meet, pathOf]; grind,
        fun e => by simpa using inj _ x _ y e⟩) _ le_rfl
    have q := fun start => q start (fun h hh => by
      have x := mq (show k + 1 ≤ k + 1 + h by omega) (by omega)
      have y := mq (show k + 1 ≤ k + 1 + (h + 1) by omega) (by omega)
      exact ⟨by rw [← meets _ x _ y]; congr 1; simp only [meet, pathOf]; grind,
        fun e => by simpa using inj _ x _ y e⟩) _ le_rfl
    have r1 := mem_wordSet.mp (mem _ (ms (show 1 + (2 * k - 1) ≤ 2 * k by omega)))
    have p1 := mem_wordSet.mp (mem _ (mp (show 1 ≤ 1 + u.getD i 0 by omega) (by omega)))
    have q1 := mem_wordSet.mp (mem _ (mq (show k + 1 ≤ k + 1 + (2 * k - 2 - u.getD i 0) by omega)
      (by omega)))
    have t1 := mem_wordSet.mp (mem _ m1)
    have t2 := mem_wordSet.mp (mem _ m2)
    have t3 := mem_wordSet.mp (mem _ m3)
    simp only [Nat.add_zero, ← Nat.add_assoc] at r p q r1
    generalize f (i, 0) = z at *
    generalize f (i, 1) = x at *
    generalize f (i, k + 1) = y at *
    generalize f (i + 1, 0) = w at *
    generalize f (i + 1 + (2 * k - 1), 0) = w' at *
    generalize f (i, 1 + u.getD i 0) = x' at *
    generalize f (i, k + 1 + (2 * k - 2 - u.getD i 0)) = y' at *
    clear e12 e13 e23 n1 n2 n3 ms mp mq m0 m1 m2 m3 mem inj meets positive
    have hvz := hv z.1
    -- The rest of the spine is too long for a side path.
    have spine : w.2 = 0 := by
      by_contra side
      have := r side
      have := hv w.1
      simp only [pathOf] at *
      grind
    clear r r1
    have far : w.1 ≠ z.1 := fun e => s3.2.2 e spine
    simp only [branch, far, ite_false] at b13 b23 b12
    have hx : x.1 = z.1 := by by_contra e; simp [e] at b13
    have hy : y.1 = z.1 := by by_contra e; simp [e] at b23
    have p := p (s1.2.2 hx)
    have q := q (s2.2.2 hy)
    have x0 := s1.2.2 hx
    have y0 := s2.2.2 hy
    simp only [hx, hy, ite_true] at *
    rw [p.1] at p1
    rw [q.1] at q1
    generalize v.getD z.1 0 = c at *
    generalize u.getD i 0 = c' at *
    simp only [pathOf] at b12 p q
    refine ⟨by omega, by omega, ?_⟩
    split_ifs at b12 p q <;> omega
  have strict {i j : ℕ} (hij : i < j) (hj : j < u.length) : (f (i, 0)).1 < (f (j, 0)).1 := by
    induction j, hij using Nat.le_induction with
    | base => exact (key (by omega)).2.1
    | succ j hij ih => exact (ih (by omega)).trans (key (by omega)).2.1
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨(f (i, 0)).1, (key i.isLt).1⟩)
    fun i j hij => strict hij j.isLt, fun i => ?_⟩
  have := (key i.isLt).2.2
  change u[i.val] = v[(f (i.val, 0)).1]'(key i.isLt).1
  simpa [List.getD_eq_getElem?_getD, i.isLt, (key i.isLt).1] using this

/-! ### The whole sequence -/

abbrev TreeRun (k : ℕ) (S : LabelledTree 1 → Prop) (n m : ℕ) : Prop :=
  Run LabelledTree.size LabelledTree.Embeds (k + 1) S n m

/-- Stars with a path and k - 1, k - 2, …, k - 1 - r leaves. For each number of leaves the path is
as long as possible at first, so the time about doubles. -/
theorem exists_star_run {k : ℕ} : ∀ r, r + 3 < k → ∃ T, T + r + 3 = 2 ^ (r + 2) ∧
    TreeRun k (fun S => ∃ D t, k ≤ D + r + 1 ∧ 3 ≤ D ∧ 1 ≤ t ∧ S = star D t) 0 T := by
  have stage {T D : ℕ} (hD : 3 ≤ D) (hk : D < k) :
      TreeRun k (fun S => ∃ t, 1 ≤ t ∧ S = star D t) T (2 * T + (k - D)) := by
    refine ⟨fun s => star D (2 * T + (k - D) - s), fun s h1 h2 => ⟨⟨_, by omega, rfl⟩, ?_⟩,
      fun s t h1 h2 h3 => star_not_embeds_shorter (by omega)⟩
    exact (size_star_le _ _).trans (by omega)
  intro r
  induction r with
  | zero =>
    intro hk
    refine ⟨1, by norm_num, ?_⟩
    have run := stage (T := 0) (D := k - 1) (by omega) (by omega)
    rw [show 2 * 0 + (k - (k - 1)) = 1 by omega] at run
    exact run.mono fun S ⟨t, ht, e⟩ => ⟨k - 1, t, by omega, by omega, ht, e⟩
  | succ r ih =>
    intro hk
    obtain ⟨T, hT, run⟩ := ih (by omega)
    have next := stage (T := T) (D := k - 1 - (r + 1)) (by omega) (by omega)
    refine ⟨2 * T + (k - (k - 1 - (r + 1))), ?_, (run.append next ?_).mono ?_⟩
    · rw [show r + 1 + 2 = r + 2 + 1 by ring, pow_succ]
      omega
    · rintro _ _ ⟨D, t, hD, hD', ht, rfl⟩ ⟨t', _, rfl⟩
      refine star_not_embeds (B := k - 1 - (r + 1)) (by omega) ht (by omega) fun x hx side => ?_
      rw [mem_starSet] at hx
      simp only [id]
      omega
    · rintro S (⟨D, t, hD, hD', ht, e⟩ | ⟨t, ht, e⟩)
      exacts [⟨D, t, by omega, hD', ht, e⟩, ⟨_, t, by omega, by omega, ht, e⟩]

/-- A bad sequence of words on k ≥ 8 letters gives a bad sequence of unlabelled trees that is at
least as long. -/
theorem exists_trees_of_words {k m : ℕ} (hk : 8 ≤ k) (w : Fin m → List (Fin k))
    (bound : ∀ i, (w i).length ≤ i.val + 2) (bad : ∀ i j, i < j → ¬ (w i).Sublist (w j)) :
    ∃ l, m ≤ l ∧ ∃ T : Fin l → LabelledTree 1, (∀ i, (T i).size ≤ i.val + 1 + k) ∧
      ∀ i j, i < j → ¬ (T i).Embeds (T j) := by
  obtain ⟨P, hP, stars⟩ := exists_star_run (k := k) (k - 4) (by omega)
  have room : 7 * k + 1 ≤ P := by
    have : ∀ n, 8 * (n + 8) ≤ 2 ^ (n + 6) := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [show n + 1 + 6 = n + 6 + 1 by ring, pow_succ]; omega
    have := this (k - 8)
    rw [show k - 8 + 6 = k - 4 + 2 by omega] at this
    omega
  let word (i : ℕ) : List ℕ := if h : i < m then (w ⟨i, h⟩).map Fin.val else []
  have small (i j : ℕ) : (word i).getD j 0 < k := by
    simp only [word]
    split_ifs with h
    · rcases Nat.lt_or_ge j (w ⟨i, h⟩).length with hj | hj
      · simp [List.getD_eq_getElem?_getD, hj]
      · simp [List.getD_eq_getElem?_getD, hj]; omega
    · simp; omega
  have hk1 : 1 ≤ k := by omega
  let C := 2 * k + 1
  have hC : 0 < C := Nat.succ_pos _
  have words : TreeRun k (fun S => ∃ i e, S = wordTree k hk1 (word i) e) P (P + m * C) := by
    refine ⟨fun t => wordTree k hk1 (word ((t - P) / C)) (2 * k - (t - P) % C),
      fun t h1 h2 => ⟨⟨_, _, rfl⟩, ?_⟩, fun s t h1 h2 h3 h => ?_⟩
    · have hi : (t - P) / C < m := (Nat.div_lt_iff_lt_mul hC).mpr (by omega)
      refine (size_wordTree_le hk1 (small _) _).trans ?_
      have len : (word ((t - P) / C)).length ≤ (t - P) / C + 2 := by
        simp only [word, hi, dite_true, List.length_map]
        exact bound ⟨_, hi⟩
      have := Nat.mul_le_mul_right (2 * k + 1) len
      rw [Nat.add_mul] at this
      have := Nat.div_add_mod' (t - P) C
      have := Nat.mod_lt (t - P) hC
      simp only [C] at *
      omega
    · have hj : (t - P) / C < m := (Nat.div_lt_iff_lt_mul hC).mpr (by omega)
      rcases (Nat.div_le_div_right (c := C) (show s - P ≤ t - P by omega)).lt_or_eq with lt | same
      · refine bad ⟨_, lt.trans hj⟩ ⟨_, hj⟩ lt ?_
        have := sublist_of_embeds hk1 (small _) (small _) h
        simp only [word, hj, lt.trans hj, dite_true] at this
        obtain ⟨u, hu, e⟩ := List.sublist_map_iff.mp this
        rwa [List.map_injective_iff.mpr Fin.val_injective e]
      · dsimp only at h
        rw [same] at h
        refine wordTree_not_embeds_shorter hk1 _ ?_ h
        have := Nat.div_add_mod' (s - P) C
        have := Nat.div_add_mod' (t - P) C
        have := Nat.mod_lt (t - P) hC
        rw [same] at *
        simp only [C] at *
        omega
  obtain ⟨T, hT, badT⟩ := stars.append words (by
    rintro _ _ ⟨D, t, -, hD, ht, rfl⟩ ⟨i, e, rfl⟩
    refine star_not_embeds (B := 2) (by omega) ht (by omega) fun x _ _ => ?_
    simp only [pathOf]
    split_ifs <;> omega)
  refine ⟨P + m * C, ?_, fun i => T i, fun i => ?_, fun i j hij => ?_⟩
  · have := Nat.le_mul_of_pos_right m hC
    omega
  · exact (hT i (Nat.zero_le _) i.isLt).2.trans_eq (by ring)
  · exact badT i j (Nat.zero_le _) hij j.isLt

end Googology.ForestWord
