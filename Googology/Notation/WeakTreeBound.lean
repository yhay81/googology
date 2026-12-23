import Googology.Notation.SmallTrees
import Mathlib.Tactic.IntervalCases

/-!
# Kruskal's weak tree function at three

The first tree of the sequence has at most four vertices, the second at most five, and so on. Each
tree is contained in one of a short list of trees, so it is enough to follow the lists. After a
first tree that is a path, a root with one branch of two leaves, or a root with a path of two
vertices and a leaf, at most one more step leaves families with at most three parameters. After a
root with three leaves the trees are binary, and that takes up to two more steps. In all cases the
sequence has ended at time finish 3 8, which is less than 3↑↑10.
-/

namespace Googology.TreeBounds

open Code CodeOrder CounterRuns CounterBounds

/-! ## A root with simple branches -/

/-- All branches at the root are of the form g n. -/
def Kids (g : ℕ → Code) : Code → Prop
  | leaf => True
  | cons a b => (∃ n, a = g n) ∧ Kids g b

theorem eq_star : ∀ {t : Code}, ¬ Fits (path 2) t → ∃ n, t = star n
  | leaf, _ => ⟨0, rfl⟩
  | cons leaf b, h => by
    obtain ⟨n, rfl⟩ := eq_star fun e => h (e.skip leaf)
    exact ⟨n + 1, rfl⟩
  | cons (cons a c) b, h => absurd (fits_cons (fits_cons (leaf_fits a) c) b) h

theorem eq_path : ∀ {t : Code}, ¬ Fits (star 2) t → ∃ n, t = path n
  | leaf, _ => ⟨0, rfl⟩
  | cons a leaf, h => by
    obtain ⟨n, rfl⟩ := eq_path fun e => h (e.branch leaf)
    exact ⟨n + 1, rfl⟩
  | cons a (cons b c), h => absurd (fits_pair (leaf_fits a) (leaf_fits b) c) h

theorem kids_star : ∀ {t : Code}, ¬ Fits (path 3) t → Kids star t
  | leaf, _ => trivial
  | cons a b, h => ⟨eq_star fun e => h (fits_cons e b), kids_star fun e => h (e.skip a)⟩

theorem kids_path : ∀ {t : Code}, ¬ Fits (up (star 2)) t → Kids path t
  | leaf, _ => trivial
  | cons a b, h => ⟨eq_path fun e => h (fits_cons e b), kids_path fun e => h (e.skip a)⟩

theorem kids_one {g : ℕ → Code} : ∀ {t : Code}, Kids g t → ¬ Fits (star 4) t →
    ∃ a b c, t = opt g a (opt g b (opt g c leaf))
  | leaf, _, _ => ⟨0, 0, 0, rfl⟩
  | cons _ leaf, ⟨⟨n, rfl⟩, _⟩, _ => ⟨n + 1, 0, 0, rfl⟩
  | cons _ (cons _ leaf), ⟨⟨n, rfl⟩, ⟨m, rfl⟩, _⟩, _ => ⟨n + 1, m + 1, 0, rfl⟩
  | cons _ (cons _ (cons _ leaf)), ⟨⟨n, rfl⟩, ⟨m, rfl⟩, ⟨l, rfl⟩, _⟩, _ =>
    ⟨n + 1, m + 1, l + 1, rfl⟩
  | cons a (cons b (cons c (cons d e))), _, h => absurd (Rooted.cons (leaf_fits a)
      (Rooted.cons (leaf_fits b) (Rooted.cons (leaf_fits c) (Rooted.cons (leaf_fits d)
        (Rooted.leaf e))))).fits h

section Branches

variable {g : ℕ → Code} (hg : Growing g)

include hg

theorem kids_two : ∀ {t : Code}, Kids g t → ¬ Fits (up (g 3)) t →
    ∃ a b c, Same t (reps (g 2) a (reps (g 1) b (reps (g 0) c leaf))) ∧ a + b + c ≤ t.size
  | leaf, _, _ => ⟨0, 0, 0, Same.refl _, Nat.zero_le _⟩
  | cons _ t, ⟨⟨n, rfl⟩, ht⟩, h => by
    obtain ⟨a, b, c, same, le⟩ := kids_two ht fun e => h (e.skip _)
    have hn : n < 3 := by
      by_contra! hn
      exact h (fits_cons (hg.mono 3 n hn) t)
    have pos := hg.size n
    have size : (cons (g n) t).size = t.size + (g n).size := rfl
    have same := Same.cons (g n) same
    interval_cases n
    · exact ⟨a, b, c + 1, same.trans ((cons_reps _ _ _ a).trans
        ⟨reps_mono _ (cons_reps _ _ _ b).1 a a le_rfl,
          reps_mono _ (cons_reps _ _ _ b).2 a a le_rfl⟩), by omega⟩
    · exact ⟨a, b + 1, c, same.trans (cons_reps _ _ _ a), by omega⟩
    · exact ⟨a + 1, b, c, same, by omega⟩

theorem kids_three : ∀ {t : Code}, Kids g t → ¬ Fits (pair (g 1) (g 1)) t →
    t = leaf ∨ ∃ a c, Same t (cons (g a) (star c)) ∧ a + c ≤ t.size
  | leaf, _, _ => .inl rfl
  | cons _ t, ⟨⟨n, rfl⟩, ht⟩, h => by
    have pos := hg.size n
    have size : (cons (g n) t).size = t.size + (g n).size := rfl
    rcases kids_three ht fun e => h (e.skip _) with rfl | ⟨a, c, same, le⟩
    · exact .inr ⟨n, 0, Same.refl _, by omega⟩
    have same := Same.cons (g n) same
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine .inr ⟨a, c + 1, ?_, by omega⟩
      have := same.trans (Same.swap _ _ _)
      rw [hg.zero] at this ⊢
      exact this
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine .inr ⟨n, c + 1, ?_, by omega⟩
      rwa [hg.zero] at same
    · exact absurd ((fits_pair (hg.mono 1 n hn) (hg.mono 1 a ha) _).trans same.2.fits) h

theorem kids_four : ∀ {t : Code}, Kids g t → ¬ Fits (pair (g 2) leaf) t →
    (∃ a, t = up (g a)) ∨ ∃ b c, Same t (reps (g 1) b (star c)) ∧ b + c ≤ t.size
  | leaf, _, _ => .inr ⟨0, 0, Same.refl _, Nat.zero_le _⟩
  | cons _ leaf, ⟨⟨n, rfl⟩, _⟩, _ => .inl ⟨n, rfl⟩
  | cons _ (cons x t), ⟨⟨n, rfl⟩, ht⟩, h => by
    have hn : n < 2 := by
      by_contra! hn
      exact h (fits_pair (hg.mono 2 n hn) (leaf_fits x) t)
    obtain ⟨b, c, same, le⟩ : ∃ b c, Same (cons x t) (reps (g 1) b (star c)) ∧
        b + c ≤ (cons x t).size := by
      rcases kids_four ht fun e => h (e.skip _) with ⟨a, e⟩ | low
      · obtain ⟨rfl, rfl⟩ := Code.cons.inj e
        have ha : a < 2 := by
          by_contra! ha
          exact h (fits_pair_swap (hg.mono 2 a ha) (leaf_fits _) _)
        have := hg.size a
        interval_cases a
        · refine ⟨0, 1, ?_, by simp only [Code.size]; omega⟩
          rw [hg.zero]
          exact Same.refl _
        · exact ⟨1, 0, Same.refl _, by simp only [Code.size]; omega⟩
      · exact low
    have pos := hg.size n
    have size : (cons (g n) (cons x t)).size = (cons x t).size + (g n).size := rfl
    have same := Same.cons (g n) same
    interval_cases n
    · refine .inr ⟨b, c + 1, ?_, by omega⟩
      have := same.trans (cons_reps _ _ _ b)
      rw [hg.zero] at this ⊢
      exact this
    · exact .inr ⟨b + 1, c, same, by omega⟩

theorem kids_five : ∀ {t : Code}, Kids g t → ¬ Fits (cons (g 1) (star 2)) t →
    (∃ a b, t = opt g a (opt g b leaf)) ∨ ∃ n, t = star n
  | leaf, _, _ => .inr ⟨0, rfl⟩
  | cons _ leaf, ⟨⟨n, rfl⟩, _⟩, _ => .inl ⟨n + 1, 0, rfl⟩
  | cons _ (cons _ leaf), ⟨⟨n, rfl⟩, ⟨m, rfl⟩, _⟩, _ => .inl ⟨n + 1, m + 1, rfl⟩
  | cons _ (cons _ (cons z t)), ⟨⟨n, rfl⟩, ⟨m, rfl⟩, ht⟩, h => by
    have big {k : ℕ} (hk : k ≠ 0) (x y r : Code) :
        Fits (cons (g 1) (star 2)) (cons (g k) (cons x (cons y r))) :=
      (Rooted.cons (hg.mono 1 k (by omega)) (Rooted.cons (leaf_fits x)
        (Rooted.cons (leaf_fits y) (Rooted.leaf r)))).fits
    obtain rfl : n = 0 := by
      by_contra hn
      exact h (big hn _ _ _)
    obtain rfl : m = 0 := by
      by_contra hm
      exact h ((big hm _ _ _).trans (Rooted.swap _ _ _).fits)
    have tail : ∃ k, cons z t = star k := by
      rcases kids_five ht fun e => h ((e.skip _).skip _) with ⟨a, b, e⟩ | done
      · have zero {x r : Code} {k : ℕ} (hx : cons z t = r)
            (hr : Same r (cons (g k) x)) : k = 0 := by
          by_contra hk
          refine h ((big hk (g 0) (g 0) x).trans ?_)
          rw [hx]
          exact ((Same.swap _ _ _).trans (Same.cons _ ((Same.swap _ _ _).trans
            (Same.cons _ ⟨hr.2, hr.1⟩)))).1.fits
        rcases a with _ | a <;> rcases b with _ | b
        · exact ⟨0, e⟩
        · obtain rfl := zero e (Same.refl _)
          exact ⟨1, by rw [e, opt, opt, hg.zero]; rfl⟩
        · obtain rfl := zero e (Same.refl _)
          exact ⟨1, by rw [e, opt, opt, hg.zero]; rfl⟩
        · obtain rfl := zero e (Same.refl _)
          obtain rfl := zero e (Same.swap _ _ _)
          exact ⟨2, by rw [e, opt, opt, hg.zero]; rfl⟩
      · exact done
    obtain ⟨k, hk⟩ := tail
    exact .inr ⟨k + 2, by rw [hk, hg.zero]; rfl⟩

/-- The five trees with five vertices that can come second, for a tree with simple branches. -/
def second (g : ℕ → Code) : List Code :=
  [star 4, up (g 3), pair (g 1) (g 1), pair (g 2) leaf, cons (g 1) (star 2)]

theorem ends_second {A : List Code} (kids : ∀ t, Avoids A t → Kids g t) :
    ∀ r ∈ second g, Ends limit 6 (Avoids (r :: A)) := by
  intro r hr
  have split {t : Code} (h : Avoids (r :: A) t) : ¬ Fits r t ∧ Kids g t :=
    ⟨h r List.mem_cons_self, kids t fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  simp only [second, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · refine ends_three (by decide) (.three (fun a b c => opt g a (opt g b (opt g c leaf)))
      fun h1 h2 h3 => (opt_mono hg (opt_mono hg (opt_mono hg (Rooted.refl _) _ _ h3) _ _ h2)
        _ _ h1).fits) rfl fun t ht => ?_
    obtain ⟨a, b, c, rfl⟩ := kids_one (split ht).2 (split ht).1
    refine mem_three a b c (Same.refl _).fits ?_
    have := size_opt hg leaf c
    have := size_opt hg (opt g c leaf) b
    have := size_opt hg (opt g b (opt g c leaf)) a
    omega
  · refine ends_three (by decide)
      (.three (fun a b c => reps (g 2) a (reps (g 1) b (reps (g 0) c leaf)))
      fun h1 h2 h3 => (reps_mono _ (reps_mono _ (reps_mono _ (Rooted.refl _) _ _ h3) _ _ h2)
        _ _ h1).fits) rfl fun t ht => ?_
    obtain ⟨a, b, c, same, small⟩ := kids_two hg (split ht).2 (split ht).1
    exact mem_three a b c same.fits small
  · refine ends_two (by decide) [.single leaf, .two (fun a c => cons (g a) (star c))
      fun h1 h2 => (Rooted.cons (hg.mono _ _ h1) (star_mono _ _ h2)).fits] [0, 2] rfl (by decide)
      fun t ht => ?_
    rcases kids_three hg (split ht).2 (split ht).1 with rfl | ⟨a, c, same, small⟩
    · exact ⟨_, .head _, mem_single⟩
    · exact ⟨_, .tail _ (.head _), mem_two a c same.fits small⟩
  · refine ends_two (by decide) [.one (fun a => up (g a)) fun h => fits_cons (hg.mono _ _ h) _,
      .two (fun b c => reps (g 1) b (star c))
        fun h1 h2 => (reps_mono _ (star_mono _ _ h2) _ _ h1).fits] [1, 2] rfl (by decide)
      fun t ht => ?_
    rcases kids_four hg (split ht).2 (split ht).1 with ⟨a, rfl⟩ | ⟨b, c, same, small⟩
    · refine ⟨_, .head _, mem_one a (Same.refl _).fits ?_⟩
      have := hg.size a
      simp only [up, size]
      omega
    · exact ⟨_, .tail _ (.head _), mem_two b c same.fits small⟩
  · refine ends_two (by decide) [.two (fun a b => opt g a (opt g b leaf))
        fun h1 h2 => (opt_mono hg (opt_mono hg (Rooted.refl _) _ _ h2) _ _ h1).fits,
      .one star fun h => (star_mono _ _ h).fits] [2, 1] rfl (by decide) fun t ht => ?_
    rcases kids_five hg (split ht).2 (split ht).1 with ⟨a, b, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨_, .head _, mem_two a b (Same.refl _).fits ?_⟩
      have := size_opt hg leaf b
      have := size_opt hg (opt g b leaf) a
      omega
    · exact ⟨_, .tail _ (.head _), mem_one n (Same.refl _).fits (by rw [size_star]; omega)⟩

end Branches

/-! ## A stem with leaves -/

theorem eq_stem_star : ∀ {t : Code}, ¬ Fits bent t → ∃ a b, t = stem a (star b)
  | leaf, _ => ⟨0, 0, rfl⟩
  | cons a leaf, h => by
    obtain ⟨m, n, rfl⟩ := eq_stem_star fun e => h (e.branch leaf)
    exact ⟨m + 1, n, rfl⟩
  | cons (cons x y) (cons b c), h =>
    absurd (fits_pair (fits_cons (leaf_fits x) y) (leaf_fits b) c) h
  | cons leaf (cons (cons x y) c), h =>
    absurd (fits_pair_swap (fits_cons (leaf_fits x) y) (leaf_fits leaf) c) h
  | cons leaf (cons leaf c), h => by
    obtain ⟨m, n, e⟩ := eq_stem_star fun e => h (e.skip leaf)
    cases m with
    | zero => exact ⟨0, n + 1, congrArg (cons leaf) e⟩
    | succ m =>
      obtain ⟨-, rfl⟩ := Code.cons.inj e
      exact ⟨0, 2, rfl⟩

theorem ends_bent : Ends limit 5 (Avoids [bent]) := by
  refine ends_two (by decide) [.two (fun a b => stem a (star b))
    fun h1 h2 => stem_mono (star_mono _ _ h2).fits _ _ h1] [2] rfl (by decide) fun t ht => ?_
  obtain ⟨a, b, rfl⟩ := eq_stem_star (ht _ List.mem_cons_self)
  refine ⟨_, .head _, mem_two a b (Same.refl _).fits ?_⟩
  rw [size_stem, size_star]
  omega

/-! ## Trees with at most two branches at every vertex -/

/-- Without a vertex with three branches there are three kinds of roots. -/
theorem binary_cases : ∀ {t : Code}, ¬ Fits (star 3) t →
    t = leaf ∨ (∃ a, t = up a) ∨ ∃ a b, t = pair a b
  | leaf, _ => .inl rfl
  | cons a leaf, _ => .inr (.inl ⟨a, rfl⟩)
  | cons a (cons b leaf), _ => .inr (.inr ⟨a, b, rfl⟩)
  | cons a (cons b (cons c d)), h => absurd (Rooted.cons (leaf_fits a)
      (Rooted.cons (leaf_fits b) (Rooted.cons (leaf_fits c) (Rooted.leaf d)))).fits h

theorem not_fits_up {r a : Code} (h : ¬ Fits r (up a)) : ¬ Fits r a := fun e => h (e.branch leaf)

theorem not_fits_pair {r a b : Code} (h : ¬ Fits r (pair a b)) : ¬ Fits r a ∧ ¬ Fits r b :=
  ⟨fun e => h (e.branch _), fun e => h ((e.branch leaf).skip a)⟩

/-- The trees of height less than n. -/
def low : ℕ → List Code
  | 0 => []
  | n + 1 => leaf :: ((low n).map up ++ (low n).flatMap fun a => (low n).map (pair a))

theorem mem_low : ∀ (n : ℕ) {t : Code}, ¬ Fits (star 3) t → ¬ Fits (path n) t → t ∈ low n
  | 0, t, _, h => absurd (leaf_fits t) h
  | n + 1, t, three, h => by
    rcases binary_cases three with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem
        (mem_low n (not_fits_up three) fun e => h (fits_cons e leaf))))
    · obtain ⟨ha, hb⟩ := not_fits_pair three
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a, mem_low n ha fun e => h (fits_cons e _), List.mem_map_of_mem
          (mem_low n hb fun e => h ((fits_cons e leaf).skip a))⟩))

theorem ends_low : Ends limit 6 (Avoids [path 4, star 3]) :=
  ends_two (by decide) ((low 4).map .single) (List.replicate 183 0) (by decide +kernel)
    (by decide +kernel) fun t ht =>
      ⟨_, List.mem_map_of_mem (mem_low 4 (ht _ (by simp)) (ht _ (by simp))), mem_single⟩

/-- A leaf, or a root with two branches of height at most one. -/
def tops : List Code := leaf :: ([0, 1, 2].flatMap fun a => [0, 1, 2].map fun b =>
  pair (star a) (star b))

theorem eq_stem_top : ∀ {t : Code}, ¬ Fits (star 3) t → ¬ Fits (pair (path 2) leaf) t →
    ∃ n, ∃ f ∈ tops, t = stem n f
  | leaf, _, _ => ⟨0, leaf, List.mem_cons_self, rfl⟩
  | cons a leaf, three, h => by
    obtain ⟨n, f, hf, rfl⟩ := eq_stem_top (not_fits_up three) (not_fits_up h)
    exact ⟨n + 1, f, hf, rfl⟩
  | cons a (cons b leaf), three, h => by
    obtain ⟨ha, hb⟩ := not_fits_pair three
    obtain ⟨n, rfl⟩ := eq_star fun e => h (fits_pair e (leaf_fits b) leaf)
    obtain ⟨m, rfl⟩ := eq_star fun e => h (fits_pair_swap e (leaf_fits _) leaf)
    have hn : n < 3 := by
      by_contra! hn
      exact ha (star_mono 3 n hn).fits
    have hm : m < 3 := by
      by_contra! hm
      exact hb (star_mono 3 m hm).fits
    refine ⟨0, _, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨n, ?_, List.mem_map.mpr
      ⟨m, ?_, rfl⟩⟩), rfl⟩ <;> simp <;> omega
  | cons a (cons b (cons c d)), three, _ => by
    rcases binary_cases three with h | ⟨a, h⟩ | ⟨a, b, h⟩ <;> cases h

theorem ends_top : Ends limit 6 (Avoids [pair (path 2) leaf, star 3]) := by
  refine ends_two (by decide) (tops.map fun f => .one (fun n => stem n f)
    fun h => stem_mono (Fits.refl _) _ _ h) (List.replicate 10 1) rfl (by decide) fun t ht => ?_
  obtain ⟨n, f, hf, rfl⟩ := eq_stem_top (ht _ (by simp)) (ht _ (by simp))
  exact ⟨_, List.mem_map_of_mem hf, mem_one n (Same.refl _).fits (by rw [size_stem]; omega)⟩

/-- A root with at most two paths, where zero stands for no path. -/
def node (p q : ℕ) : Code := opt path p (opt path q leaf)

theorem node_mono {p q p' q' : ℕ} (h : p ≤ p') (h' : q ≤ q') : Fits (node p q) (node p' q') :=
  (opt_mono growing_path (opt_mono growing_path (Rooted.refl _) _ _ h') _ _ h).fits

theorem size_node (p q : ℕ) : p + q ≤ (node p q).size := by
  have := size_opt growing_path leaf q
  have := size_opt growing_path (opt path q leaf) p
  rw [node]
  omega

theorem eq_stem_node : ∀ {t : Code}, ¬ Fits (star 3) t → ¬ Fits (pair (star 2) leaf) t →
    ∃ n p q, t = stem n (node p q)
  | leaf, _, _ => ⟨0, 0, 0, rfl⟩
  | cons a leaf, three, h => by
    obtain ⟨n, p, q, rfl⟩ := eq_stem_node (not_fits_up three) (not_fits_up h)
    exact ⟨n + 1, p, q, rfl⟩
  | cons a (cons b leaf), three, h => by
    obtain ⟨n, rfl⟩ := eq_path fun e => h (fits_pair e (leaf_fits b) leaf)
    obtain ⟨m, rfl⟩ := eq_path fun e => h (fits_pair_swap e (leaf_fits _) leaf)
    exact ⟨0, n + 1, m + 1, rfl⟩
  | cons a (cons b (cons c d)), three, _ => by
    rcases binary_cases three with h | ⟨a, h⟩ | ⟨a, b, h⟩ <;> cases h

theorem ends_stem_node : Ends limit 6 (Avoids [pair (star 2) leaf, star 3]) := by
  refine ends_three (by decide) (.three (fun n p q => stem n (node p q))
    fun h1 h2 h3 => stem_mono (node_mono h2 h3) _ _ h1) rfl fun t ht => ?_
  obtain ⟨n, p, q, rfl⟩ := eq_stem_node (ht _ (by simp)) (ht _ (by simp))
  refine mem_three n p q (Same.refl _).fits ?_
  have := size_node p q
  rw [size_stem]
  omega

/-- A stem that ends in a leaf or in two leaves. -/
def forks : List Family := [(Family.single leaf).stems, (Family.single (star 2)).stems]

theorem mem_forks {t : Code} (three : ¬ Fits (star 3) t) (h : ¬ Fits bent t) :
    ∃ F ∈ forks, t ∈ F.trees := by
  obtain ⟨a, b, rfl⟩ := eq_stem_star h
  have hb : b < 3 := by
    by_contra! hb
    exact three (stem_mono (star_mono 3 b hb).fits 0 a a.zero_le)
  interval_cases b
  · exact ⟨_, .head _, stem_mem_stems (mem_stems mem_single) a⟩
  · exact ⟨_, .head _, stem_mem_stems (up_mem_stems (mem_stems mem_single)) a⟩
  · exact ⟨_, .tail _ (.head _), stem_mem_stems (mem_stems mem_single) a⟩

theorem ends_up_bent : Ends limit 6 (Avoids [up bent, star 3]) := by
  refine ends_two (by decide) (.single leaf :: (forks.map .up ++
    forks.flatMap fun F => forks.map F.pair)) [0, 1, 1, 2, 2, 2, 2] rfl (by decide) fun t ht => ?_
  have three : ¬ Fits (star 3) t := ht _ (by simp)
  have h : ¬ Fits (up bent) t := ht _ (by simp)
  rcases binary_cases three with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨_, .head _, mem_single⟩
  · obtain ⟨F, hF, ha⟩ := mem_forks (not_fits_up three) fun e => h (fits_cons e _)
    exact ⟨_, .tail _ (List.mem_append_left _ (List.mem_map_of_mem hF)), mem_up ha⟩
  · obtain ⟨F, hF, ha⟩ := mem_forks (not_fits_pair three).1 fun e => h (fits_cons e _)
    obtain ⟨G, hG, hb⟩ := mem_forks (not_fits_pair three).2 fun e => h ((fits_cons e leaf).skip _)
    exact ⟨_, .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨F, hF, List.mem_map_of_mem hG⟩)), mem_pair ha hb⟩

/-! ## Combs: at every vertex at most one branch is more than a leaf -/

/-- A comb as a word. The letter true adds a root with an extra leaf, and false a root without. -/
def comb : List Bool → Code
  | [] => leaf
  | false :: w => up (comb w)
  | true :: w => pair (comb w) leaf

/-- The combs that do not contain the comb of a word. -/
def combs : List Bool → List Family
  | [] => []
  | false :: w => .single leaf ::
      ((combs w).map .up ++ (combs w).map fun F => F.pair (.single leaf))
  | true :: w => (Family.single leaf).stems ::
      (combs w).map fun F => (F.pair (.single leaf)).stems

theorem comb_cases {t : Code} (three : ¬ Fits (star 3) t) (h : ¬ Fits (pair (path 1) (path 1)) t) :
    t = leaf ∨ (∃ a, t = up a) ∨ ∃ a, t = pair a leaf ∨ t = pair leaf a := by
  rcases binary_cases three with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨a, rfl⟩)
  · cases a with
    | leaf => exact .inr (.inr ⟨b, .inr rfl⟩)
    | cons x y =>
      cases b with
      | leaf => exact .inr (.inr ⟨_, .inl rfl⟩)
      | cons z w => exact absurd (fits_pair (fits_cons (leaf_fits x) y)
          (fits_cons (leaf_fits z) w) leaf) h

theorem mem_combs : ∀ (w : List Bool) {t : Code}, ¬ Fits (star 3) t →
    ¬ Fits (pair (path 1) (path 1)) t → ¬ Fits (comb w) t → ∃ F ∈ combs w, t ∈ F.trees
  | [], t, _, _, h => absurd (leaf_fits t) h
  | false :: w, t, three, two, h => by
    rcases comb_cases three two with rfl | ⟨a, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨_, .head _, mem_single⟩
    · obtain ⟨F, hF, ha⟩ := mem_combs w (not_fits_up three) (not_fits_up two)
        fun e => h (fits_cons e leaf)
      exact ⟨_, .tail _ (List.mem_append_left _ (List.mem_map_of_mem hF)), mem_up ha⟩
    · obtain ⟨F, hF, ha⟩ := mem_combs w (not_fits_pair three).1 (not_fits_pair two).1
        fun e => h (fits_cons e _)
      exact ⟨_, .tail _ (List.mem_append_right _ (List.mem_map_of_mem hF)), mem_pair ha mem_single⟩
    · obtain ⟨F, hF, ha⟩ := mem_combs w (not_fits_pair three).2 (not_fits_pair two).2
        fun e => h ((fits_cons e leaf).skip _)
      exact ⟨_, .tail _ (List.mem_append_right _ (List.mem_map_of_mem hF)),
        mem_pair_swap ha mem_single⟩
  | true :: w, t, three, two, h => by
    rcases comb_cases three two with rfl | ⟨a, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨_, .head _, mem_stems mem_single⟩
    · obtain ⟨F, hF, ha⟩ := mem_combs (true :: w) (not_fits_up three) (not_fits_up two)
        (not_fits_up h)
      refine ⟨F, hF, ?_⟩
      rcases List.mem_cons.mp hF with rfl | hF
      · exact up_mem_stems ha
      · obtain ⟨G, -, rfl⟩ := List.mem_map.mp hF
        exact up_mem_stems ha
    · obtain ⟨F, hF, ha⟩ := mem_combs w (not_fits_pair three).1 (not_fits_pair two).1
        fun e => h (fits_pair e (leaf_fits _) leaf)
      exact ⟨_, .tail _ (List.mem_map_of_mem hF), mem_stems (mem_pair ha mem_single)⟩
    · obtain ⟨F, hF, ha⟩ := mem_combs w (not_fits_pair three).2 (not_fits_pair two).2
        fun e => h (fits_pair_swap e (leaf_fits _) leaf)
      exact ⟨_, .tail _ (List.mem_map_of_mem hF), mem_stems (mem_pair_swap ha mem_single)⟩
termination_by w t => (w.length, t.size)
decreasing_by all_goals simp_all [up, size, Prod.lex_def]

/-- The combs with six vertices. -/
def words : List (List Bool) :=
  [[false, false, false, false, false], [true, false, false, false], [false, true, false, false],
    [false, false, true, false], [false, false, false, true], [true, true, false],
    [true, false, true], [false, true, true]]

theorem ends_comb : Ends limit 6 (Avoids [pair (path 1) (path 1), star 3]) := by
  refine Ends.step (R := words.map comb) (le_limit (by decide)) (by decide +kernel) fun r hr => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  have dims : ∀ w ∈ words, (∀ d ∈ (combs w).map Family.dim, d < 3) ∧
      ((combs w).map Family.dim).count 2 ≤ 6 ∧ ((combs w).map Family.dim).count 1 ≤ 40 ∧
      ((combs w).map Family.dim).count 0 ≤ 300 := by decide +kernel
  exact ends_two (by decide) _ _ rfl (dims w hw) fun t ht =>
    mem_combs w (ht _ (by simp)) (ht _ (by simp)) (ht _ (by simp))

/-! ## Trees whose branches have at most two paths -/

theorem node_zero_left (q : ℕ) : node 0 q = path q := by cases q <;> rfl

theorem node_zero_right (p : ℕ) : node p 0 = path p := by cases p <;> rfl

theorem node_swap (p q : ℕ) : Same (node p q) (node q p) := by
  rcases p with _ | p <;> rcases q with _ | q
  · exact Same.refl _
  · exact Same.refl _
  · exact Same.refl _
  · exact Same.swap _ _ _

theorem eq_node {t : Code} (three : ¬ Fits (star 3) t) (h : ¬ Fits (up (star 2)) t) :
    ∃ p q, t = node p q := by
  rcases binary_cases three with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨0, 0, rfl⟩
  · obtain ⟨n, rfl⟩ := eq_path fun e => h (fits_cons e leaf)
    exact ⟨n + 1, 0, rfl⟩
  · obtain ⟨n, rfl⟩ := eq_path fun e => h (fits_cons e _)
    obtain ⟨m, rfl⟩ := eq_path fun e => h ((fits_cons e leaf).skip _)
    exact ⟨n + 1, m + 1, rfl⟩

/-- All roots with at most two paths. -/
def nodes : Family := .two node node_mono

/-- All paths. -/
def paths : Family := .one path path_mono

/-- The roots with a leaf and at most one more path. -/
def hooks : Family := .one (node 1) (node_mono le_rfl)

theorem mem_nodes (p q : ℕ) : node p q ∈ nodes.trees :=
  mem_two p q (Same.refl _).fits (size_node p q)

theorem mem_paths (n : ℕ) : path n ∈ paths.trees :=
  mem_one n (Same.refl _).fits (by rw [path_eq_stem, size_stem]; omega)

/-- The roots with two paths of less than k vertices. -/
def small (k : ℕ) : List Family :=
  (List.range k).flatMap fun p => (List.range k).map fun q => .single (node p q)

theorem mem_small {k p q : ℕ} (hp : p < k) (hq : q < k) : ∃ F ∈ small k, node p q ∈ F.trees :=
  ⟨_, List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, List.mem_map.mpr
    ⟨q, List.mem_range.mpr hq, rfl⟩⟩, mem_single⟩

theorem lt_of_not_path {k p q : ℕ} (h : ¬ Fits (path k) (node p q)) : p < k ∧ q < k := by
  constructor <;> by_contra! hk
  · exact h (node_zero_right k ▸ node_mono hk q.zero_le)
  · exact h (node_zero_left k ▸ node_mono p.zero_le hk)

/-- If the tree r leaves only the families in K for the two branches of a root, where neither is a
leaf, there are few families in all. -/
theorem ends_nodes {r : Code} (K : List Family)
    (h : ∀ p q b, b ≠ leaf → ¬ Fits r (pair (node p q) b) → ∃ F ∈ K, node p q ∈ F.trees)
    (dims : List ℕ) (hK : K.map Family.dim = dims)
    (few : (∀ d ∈ 0 :: 2 :: 2 :: dims.flatMap fun d => dims.map (d + ·), d < 3) ∧
      (0 :: 2 :: 2 :: dims.flatMap fun d => dims.map (d + ·)).count 2 ≤ 6 ∧
      (0 :: 2 :: 2 :: dims.flatMap fun d => dims.map (d + ·)).count 1 ≤ 40 ∧
      (0 :: 2 :: 2 :: dims.flatMap fun d => dims.map (d + ·)).count 0 ≤ 300) :
    Ends limit 7 (Avoids [r, up (up (star 2)), star 3]) := by
  subst hK
  refine ends_two le_rfl (.single leaf :: nodes.up :: (Family.single leaf).pair nodes ::
    K.flatMap fun F => K.map F.pair) _ ?_ few fun t ht => ?_
  · simp [List.map_flatMap, List.flatMap_map, Function.comp_def, Family.single, Family.up,
      Family.pair, nodes, Family.two]
  have three : ¬ Fits (star 3) t := ht _ (by simp)
  have two : ¬ Fits (up (up (star 2))) t := ht _ (by simp)
  have hr : ¬ Fits r t := ht _ (by simp)
  rcases binary_cases three with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨_, .head _, mem_single⟩
  · obtain ⟨p, q, rfl⟩ := eq_node (not_fits_up three) fun e => two (fits_cons e leaf)
    exact ⟨_, .tail _ (.head _), mem_up (mem_nodes p q)⟩
  · obtain ⟨ha, hb⟩ := not_fits_pair three
    obtain ⟨p, q, rfl⟩ := eq_node ha fun e => two (fits_cons e _)
    obtain ⟨p', q', rfl⟩ := eq_node hb fun e => two ((fits_cons e leaf).skip _)
    by_cases h1 : node p q = leaf
    · rw [h1]
      exact ⟨_, .tail _ (.tail _ (.head _)), mem_pair mem_single (mem_nodes p' q')⟩
    by_cases h2 : node p' q' = leaf
    · rw [h2]
      exact ⟨_, .tail _ (.tail _ (.head _)), mem_pair_swap mem_single (mem_nodes p q)⟩
    obtain ⟨F, hF, hp⟩ := h p q _ h2 hr
    obtain ⟨G, hG, hq⟩ := h p' q' _ h1 fun e => hr (e.trans (Same.swap _ _ _).1.fits)
    exact ⟨_, .tail _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨F, hF, List.mem_map_of_mem hG⟩))),
      mem_pair hp hq⟩

theorem path_one_fits : ∀ {b : Code}, b ≠ leaf → Fits (path 1) b
  | leaf, h => absurd rfl h
  | cons a b, _ => fits_cons (leaf_fits a) b

theorem ends_up_up : Ends limit 6 (Avoids [up (up (star 2)), star 3]) := by
  refine Ends.step (R := [path 5, pair (path 3) leaf, pair (path 2) (path 1),
    pair (star 2) (path 1), pair bent leaf, up (pair (path 2) leaf), up (pair (path 1) (path 1))])
    (le_limit (by decide)) (by decide +kernel) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ends_nodes (small 4) (fun p q b _ h => ?_) (List.replicate 16 0) rfl (by decide +kernel)
    have := lt_of_not_path fun e => h (fits_cons (a := path 4) e _)
    exact mem_small this.1 this.2
  · refine ends_nodes (small 3) (fun p q b _ h => ?_) (List.replicate 9 0) rfl (by decide +kernel)
    have := lt_of_not_path fun e => h (fits_pair e (leaf_fits b) leaf)
    exact mem_small this.1 this.2
  · refine ends_nodes (small 2) (fun p q b hb h => ?_) (List.replicate 4 0) rfl (by decide +kernel)
    have := lt_of_not_path fun e => h (fits_pair e (path_one_fits hb) leaf)
    exact mem_small this.1 this.2
  · refine ends_nodes [paths] (fun p q b hb h => ⟨_, .head _, ?_⟩) [1] rfl (by decide +kernel)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact node_zero_left q ▸ mem_paths q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact node_zero_right p ▸ mem_paths p
    exact absurd (fits_pair (node_mono hp hq) (path_one_fits hb) leaf) h
  · refine ends_nodes [paths, .single (star 2)] (fun p q b _ h => ?_) [1, 0] rfl
      (by decide +kernel)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨_, .head _, node_zero_left q ▸ mem_paths q⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨_, .head _, node_zero_right p ▸ mem_paths p⟩
    have big {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) : Fits bent (node p q) := node_mono hp hq
    have hp' : p < 2 := by
      by_contra! hp
      exact h (fits_pair (big hp hq) (leaf_fits b) leaf)
    have hq' : q < 2 := by
      by_contra! hq
      exact h (fits_pair ((big hq hp).trans (node_swap q p).fits.1) (leaf_fits b) leaf)
    obtain rfl : p = 1 := by omega
    obtain rfl : q = 1 := by omega
    exact ⟨_, .tail _ (.head _), mem_single⟩
  · refine ends_nodes (paths :: small 3) (fun p q b _ h => ?_) (1 :: List.replicate 9 0) rfl
      (by decide +kernel)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨_, .head _, node_zero_left q ▸ mem_paths q⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨_, .head _, node_zero_right p ▸ mem_paths p⟩
    have big {p q : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) : Fits (pair (path 2) leaf) (node p q) :=
      node_mono hp hq
    have hp' : p < 3 := by
      by_contra! hp
      exact h (fits_cons (big hp hq) _)
    have hq' : q < 3 := by
      by_contra! hq
      exact h (fits_cons ((big hq hp).trans (node_swap q p).fits.1) _)
    obtain ⟨F, hF, hmem⟩ := mem_small hp' hq'
    exact ⟨F, .tail _ hF, hmem⟩
  · refine ends_nodes [paths, hooks] (fun p q b _ h => ?_) [1, 1] rfl (by decide +kernel)
    have hpq : p < 2 ∨ q < 2 := by
      by_contra! hpq
      exact h (fits_cons (node_mono hpq.1 hpq.2 : Fits (node 2 2) _) _)
    have := size_node p q
    rcases hpq with hp | hq
    · interval_cases p
      · exact ⟨_, .head _, node_zero_left q ▸ mem_paths q⟩
      · exact ⟨_, .tail _ (.head _), mem_one q (Same.refl _).fits (by omega)⟩
    · interval_cases q
      · exact ⟨_, .head _, node_zero_right p ▸ mem_paths p⟩
      · exact ⟨_, .tail _ (.head _), mem_one p (node_swap p 1).fits (by omega)⟩

/-! ## All trees -/

theorem ends_binary : Ends limit 5 (Avoids [star 3]) := by
  refine Ends.step (R := [path 4, up (up (star 2)), up bent, pair (path 2) leaf,
    pair (star 2) leaf, pair (path 1) (path 1)]) (le_limit (by decide)) (by decide +kernel)
    fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ends_low, ends_up_up, ends_up_bent, ends_top, ends_stem_node, ends_comb]

theorem ends_all : Ends limit 4 (Avoids []) := by
  refine Ends.step (R := [path 3, up (star 2), bent, star 3]) (le_limit (by decide))
    (by decide +kernel) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Ends.step (le_limit (by decide)) (by decide +kernel)
      (ends_second growing_star fun t ht => kids_star (ht _ (by simp)))
  · exact Ends.step (le_limit (by decide)) (by decide +kernel)
      (ends_second growing_path fun t ht => kids_path (ht _ (by simp)))
  · exact ends_bent
  · exact ends_binary

/-- A bad sequence of unlabelled trees, where the first has at most four vertices, is shorter than
3↑↑10. -/
theorem length_lt {m : ℕ} (T : Fin m → LabelledTree 1) (bound : ∀ i, (T i).size ≤ i.val + 4)
    (bad : ∀ i j, i < j → ¬ (T i).Embeds (T j)) : m < arrow3 2 10 := by
  obtain ⟨t, size_eq, embeds⟩ := exists_codes T
  have run : Run size Fits 0 (Avoids []) 4 (m + 4) := by
    refine ⟨fun s => if h : s - 4 < m then t ⟨s - 4, h⟩ else leaf,
      fun s h1 h2 => ⟨by simp [Avoids], ?_⟩, fun r s h1 h2 h3 => ?_⟩ <;> beta_reduce
    · rw [dite_eq_left (by omega), size_eq]
      exact (bound _).trans (by dsimp only; omega)
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact fun e => bad _ _ (Fin.mk_lt_mk.mpr (by omega)) (embeds _ _ e)
  have := ends_all _ run
  have := limit_lt
  omega

end Googology.TreeBounds
