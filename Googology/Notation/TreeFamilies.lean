import Googology.Notation.CodeOrder
import Googology.Notation.CounterBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Bounds for sequences of unlabelled trees

A bad sequence of trees with bounded sizes is a game in which every tree excludes the later trees
that contain it. If a tree is replaced by a larger one, it excludes less. So a list of trees that
contain all the possible first trees gives a list of cases, and in each case the rest of the
sequence avoids one more tree (`Ends.step`). The possible first trees are few, and a search over
their codes finds a tree of the list for each of them.

After two or three trees the ones that are left belong to finitely many families with few
parameters, such as a path with k vertices or a root with three paths of a, b and c vertices. A
family with d parameters has rank d in the sense of `CounterBounds`, which bounds the rest of the
sequence (`Ends.of_families`).
-/

namespace Googology.TreeBounds

open Code CodeOrder CounterRuns CounterBounds

/-! ## A search for embeddings of small trees -/

/-- Take one branch out of a code. -/
def picks : Code → List (Code × Code)
  | leaf => []
  | cons a b => (a, b) :: (picks b).map fun p => (p.1, cons a p.2)

theorem rooted_of_mem_picks : ∀ {t : Code} {p : Code × Code}, p ∈ picks t →
    Rooted (cons p.1 p.2) t
  | leaf, _, h => by simp [picks] at h
  | cons a b, p, h => by
    rw [picks, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact Rooted.refl _
    · exact (Rooted.swap _ _ _).trans (Rooted.cons (Fits.refl a) (rooted_of_mem_picks hq))

mutual

/-- Look for an embedding, at most n branches deep. -/
def fits : ℕ → Code → Code → Bool
  | 0, _, _ => false
  | n + 1, s, t => rooted n s t || (picks t).any fun p => fits n s p.1

/-- Look for an embedding that takes the root to the root. -/
def rooted : ℕ → Code → Code → Bool
  | _, leaf, _ => true
  | 0, cons _ _, _ => false
  | n + 1, cons a s, t => (picks t).any fun p => fits n a p.1 && rooted n s p.2

end

theorem embeds_of_search : ∀ n s t, (fits n s t = true → Fits s t) ∧
    (rooted n s t = true → Rooted s t)
  | 0, s, t => ⟨fun h => by simp [fits] at h, fun h => by
      cases s with
      | leaf => exact Rooted.leaf t
      | cons a s => simp [rooted] at h⟩
  | n + 1, s, t => by
    constructor
    · intro h
      rw [fits, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with h | ⟨p, hp, h⟩
      · exact ((embeds_of_search n s t).2 h).fits
      · exact (((embeds_of_search n s p.1).1 h).branch p.2).trans (rooted_of_mem_picks hp).fits
    · intro h
      cases s with
      | leaf => exact Rooted.leaf t
      | cons a s =>
        rw [rooted, List.any_eq_true] at h
        obtain ⟨p, hp, h⟩ := h
        rw [Bool.and_eq_true] at h
        exact (Rooted.cons ((embeds_of_search n a p.1).1 h.1)
          ((embeds_of_search n s p.2).2 h.2)).trans (rooted_of_mem_picks hp)

/-- All codes with at most n vertices. -/
def codes : ℕ → List Code
  | 0 => []
  | n + 1 => leaf :: (codes n).flatMap fun a =>
      ((codes n).filter fun b => b.size + a.size ≤ n + 1).map (cons a)

theorem mem_codes : ∀ {n : ℕ} {t : Code}, t.size ≤ n → t ∈ codes n
  | 0, t, h => absurd t.size_pos (by omega)
  | n + 1, leaf, _ => List.mem_cons_self
  | n + 1, cons a b, h => by
    have ha := a.size_pos
    have hb := b.size_pos
    have h : b.size + a.size ≤ n + 1 := h
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, mem_codes (by omega),
      List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_codes (by omega), by simpa using h⟩, rfl⟩⟩)

/-! ## Excluded trees -/

/-- The trees that contain none of the trees in the list. -/
def Avoids (A : List Code) (t : Code) : Prop := ∀ a ∈ A, ¬ Fits a t

/-- Every run in S that starts at time n ends by time N. -/
def Ends (N n : ℕ) (S : Code → Prop) : Prop := ∀ m, Run size Fits 0 S n m → m ≤ N

/-- Each tree that is possible at time n is contained in a tree of the list R. -/
def Covers (n : ℕ) (A R : List Code) : Prop :=
  ∀ t ∈ codes n, (A.any fun a => fits (2 * n) a t) || (R.any fun r => fits (2 * n) t r)

instance (n : ℕ) (A R : List Code) : Decidable (Covers n A R) :=
  inferInstanceAs (Decidable (∀ t ∈ codes n, _))

/-- It is enough to bound what comes after a tree from the list. -/
theorem Ends.step {N n : ℕ} {A R : List Code} (hn : n ≤ N) (covers : Covers n A R)
    (h : ∀ r ∈ R, Ends N (n + 1) (Avoids (r :: A))) : Ends N n (Avoids A) := by
  rintro m ⟨x, hx, bad⟩
  rcases Nat.lt_or_ge n m with hm | hm
  swap
  · exact hm.trans hn
  obtain ⟨avoids, small⟩ := hx n le_rfl hm
  have := covers (x n) (mem_codes small)
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at this
  rcases this with ⟨a, ha, h⟩ | ⟨r, hr, hxr⟩
  · exact absurd ((embeds_of_search _ a _).1 h) (avoids a ha)
  · refine h r hr m ⟨x, fun t h1 h2 => ⟨?_, (hx t (by omega) h2).2⟩,
      fun s t h1 h2 h3 => bad s t (by omega) h2 h3⟩
    rintro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fun e => bad n t le_rfl h1 h2 (((embeds_of_search _ _ a).1 hxr).trans e)
    · exact (hx t (by omega) h2).1 a ha

/-! ## Families with finitely many parameters -/

/-- Trees with parameters, where larger parameters give larger trees. -/
structure Family where
  dim : ℕ
  code : (Fin dim → ℕ) → Code
  mono : ∀ u v, (∀ i, u i ≤ v i) → Fits (code u) (code v)

/-- The trees that are the same as one of the family, up to the order of the branches. The sum of
the parameters is at most the number of vertices. -/
def Family.trees (F : Family) : Set Code :=
  {t | ∃ u, (Fits t (F.code u) ∧ Fits (F.code u) t) ∧ ∑ i, u i ≤ t.size}

/-- A single tree. -/
def Family.single (t : Code) : Family := ⟨0, fun _ => t, fun _ _ _ => Fits.refl t⟩

theorem mem_single {t : Code} : t ∈ (Family.single t).trees :=
  ⟨Fin.elim0, ⟨Fits.refl t, Fits.refl t⟩,
    (Fintype.sum_empty (ι := Fin 0) _).trans_le (Nat.zero_le _)⟩

/-- A family with one parameter. -/
def Family.one (φ : ℕ → Code) (mono : ∀ {a a'}, a ≤ a' → Fits (φ a) (φ a')) : Family :=
  ⟨1, fun u => φ (u 0), fun _ _ h => mono (h 0)⟩

/-- A family with two parameters. -/
def Family.two (φ : ℕ → ℕ → Code)
    (mono : ∀ {a a' b b'}, a ≤ a' → b ≤ b' → Fits (φ a b) (φ a' b')) : Family :=
  ⟨2, fun u => φ (u 0) (u 1), fun _ _ h => mono (h 0) (h 1)⟩

/-- A family with three parameters. -/
def Family.three (φ : ℕ → ℕ → ℕ → Code) (mono : ∀ {a a' b b' c c'}, a ≤ a' → b ≤ b' → c ≤ c' →
    Fits (φ a b c) (φ a' b' c')) : Family :=
  ⟨3, fun u => φ (u 0) (u 1) (u 2), fun _ _ h => mono (h 0) (h 1) (h 2)⟩

theorem mem_one {φ : ℕ → Code} {mono} {t : Code} (a : ℕ) (h : Fits t (φ a) ∧ Fits (φ a) t)
    (small : a ≤ t.size) : t ∈ (Family.one φ mono).trees :=
  ⟨![a], h, (Fin.sum_univ_one _).trans_le small⟩

theorem mem_two {φ : ℕ → ℕ → Code} {mono} {t : Code} (a b : ℕ)
    (h : Fits t (φ a b) ∧ Fits (φ a b) t) (small : a + b ≤ t.size) :
    t ∈ (Family.two φ mono).trees :=
  ⟨![a, b], h, (Fin.sum_univ_two _).trans_le small⟩

theorem mem_three {φ : ℕ → ℕ → ℕ → Code} {mono} {t : Code} (a b c : ℕ)
    (h : Fits t (φ a b c) ∧ Fits (φ a b c) t) (small : a + b + c ≤ t.size) :
    t ∈ (Family.three φ mono).trees :=
  ⟨![a, b, c], h, (Fin.sum_univ_three _).trans_le small⟩

theorem rank_of_tuples {k : ℕ} {φ : (Fin k → ℕ) → Code}
    (mono : ∀ u v, (∀ i, u i ≤ v i) → Fits (φ u) (φ v)) : ∀ {d : ℕ} {A : Set (Fin k → ℕ)},
    Rank (fun u : Fin k → ℕ => ∑ i, u i) (fun u v => ∀ i, u i ≤ v i) d A →
    Rank size Fits d {t | ∃ u ∈ A, (Fits t (φ u) ∧ Fits (φ u) t) ∧ ∑ i, u i ≤ t.size}
  | 0, A, h => by
    rintro x ⟨u, hu, ⟨hx, -⟩, -⟩ y ⟨v, hv, ⟨-, hy⟩, -⟩
    exact (hx.trans (mono u v (h u hu v hv))).trans hy
  | d + 1, A, h => by
    rintro x ⟨u, hu, ⟨hx, -⟩, small⟩
    obtain ⟨L, hL, lower, cover⟩ := h u hu
    refine ⟨L.map fun B => {t | ∃ u ∈ B, (Fits t (φ u) ∧ Fits (φ u) t) ∧ ∑ i, u i ≤ t.size},
      by simpa using hL.trans small, ?_, ?_⟩
    · intro T hT
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hT
      exact rank_of_tuples mono (lower B hB)
    · rintro y ⟨v, hv, ⟨hy', hy⟩, hs⟩ no
      obtain ⟨B, hB, hvB⟩ := cover v hv fun le => no ((hx.trans (mono u v le)).trans hy)
      exact ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, v, hvB, ⟨hy', hy⟩, hs⟩

theorem Family.rank (F : Family) : Rank size Fits F.dim F.trees := by
  have h := rank_of_tuples F.mono (rank_tuples F.dim Finset.univ 0 (Finset.card_fin _))
  simpa [Family.trees] using h

/-- If only finitely many families are left, the bound for counters applies. -/
theorem Ends.of_families {N n : ℕ} {S : Code → Prop} (L : List Family) {D : ℕ}
    (cover : ∀ t, S t → ∃ F ∈ L, t ∈ F.trees) (dims : ∀ F ∈ L, F.dim < D)
    (h : total (fun d => (L.map Family.dim).count d) D n ≤ N) : Ends N n S := by
  intro m run
  refine (end_le_total _ n S (fun d => (L.filter fun F => F.dim = d).map Family.trees) rfl
    (fun d T hT => ?_) (fun t ht => ?_) run).trans ((total_mono le_rfl fun d _ => ?_).trans h)
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hT
    obtain ⟨hF, rfl⟩ : F ∈ L ∧ F.dim = d := by simpa using hF
    exact ⟨dims F ‹_›, F.rank⟩
  · obtain ⟨F, hF, h⟩ := cover t ht
    exact ⟨F.dim, F.trees, List.mem_map.mpr ⟨F, by simpa using hF, rfl⟩, h⟩
  · rw [List.length_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    exact le_of_eq (congrArg _ (List.filter_congr fun F _ => by
      rw [Function.comp, beq_eq_decide]))

/-! ## The common bound -/

/-- The common bound for all cases. -/
def limit : ℕ := finish 3 8

theorem le_limit {n : ℕ} (h : n ≤ 8) : n ≤ limit := h.trans (lt_finish 3 8).le

theorem iterate_finish_zero (t : ℕ) : ∀ n, (finish 0)^[n] t = t + n
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_finish_zero t n]
    rfl

theorem finish_one (t : ℕ) : finish 1 t = 2 * t + 1 := by
  rw [finish, iterate_finish_zero]
  omega

theorem iterate_finish_one (t : ℕ) : ∀ n, (finish 1)^[n] t + 1 = 2 ^ n * (t + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', finish_one, pow_succ]
    have := iterate_finish_one t n
    linarith

theorem finish_two (t : ℕ) : finish 2 t + 1 = 2 ^ t * (t + 2) := iterate_finish_one (t + 1) t

/-- At most six families with two parameters, forty with one, and 300 single trees. -/
theorem ends_two {n : ℕ} {S : Code → Prop} (hn : n ≤ 7) (L : List Family) (dims : List ℕ)
    (hL : L.map Family.dim = dims) (h : (∀ d ∈ dims, d < 3) ∧ dims.count 2 ≤ 6 ∧
      dims.count 1 ≤ 40 ∧ dims.count 0 ≤ 300)
    (cover : ∀ t, S t → ∃ F ∈ L, t ∈ F.trees) : Ends limit n S := by
  subst hL
  obtain ⟨dims, h⟩ := h
  refine Ends.of_families L cover (fun F hF => dims _ (List.mem_map_of_mem hF)) ?_
  have mono {d m m' t t' : ℕ} (hm : m ≤ m') (ht : t ≤ t') : (finish d)^[m] t ≤ (finish d)^[m'] t' :=
    iterate_le_iterate (finish_mono d) (lt_finish d) hm ht
  -- The first forty-odd lines are worth less than two iterations of the next rank from nine.
  have small : (finish 1)^[40] ((finish 0)^[300] 7) ≤ (finish 2)^[2] 9 := by
    have h0 := iterate_finish_zero 7 300
    generalize (finish 0)^[300] 7 = x at h0 ⊢
    have h1 := iterate_finish_one x 40
    generalize (finish 1)^[40] x = z at h1 ⊢
    have h2 : finish 2 9 + 1 = 2 ^ 9 * 11 := finish_two 9
    rw [Function.iterate_succ_apply' (finish 2) 1 9, Function.iterate_one]
    generalize finish 2 9 = y at h2
    have h3 := finish_two y
    generalize finish 2 y = w at h3 ⊢
    have h4 : 2 ^ 49 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ y ≤ 2 ^ y * (y + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  calc total (fun d => (L.map Family.dim).count d) 3 n
      ≤ (finish 2)^[6] ((finish 1)^[40] ((finish 0)^[300] 7)) :=
        mono h.1 (mono h.2.1 (mono h.2.2 hn))
    _ ≤ (finish 2)^[6] ((finish 2)^[2] 9) := mono le_rfl small
    _ = (finish 2)^[8] 9 := (Function.iterate_add_apply (finish 2) 6 2 9).symm

theorem ends_three {n : ℕ} {S : Code → Prop} (hn : n ≤ 8) (F : Family) (hF : F.dim = 3)
    (cover : ∀ t, S t → t ∈ F.trees) : Ends limit n S := by
  refine Ends.of_families (D := 4) [F] (fun t ht => ⟨F, List.mem_cons_self, cover t ht⟩)
    (fun G hG => by rw [List.mem_singleton.mp hG, hF]; decide) ?_
  rw [List.map_singleton, hF]
  exact finish_mono 3 hn

/-- Each step of rank two is at most one step of 3↑↑. -/
theorem limit_lt : limit < arrow3 2 10 := by
  have step {x j : ℕ} (h : 2 * x + 2 ≤ arrow3 2 j) : 2 * finish 2 x + 2 ≤ arrow3 2 (j + 1) := by
    have h1 := finish_two x
    have h2 : x + 2 ≤ 2 ^ (x + 1) := Nat.lt_two_pow_self
    have h3 : 2 * 2 ^ (x + 1) * 2 ^ x = 2 ^ (2 * x + 2) := by rw [pow_add, pow_add, pow_mul']; ring
    have h4 : 2 ^ (2 * x + 2) ≤ 3 ^ (2 * x + 2) := Nat.pow_le_pow_left (by decide) _
    have h5 : 3 ^ (2 * x + 2) ≤ 3 ^ arrow3 2 j := Nat.pow_le_pow_right (by decide) h
    rw [arrow3_two_succ]
    nlinarith [Nat.mul_le_mul_left (2 ^ x) h2]
  have start : 2 * 9 + 2 ≤ arrow3 2 2 := by
    rw [arrow3_two_succ, arrow3_one_arg]
    decide
  have : 2 * _ + 2 ≤ arrow3 2 10 := step (step (step (step (step (step (step (step start)))))))
  change (finish 2)^[8] 9 < _
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

end Googology.TreeBounds
