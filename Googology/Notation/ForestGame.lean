import Googology.Notation.CounterBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Sequences of forests of small trees

A forest is given by the numbers d, c, b and a of its trees with four, three, two and one vertices.
The trees are either all paths or all stars, and in both cases a tree has room for one tree that is
not larger and, on the vertices that remain, for single vertices. That gives an order on the
quadruples, and the question is how long a sequence can be in which forest t has at most t vertices
and no forest has a place in a later one.

After some steps only finitely many classes of forests are left, each with some of the numbers
fixed and the others free, and `CounterBounds` says how long a sequence in them can last. Before
that it is enough to look at the largest forests that are possible at a step, because a larger
forest excludes less. A search through these cases, which ends after 17 steps at the latest, shows
that a sequence that starts at step 6 has ended by the step finish 2 (finish 2 320), which is about
2^2^328.
-/

namespace Googology.ForestGame

open CounterRuns CounterBounds

/-- The numbers of trees with four, three, two and one vertices. -/
structure Forest where
  d : ℕ
  c : ℕ
  b : ℕ
  a : ℕ

/-- The number of vertices. -/
def Forest.size (u : Forest) : ℕ := 4 * u.d + 3 * u.c + 2 * u.b + u.a

/-- A tree has room for one tree that is not larger and for single vertices. So u has a place in v
if v has at least as many trees with four vertices, with three or more, and with two or more, and
at least as many vertices. -/
def Forest.fits (u v : Forest) : Bool :=
  u.d ≤ v.d && u.d + u.c ≤ v.d + v.c && u.d + u.c + u.b ≤ v.d + v.c + v.b && u.size ≤ v.size

/-- The forest u has a place in v. -/
def Fits (u v : Forest) : Prop := u.fits v

theorem fits_iff {u v : Forest} : Fits u v ↔ u.d ≤ v.d ∧ u.d + u.c ≤ v.d + v.c ∧
    u.d + u.c + u.b ≤ v.d + v.c + v.b ∧ u.size ≤ v.size := by
  simp [Fits, Forest.fits, and_assoc]

theorem Fits.trans {u v w : Forest} (h : Fits u v) (h' : Fits v w) : Fits u w := by
  rw [fits_iff] at *
  omega

/-- No forest of the list has a place in v. -/
def avoids (A : List Forest) (v : Forest) : Bool := A.all fun u => !u.fits v

theorem avoids_iff {A : List Forest} {v : Forest} : avoids A v ↔ ∀ u ∈ A, ¬ Fits u v := by
  simp [avoids, Fits]

/-! ## Classes with some numbers fixed -/

/-- The four numbers of a forest. -/
def Forest.nums (v : Forest) : Fin 4 → ℕ := ![v.d, v.c, v.b, v.a]

/-- The forests whose first numbers are the ones in the list. -/
def startsWith (p : List ℕ) : Set Forest :=
  {v | ∀ i : Fin 4, i.val < p.length → v.nums i = p.getD i 0}

/-- A class keeps its rank if its members are described by those of another class. -/
theorem rank_preimage {X Y : Type*} {size : X → ℕ} {embeds : X → X → Prop} {size' : Y → ℕ}
    {embeds' : Y → Y → Prop} (φ : Y → X) (hs : ∀ y, size (φ y) ≤ size' y)
    (he : ∀ x y, embeds (φ x) (φ y) → embeds' x y) : ∀ {d : ℕ} {S : Set X},
    Rank size embeds d S → Rank size' embeds' d (φ ⁻¹' S)
  | 0, _, h => fun x hx y hy => he x y (h _ hx _ hy)
  | d + 1, S, h => by
    intro x hx
    obtain ⟨L, hL, lower, cover⟩ := h _ hx
    refine ⟨L.map (φ ⁻¹' ·), by simpa using hL.trans (hs x), ?_, fun y hy no => ?_⟩
    · intro T hT
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hT
      exact rank_preimage φ hs he (lower B hB)
    · obtain ⟨B, hB, hyB⟩ := cover _ hy fun h => no (he _ _ h)
      exact ⟨_, List.mem_map_of_mem hB, hyB⟩

theorem rank_startsWith (p : List ℕ) :
    Rank Forest.size Fits (4 - p.length) (startsWith p) := by
  have card : ∀ n, (Finset.univ.filter fun i : Fin 4 => n ≤ i.val).card = 4 - n := fun n => by
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> rfl
    · rw [Finset.filter_false_of_mem fun i _ => by omega, Finset.card_empty]
      omega
  have h := rank_preimage (size' := Forest.size) (embeds' := Fits) Forest.nums (fun v => ?_)
    (fun u v h => ?_) (rank_tuples _ _ (fun i => p.getD i 0) (card p.length))
  · refine (Set.ext fun v => ?_ : startsWith p = _) ▸ h
    simp [startsWith]
  · simp only [Forest.nums, Fin.sum_univ_four, Forest.size, Matrix.cons_val]
    omega
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [Forest.nums, Matrix.cons_val] at h0 h1 h2 h3
    simp only [fits_iff, Forest.size]
    omega

/-- If a forest is excluded, the next number is less than its size. Otherwise it is free. -/
def split (A : List Forest) (p : List ℕ) (next : ℕ → List (List ℕ)) : List (List ℕ) :=
  match A with
  | [] => [p]
  | u :: _ => (List.range u.size).flatMap next

/-- Drop the classes in the list if v is excluded. -/
def only (A : List Forest) (v : Forest) (L : List (List ℕ)) : List (List ℕ) :=
  if avoids A v then L else []

/-- Classes that cover the forests that avoid A. A number is fixed as long as some forest of A
is not yet avoided because of the numbers before. -/
def classes (A : List Forest) : List (List ℕ) :=
  split A [] fun d => only A ⟨d, 0, 0, 0⟩ <|
    let A₁ := A.filter fun u => u.d ≤ d
    split A₁ [d] fun c => only A ⟨d, c, 0, 0⟩ <|
      let A₂ := A₁.filter fun u => u.d + u.c ≤ d + c
      split A₂ [d, c] fun b => only A ⟨d, c, b, 0⟩ <|
        split (A₂.filter fun u => u.d + u.c + u.b ≤ d + c + b) [d, c, b] fun a =>
          only A ⟨d, c, b, a⟩ [[d, c, b, a]]

theorem split_cover {A : List Forest} {p : List ℕ} {next : ℕ → List (List ℕ)} {v : Forest} {n : ℕ}
    (hp : v ∈ startsWith p) (hn : ∀ u ∈ A, n < u.size)
    (h : ∃ q ∈ next n, v ∈ startsWith q) : ∃ q ∈ split A p next, v ∈ startsWith q := by
  cases A with
  | nil => exact ⟨p, List.mem_singleton_self p, hp⟩
  | cons u A =>
    obtain ⟨q, hq, hv⟩ := h
    exact ⟨q, List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (hn u List.mem_cons_self), hq⟩, hv⟩

theorem classes_cover {A : List Forest} {v : Forest} (h : avoids A v) :
    ∃ p ∈ classes A, v ∈ startsWith p := by
  have avoid := avoids_iff.mp h
  have h := avoid
  simp only [fits_iff] at h
  have small {u : Forest} : u.d + u.c + u.b ≤ u.size := by
    rw [Forest.size]
    omega
  have hv : v.size = 4 * v.d + 3 * v.c + 2 * v.b + v.a := rfl
  have only_eq {u : Forest} (hu : Fits u v) (L : List (List ℕ)) : only A u L = L :=
    ite_eq_left (avoids_iff.mpr fun w hw e => avoid w hw (e.trans hu))
  refine split_cover (n := v.d) (fun i hi => absurd hi (by simp)) (fun u hu => ?_) ?_
  · have := h u hu
    have := small (u := u)
    omega
  rw [only_eq (fits_iff.mpr (by simp [Forest.size]; omega))]
  refine split_cover (n := v.c) (fun i hi => ?_) (fun u hu => ?_) ?_
  · fin_cases i <;> simp_all [Forest.nums]
  · simp only [List.mem_filter, decide_eq_true_eq] at hu
    have := h u hu.1
    have := small (u := u)
    omega
  rw [only_eq (fits_iff.mpr (by simp [Forest.size]; omega))]
  refine split_cover (n := v.b) (fun i hi => ?_) (fun u hu => ?_) ?_
  · fin_cases i <;> simp_all [Forest.nums]
  · simp only [List.mem_filter, decide_eq_true_eq] at hu
    have := h u hu.1.1
    have := small (u := u)
    omega
  rw [only_eq (fits_iff.mpr (by simp [Forest.size]))]
  refine split_cover (n := v.a) (fun i hi => ?_) (fun u hu => ?_) ?_
  · fin_cases i <;> simp_all [Forest.nums]
  · simp only [List.mem_filter, decide_eq_true_eq] at hu
    have := h u hu.1.1.1
    omega
  refine ⟨[v.d, v.c, v.b, v.a], ?_, fun i _ => by fin_cases i <;> rfl⟩
  rw [only_eq (fits_iff.mpr ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)]
  exact List.mem_singleton_self _

/-! ## The bound -/

/-- The bound for all games that are looked at. -/
def limit : ℕ := finish 2 (finish 2 320)

/-- Every run in S that starts at time n ends by the limit. -/
def Ends (n : ℕ) (S : Forest → Prop) : Prop := ∀ m, Run Forest.size Fits 0 S n m → m ≤ limit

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

/-- The classes that are left are few enough: at most two of them have two free numbers. If there
are two, the others are used up by time 320, and otherwise by time 2 ^ 320. -/
def few (n : ℕ) (A : List Forest) : Bool :=
  let L := (classes A).map List.length
  let t := 2 ^ L.count 3 * (n + L.count 4 + 1)
  L.all (fun l => 2 ≤ l && l ≤ 4) && (L.count 2 ≤ 1 && t ≤ 2 ^ 320 || L.count 2 ≤ 2 && t ≤ 321)

theorem iterate_le {k y t : ℕ} (h : k ≤ 1 ∧ y + 1 ≤ 2 ^ t ∨ k ≤ 2 ∧ y + 1 ≤ t + 1) :
    (finish 2)^[k] y ≤ finish 2 (finish 2 t) := by
  have mono {k k' y y' : ℕ} (hk : k ≤ k') (hy : y ≤ y') : (finish 2)^[k] y ≤ (finish 2)^[k'] y' :=
    iterate_le_iterate (finish_mono 2) (lt_finish 2) hk hy
  rcases h with ⟨h, hy⟩ | ⟨h, hy⟩
  · refine mono h (y' := finish 2 t) ?_
    have := finish_two t
    have : 2 ^ t ≤ 2 ^ t * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact mono h (y' := t) (by omega)

theorem ends_of_few {n : ℕ} {A : List Forest} (h : few n A) : Ends n (avoids A ·) := by
  intro m run
  simp only [few, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  obtain ⟨long, h⟩ := h
  let B := fun d => ((classes A).filter fun p => p.length = 4 - d).map startsWith
  have count (d : ℕ) : (B d).length = ((classes A).map List.length).count (4 - d) := by
    rw [List.length_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    exact congrArg _ (List.filter_congr fun p _ => by rw [Function.comp, beq_eq_decide])
  have le := end_le_total (D := 3) _ n _ (fun d => if d < 3 then B d else []) rfl
    (fun d T hT => ?_) (fun v hv => ?_) run
  · refine le.trans ?_
    have t := iterate_finish_one ((finish 0)^[(B 0).length] n) (B 1).length
    rw [iterate_finish_zero, count, count] at t
    rw [← t] at h
    change (finish 2)^[(B 2).length] ((finish 1)^[(B 1).length] ((finish 0)^[(B 0).length] n)) ≤ _
    rw [iterate_finish_zero, count, count, count]
    generalize (finish 1)^[_] _ = y at h ⊢
    exact iterate_le h
  · split_ifs at hT with hd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
      have hp : p.length = 4 - d := by simpa using (List.mem_filter.mp hp).2
      have := rank_startsWith p
      rw [hp, show 4 - (4 - d) = d by omega] at this
      exact ⟨hd, this⟩
    · simp at hT
  · obtain ⟨p, hp, hv⟩ := classes_cover hv
    have := long p hp
    refine ⟨4 - p.length, startsWith p, ?_, hv⟩
    rw [ite_eq_left (by omega)]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by simp; omega⟩)

/-! ## The search -/

/-- All forests with at most n vertices. -/
def forests (n : ℕ) : List Forest :=
  (List.range (n / 4 + 1)).flatMap fun d => (List.range (n / 3 + 1)).flatMap fun c =>
    (List.range (n / 2 + 1)).flatMap fun b =>
      (List.range (n + 1 - (4 * d + 3 * c + 2 * b))).map fun a => ⟨d, c, b, a⟩

theorem mem_forests {n : ℕ} {v : Forest} (h : v.size ≤ n) : v ∈ forests n := by
  rw [Forest.size] at h
  simp only [forests, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨v.d, by omega, v.c, by omega, v.b, by omega, v.a, by omega, rfl⟩

/-- The next larger forests: one more vertex, or a single vertex joined to another tree. -/
def larger (v : Forest) : List Forest :=
  ⟨v.d, v.c, v.b, v.a + 1⟩ ::
    ((if 2 ≤ v.a then [⟨v.d, v.c, v.b + 1, v.a - 2⟩] else []) ++
      (if 1 ≤ v.b ∧ 1 ≤ v.a then [⟨v.d, v.c + 1, v.b - 1, v.a - 1⟩] else []) ++
      if 1 ≤ v.c ∧ 1 ≤ v.a then [⟨v.d + 1, v.c - 1, v.b, v.a - 1⟩] else [])

/-- Look for a proof that a run ends in time. Either only few classes are left, or it is enough to
look at what comes after each of the largest forests that are possible now. -/
def search : ℕ → ℕ → List Forest → Bool
  | 0, _, _ => false
  | k + 1, n, A => few n A ||
    let L := (forests n).filter (avoids A)
    let R := L.filter fun v => (larger v).all fun w => n < w.size || !avoids A w
    (L.all fun v => R.any v.fits) && R.all fun r => search k (n + 1) (r :: A)

theorem ends_of_search : ∀ {k n : ℕ} {A : List Forest}, n + k ≤ 320 → search k n A →
    Ends n (avoids A ·)
  | 0, _, _, _, h => by simp [search] at h
  | k + 1, n, A, hn, h => by
    rw [search, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
    rcases h with h | ⟨cover, h⟩
    · exact ends_of_few h
    rintro m ⟨x, hx, bad⟩
    rcases Nat.lt_or_ge n m with hm | hm
    swap
    · exact hm.trans ((by omega : n ≤ 320).trans ((lt_finish 2 320).trans (lt_finish 2 _)).le)
    obtain ⟨avoid, small⟩ := hx n le_rfl hm
    obtain ⟨r, hr, fits⟩ := List.any_eq_true.mp
      (cover (x n) (List.mem_filter.mpr ⟨mem_forests small, avoid⟩))
    refine ends_of_search (by omega) (h r hr) m ⟨x, fun t h1 h2 => ⟨?_, (hx t (by omega) h2).2⟩,
      fun s t h1 h2 h3 => bad s t (by omega) h2 h3⟩
    refine avoids_iff.mpr fun a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fun e => bad n t le_rfl h1 h2 (Fits.trans fits e)
    · exact avoids_iff.mp (hx t (by omega) h2).1 a ha

/-- Any forest may come first, with at most six vertices. -/
theorem ends_six : Ends 6 (avoids [] ·) :=
  ends_of_search (k := 17) (by decide) (by decide +kernel)

theorem finish_finish_lt {t n : ℕ} (h : 2 * (2 ^ t * (t + 2)) ≤ n) :
    finish 2 (finish 2 t) < 10 ^ n := by
  have two (y : ℕ) : finish 2 y < 2 ^ (2 * y + 2) := by
    have h1 := finish_two y
    have h2 : y + 2 ≤ 2 ^ (y + 2) := Nat.lt_two_pow_self.le
    have h3 : 2 ^ (2 * y + 2) = 2 ^ y * 2 ^ (y + 2) := by rw [← pow_add]; ring
    have := Nat.mul_le_mul_left (2 ^ y) h2
    omega
  have := finish_two t
  exact (two _).trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans
    (Nat.pow_le_pow_left (by decide) _))

theorem limit_lt : limit < 10 ^ 10 ^ 100 := finish_finish_lt (by decide +kernel)

end Googology.ForestGame
