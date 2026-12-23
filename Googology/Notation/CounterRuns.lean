import Googology.Notation.BinaryArrow
import Googology.Notation.DiagonalScale
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sublists

/-!
# Long bad sequences by counting down

A run from n to m chooses an object at each time t with n ≤ t < m. Its size is at most t plus a
fixed offset, and no object embeds into a later one. Put a counter in front of the objects of a
known run, and count down. For each value of the counter the whole run can be repeated, and it
starts later each time. So one counter iterates the length function, which is one step up in the
fast-growing hierarchy.

Tuples of natural numbers are nothing but counters. They give exactly the arrow recursion with base
two. In words, a block of zeros is a counter if the letter after it occurs equally often in all the
words that are compared. With three letters this happens on two scales. The ones between two twos
separate the counters of a level ω·s + r, and as r may be chosen anew each time the counters in
front change, s twos reach level ω·(s + 1).
-/

namespace Googology.CounterRuns

/-- Objects from S at the times from n to m - 1, of size at most the time plus o, none of which
embeds into a later one. -/
def Run {X : Type*} (size : X → ℕ) (embeds : X → X → Prop) (o : ℕ) (S : X → Prop) (n m : ℕ) :
    Prop :=
  ∃ x : ℕ → X, (∀ t, n ≤ t → t < m → S (x t) ∧ size (x t) ≤ t + o) ∧
    ∀ s t, n ≤ s → s < t → t < m → ¬ embeds (x s) (x t)

section General

variable {X Y : Type*} {size : X → ℕ} {embeds : X → X → Prop} {o : ℕ} {S T : X → Prop}

/-- A run may start at a later time, with the offset reduced by the delay. -/
theorem Run.shift {n m : ℕ} (h : Run size embeds o S n m) {o' d : ℕ} (hd : o ≤ o' + d) :
    Run size embeds o' S (n + d) (m + d) := by
  obtain ⟨x, hx, bad⟩ := h
  refine ⟨fun t => x (t - d), fun t h1 h2 => ?_, fun s t h1 h2 h3 =>
    bad _ _ (by omega) (by omega) (by omega)⟩
  have := hx (t - d) (by omega) (by omega)
  exact ⟨this.1, show size (x (t - d)) ≤ t + o' by omega⟩

theorem Run.mono {n m : ℕ} (h : Run size embeds o S n m) (hS : ∀ x, S x → T x) :
    Run size embeds o T n m := by
  obtain ⟨x, hx, bad⟩ := h
  exact ⟨x, fun t h1 h2 => ⟨hS _ (hx t h1 h2).1, (hx t h1 h2).2⟩, bad⟩

/-- One run after another, if nothing in the first embeds into anything in the second. -/
theorem Run.append {n m l : ℕ} (h : Run size embeds o S n m) (h' : Run size embeds o T m l)
    (no : ∀ x y, S x → T y → ¬ embeds x y) :
    Run size embeds o (fun x => S x ∨ T x) n l := by
  obtain ⟨x, hx, bad⟩ := h
  obtain ⟨y, hy, bad'⟩ := h'
  refine ⟨fun t => if t < m then x t else y t, fun t h1 h2 => ?_, fun s t h1 h2 h3 => ?_⟩
  · dsimp only
    split_ifs with h
    · exact ⟨.inl (hx t h1 h).1, (hx t h1 h).2⟩
    · exact ⟨.inr (hy t (by omega) h2).1, (hy t (by omega) h2).2⟩
  · dsimp only
    split_ifs with h h' h'
    · exact bad s t h1 h2 h'
    · exact no _ _ (hx s h1 h).1 (hy t (by omega) h3).1
    · omega
    · exact bad' s t (by omega) h2 h3

/-- The objects with a counter in front, below a bound on the counter. -/
def Counted (pair : ℕ → X → Y) (S : X → Prop) (A : ℕ) (z : Y) : Prop :=
  ∃ a < A, ∃ y, S y ∧ z = pair a y

/-- Repeat a run with the counter at A, and then go on with smaller counters. -/
theorem Run.count {size' : Y → ℕ} {embeds' : Y → Y → Prop} {pair : ℕ → X → Y} {o' : ℕ}
    (cost : ∀ a y, size' (pair a y) + o ≤ a + size y + o')
    (reflect : ∀ a a' y y', S y → S y' → embeds' (pair a y) (pair a' y') → a ≤ a' ∧ embeds y y')
    {A x m l : ℕ} (h : Run size embeds o S x m)
    (rest : Run size' embeds' o' (Counted pair S A) (m + A) l) :
    Run size' embeds' o' (Counted pair S (A + 1)) (x + A) l := by
  obtain ⟨y, hy, bad⟩ := h
  have first : Run size' embeds' o' (fun z => ∃ y, S y ∧ z = pair A y) (x + A) (m + A) := by
    refine ⟨fun t => pair A (y (t - A)), fun t h1 h2 => ?_, fun s t h1 h2 h3 e => ?_⟩
    · have := hy (t - A) (by omega) (by omega)
      have := cost A (y (t - A))
      exact ⟨⟨_, (hy (t - A) (by omega) (by omega)).1, rfl⟩,
        show size' (pair A (y (t - A))) ≤ t + o' by omega⟩
    · exact bad (s - A) (t - A) (by omega) (by omega) (by omega)
        (reflect _ _ _ _ (hy _ (by omega) (by omega)).1 (hy _ (by omega) (by omega)).1 e).2
  refine (first.append rest ?_).mono ?_
  · rintro _ _ ⟨y, hy, rfl⟩ ⟨a, ha, y', hy', rfl⟩ e
    exact absurd (reflect _ _ _ _ hy hy' e).1 (by omega)
  · rintro z (⟨y, hy, rfl⟩ | ⟨a, ha, y, hy, rfl⟩)
    · exact ⟨A, by omega, y, hy, rfl⟩
    · exact ⟨a, by omega, y, hy, rfl⟩

theorem Run.nil (n : ℕ) [Nonempty X] : Run size embeds o S n n :=
  ⟨fun _ => Classical.arbitrary X, fun _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩

end General

/-! ## Tuples -/

/-- With r + 1 coordinates a run from x lasts at least until 2 ↑ʳ (x + 2) - 3. -/
theorem exists_tuple_run : ∀ r x, ∃ m, arrow 2 r (x + 2) ≤ m + 3 ∧
    Run (fun u : Fin (r + 1) → ℕ => ∑ j, u j) (fun u v => ∀ j, u j ≤ v j) 0 (fun _ => True) x m
  | 0, x => by
    refine ⟨2 * x + 1, by simp only [arrow]; omega, fun t _ => 2 * x - t, fun t h1 h2 => ?_,
      fun s t h1 h2 h3 h => ?_⟩
    · simp; omega
    · have : 2 * x - s ≤ 2 * x - t := h 0
      omega
  | r + 1, x => by
    -- The counter takes the values x, x - 1, …, 0, and the j-th run starts at 2 ↑ʳ⁺¹ j - 2.
    have phases (A : ℕ) : ∀ j y, arrow 2 (r + 1) (j + 1) ≤ y + 2 → ∃ m,
        arrow 2 (r + 1) (j + 1 + (A + 1)) ≤ m + 3 ∧
        Run (fun u : Fin (r + 1 + 1) → ℕ => ∑ j, u j) (fun u v => ∀ j, u j ≤ v j) 0
          (Counted (fun a (u : Fin (r + 1) → ℕ) => (Fin.cons a u : Fin (r + 1 + 1) → ℕ))
            (fun _ => True) (A + 1)) (y + A) m := by
      have cost (a : ℕ) (u : Fin (r + 1) → ℕ) :
          ∑ j, (Fin.cons a u : Fin (r + 1 + 1) → ℕ) j + 0 ≤ a + ∑ j, u j + 0 := by
        rw [Fin.sum_cons]
      have reflect (a a' : ℕ) (u v : Fin (r + 1) → ℕ) (_ : True) (_ : True)
          (h : ∀ j, (Fin.cons a u : Fin (r + 1 + 1) → ℕ) j ≤ (Fin.cons a' v : _ → ℕ) j) :
          a ≤ a' ∧ ∀ j, u j ≤ v j := ⟨h 0, fun j => h j.succ⟩
      have step (j y : ℕ) (h : arrow 2 (r + 1) (j + 1) ≤ y + 2) :
          ∃ m, arrow 2 (r + 1) (j + 1 + 1) ≤ m + 3 ∧ Run (fun u : Fin (r + 1) → ℕ => ∑ j, u j)
            (fun u v => ∀ j, u j ≤ v j) 0 (fun _ => True) y m := by
        obtain ⟨m, hm, run⟩ := exists_tuple_run r y
        refine ⟨m, le_trans ?_ hm, run⟩
        rw [arrow_succ_succ]
        exact (binaryArrow_strict r).monotone h
      induction A with
      | zero =>
        intro j y h
        obtain ⟨m, hm, run⟩ := step j y h
        exact ⟨m, hm, run.count cost reflect (Run.nil m)⟩
      | succ A ih =>
        intro j y h
        obtain ⟨m, hm, run⟩ := step j y h
        obtain ⟨l, hl, rest⟩ := ih (j + 1) (m + 1) (by omega)
        refine ⟨l, by rwa [show j + 1 + (A + 1 + 1) = j + 1 + 1 + (A + 1) by ring], ?_⟩
        exact run.count cost reflect (by rwa [show m + (A + 1) = m + 1 + A by ring])
    obtain ⟨m, hm, run⟩ := phases x 0 0 (by rw [ArrowBases.arrow_one_arg])
    refine ⟨m, by rwa [show x + 2 = 0 + 1 + (x + 1) by ring], ?_⟩
    rw [Nat.zero_add] at run
    exact run.mono fun _ _ => trivial

/-- Conway and Guy's `n ↑ⁿ n` fits between the bounds of the run with n + 3 coordinates that
starts at one. -/
theorem diagonal_add_four_le (n : ℕ) : arrow n n n + 4 ≤ arrow 2 (n + 2) 3 := by
  have three (j : ℕ) : arrow 2 (j + 1) 3 = arrow 2 j 4 := by
    rw [show arrow 2 (j + 1) 3 = arrow 2 j (arrow 2 (j + 1) 2) from arrow_succ_succ 2 j 2,
      ArrowBases.arrow_two_two]
  have four : ∀ j, 2 * j + 8 ≤ arrow 2 j 4 := by
    intro j
    induction j with
    | zero => simp [arrow]
    | succ j ih =>
      rw [show arrow 2 (j + 1) 4 = arrow 2 j (arrow 2 (j + 1) 3) from arrow_succ_succ 2 j 3, three]
      have := binaryArrow_rank_mono (arrow 2 j 4) (Nat.zero_le j)
      simp only [arrow] at this
      omega
  rcases Nat.lt_or_ge n 2 with h | h
  · have value : arrow n n n ≤ 1 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · simp [arrow]
      · rw [ArrowBases.arrow_one_arg]
    have := four (n + 1)
    rw [three]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have change := DiagonalScale.mul_arrow_add_le h k (k + 2)
    have base := ArrowBases.two_mul_arrow3_succ_le k (k + 2 + (k + 2))
    have twice := Nat.mul_le_mul_right (arrow (k + 2) (k + 2) (k + 2)) h
    have room : k + 2 + (k + 2) + 2 ≤ arrow 2 (k + 2 + 1) 3 := by
      have := four (k + 2)
      rw [three]
      omega
    have last := (binaryArrow_strict (k + 2)).monotone room
    rw [three (k + 2 + 1), arrow_succ_succ 2 (k + 2) 3]
    omega

/-- With n + 3 coordinates and the sum of tuple i at most i, bad sequences outlast `n ↑ⁿ n`. -/
theorem exists_bad_tuples (n : ℕ) : ∃ m, arrow n n n ≤ m ∧ ∃ u : Fin m → Fin (n + 3) → ℕ,
    (∀ i, ∑ j, u i j ≤ i.val + 1) ∧ ∀ i j, i < j → ¬ (∀ s, u i s ≤ u j s) := by
  obtain ⟨m, hm, u, hu, bad⟩ := exists_tuple_run (n + 2) 1
  have := (diagonal_add_four_le n).trans hm
  exact ⟨m - 1, by omega, fun i => u (i + 1), fun i => (hu _ (by omega) (by omega)).2,
    fun i j h => bad _ _ (by omega) (Nat.succ_lt_succ h) (by omega)⟩

/-! ## Words -/

/-- Words in the letters 0, 1, 2, …, compared as subsequences, with length as size. -/
abbrev WordRun (o : ℕ) (S : List ℕ → Prop) (n m : ℕ) : Prop :=
  Run List.length List.Sublist o S n m

/-- A block of a zeros, the letter one, and then y. -/
def zeros (a : ℕ) (y : List ℕ) : List ℕ := List.replicate a 0 ++ 1 :: y

/-- r zero blocks in front of a word from Z. -/
def Blocks (Z : List ℕ → Prop) : ℕ → List ℕ → Prop
  | 0, w => Z w
  | r + 1, w => ∃ a y, Blocks Z r y ∧ w = zeros a y

/-- The words with s twos, in the letters 0, 1, 2, whose last part is a block of zeros. -/
def Tail : ℕ → List ℕ → Prop
  | 0, w => ∃ a, w = List.replicate a 0
  | s + 1, w => ∃ r y, Blocks (Tail s) r y ∧ w = 2 :: y

/-- The letter b does not fit in front of a word of S within another word of S. -/
def Tight (b : ℕ) (S : List ℕ → Prop) : Prop := ∀ y y', S y → S y' → ¬ (b :: y).Sublist y'

theorem zeros_sublist {y y' : List ℕ} : ∀ {a a'}, (zeros a y).Sublist (zeros a' y') →
    (a ≤ a' ∧ y.Sublist y') ∨ (1 :: y).Sublist y'
  | 0, 0, h => .inl ⟨le_rfl, List.cons_sublist_cons.mp h⟩
  | a + 1, 0, h => by
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, _⟩
    · exact .inr ((List.sublist_append_right _ _).trans h)
    · simp [zeros, List.replicate_succ] at hr
  | 0, a' + 1, h => by
    rcases List.sublist_cons_iff.mp (show (zeros 0 y).Sublist (0 :: zeros a' y') from h)
      with h | ⟨r, hr, _⟩
    · exact (zeros_sublist h).imp_left fun h => ⟨Nat.zero_le _, h.2⟩
    · simp [zeros] at hr
  | a + 1, a' + 1, h => by
    have h : (0 :: zeros a y).Sublist (0 :: zeros a' y') := h
    exact (zeros_sublist (List.cons_sublist_cons.mp h)).imp_left fun h => ⟨by omega, h.2⟩

theorem Tight.zeros {S : List ℕ → Prop} (hS : Tight 1 S) {a a' : ℕ} {y y' : List ℕ}
    (hy : S y) (hy' : S y') (h : (zeros a y).Sublist (zeros a' y')) : a ≤ a' ∧ y.Sublist y' :=
  (zeros_sublist h).resolve_right (hS y y' hy hy')

theorem Tight.blocks {Z : List ℕ → Prop} (hZ : Tight 1 Z) : ∀ r, Tight 1 (Blocks Z r)
  | 0 => hZ
  | r + 1 => by
    rintro _ _ ⟨a, y, hy, rfl⟩ ⟨a', y', hy', rfl⟩ h
    have rest : (1 :: y).Sublist (CounterRuns.zeros a y) := List.sublist_append_right _ _
    rcases zeros_sublist (a := 0) h with h | h
    · exact Tight.blocks hZ r _ _ hy hy' (rest.trans h.2)
    · exact Tight.blocks hZ r _ _ hy hy' (rest.trans ((List.sublist_cons_self _ _).trans h))

/-- More zero blocks do not fit into fewer. -/
theorem Tight.not_sublist {Z : List ℕ → Prop} (hZ : Tight 1 Z) {r : ℕ} {w w' : List ℕ}
    (h : Blocks Z (r + 1) w) (h' : Blocks Z r w') : ¬ w.Sublist w' := by
  obtain ⟨a, y, hy, rfl⟩ := h
  exact fun e => hZ.blocks r _ _ hy h' ((List.sublist_append_right _ _).trans e)

theorem two_sublist_of_blocks {Z : List ℕ → Prop} {u : List ℕ} :
    ∀ {r w}, Blocks Z r w → (2 :: u).Sublist w → ∃ z, Z z ∧ (2 :: u).Sublist z
  | 0, w, hw, h => ⟨w, hw, h⟩
  | r + 1, _, ⟨a, y, hy, rfl⟩, h => by
    refine two_sublist_of_blocks hy ?_
    induction a with
    | zero =>
      rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, _⟩
      · exact h
      · simp at hr
    | succ a ih =>
      rcases List.sublist_cons_iff.mp (show (2 :: u).Sublist (0 :: zeros a y) from h)
        with h | ⟨r, hr, _⟩
      · exact ih h
      · simp at hr

theorem exists_suffix_of_blocks {Z : List ℕ → Prop} : ∀ {r w}, Blocks Z r w →
    ∃ z, Z z ∧ z.Sublist w
  | 0, w, hw => ⟨w, hw, List.Sublist.refl _⟩
  | r + 1, _, ⟨a, y, hy, rfl⟩ => by
    obtain ⟨z, hz, h⟩ := exists_suffix_of_blocks hy
    exact ⟨z, hz, h.trans ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))⟩

theorem tight_two : ∀ s, Tight 2 (fun w => ∃ r, Blocks (Tail s) r w)
  | 0 => by
    rintro w w' - ⟨r', hw'⟩ h
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := two_sublist_of_blocks hw' h
    exact absurd (List.eq_of_mem_replicate (h.subset List.mem_cons_self)) (by decide)
  | s + 1 => by
    rintro w w' ⟨r, hw⟩ ⟨r', hw'⟩ h
    obtain ⟨_, ⟨q', y', hy', rfl⟩, h⟩ := two_sublist_of_blocks hw' h
    obtain ⟨_, ⟨q, y, hy, rfl⟩, h'⟩ := exists_suffix_of_blocks hw
    exact tight_two s y y' ⟨q, hy⟩ ⟨q', hy'⟩ (h'.trans (List.cons_sublist_cons.mp h))

theorem tight_one : ∀ s, Tight 1 (Tail s)
  | 0 => by
    rintro w _ - ⟨a, rfl⟩ h
    exact absurd (List.eq_of_mem_replicate (h.subset List.mem_cons_self)) (by decide)
  | s + 1 => by
    rintro _ _ ⟨r, y, hy, rfl⟩ ⟨r', y', hy', rfl⟩ h
    rcases List.sublist_cons_iff.mp h with h | ⟨_, hr, _⟩
    · exact tight_two s y y' ⟨r, hy⟩ ⟨r', hy'⟩ ((List.sublist_cons_self _ _).trans h)
    · simp at hr

/-! ### How long the runs last

`Reaches o S f` says that S has a run that doubles the time, and a run from 4n to 4 f(n). The
factor four leaves room for the counter: with a counter at n the time inside the run is at least
3n, and doubling once brings it back above 4n. -/

structure Reaches (o : ℕ) (S : List ℕ → Prop) (f : ℕ → ℕ) : Prop where
  double : ∀ t, ∃ m, 2 * t ≤ m ∧ WordRun o S t m
  reach : ∀ n t, 1 ≤ n → 4 * n ≤ t → ∃ m, 4 * f n ≤ m ∧ WordRun o S t m

theorem reaches_zero : Reaches 0 (Tail 0) Nat.succ := by
  have run (t : ℕ) : WordRun 0 (Tail 0) t (2 * t + 1) := by
    refine ⟨fun s => List.replicate (2 * t - s) 0, fun s h1 h2 => ⟨⟨_, rfl⟩, ?_⟩,
      fun s s' h1 h2 h3 h => ?_⟩
    · simp only [List.length_replicate]; omega
    · have := h.length_le
      simp only [List.length_replicate] at this
      omega
  exact ⟨fun t => ⟨_, by omega, run t⟩, fun n t hn ht => ⟨_, by omega, run t⟩⟩

/-- One zero block is one more level of the hierarchy. -/
theorem Reaches.zeros {o : ℕ} {S : List ℕ → Prop} {f : ℕ → ℕ} (hS : Reaches o S f)
    (tight : Tight 1 S) (hf : ∀ n, n ≤ f n) :
    Reaches (o + 1) (fun w => ∃ a y, S y ∧ w = zeros a y) (fun n => f^[n] n) := by
  have cost (a : ℕ) (y : List ℕ) : (CounterRuns.zeros a y).length + o ≤ a + y.length + (o + 1) := by
    simp only [CounterRuns.zeros, List.length_append, List.length_replicate, List.length_cons]
    omega
  have reflect (a a' : ℕ) (y y' : List ℕ) (hy : S y) (hy' : S y')
      (h : (CounterRuns.zeros a y).Sublist (CounterRuns.zeros a' y')) := tight.zeros hy hy' h
  have forget {A : ℕ} : ∀ w, Counted CounterRuns.zeros S A w →
      ∃ a y, S y ∧ w = CounterRuns.zeros a y := fun _ ⟨a, _, h⟩ => ⟨a, h⟩
  -- With the counter counting down from A, there are A + 1 runs from S.
  have phases (A : ℕ) : ∀ n t, 1 ≤ n → 4 * n ≤ t → ∃ m, 4 * f^[A + 1] n ≤ m ∧
      WordRun (o + 1) (Counted CounterRuns.zeros S (A + 1)) (t + A) m := by
    induction A with
    | zero =>
      intro n t hn ht
      obtain ⟨m, hm, run⟩ := hS.reach n t hn ht
      exact ⟨m, hm, run.count (A := 0) cost reflect (Run.nil m)⟩
    | succ A ih =>
      intro n t hn ht
      obtain ⟨m, hm, run⟩ := hS.reach n t hn ht
      obtain ⟨l, hl, rest⟩ := ih (f n) (m + 1) (hn.trans (hf n)) (by omega)
      exact ⟨l, hl, run.count cost reflect (by rwa [show m + (A + 1) = m + 1 + A by ring])⟩
  constructor
  · intro t
    obtain ⟨m, hm, run⟩ := hS.double t
    exact ⟨m, hm, (run.count (A := 0) cost reflect (Run.nil m)).mono forget⟩
  · intro n t hn ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m, hm, run⟩ := hS.double (t - (k + 1))
    obtain ⟨l, hl, rest⟩ := phases k (k + 1) (m + 1) hn (by omega)
    refine ⟨l, hl, Run.mono (S := Counted CounterRuns.zeros S (k + 1 + 1)) ?_ forget⟩
    rw [show t = t - (k + 1) + (k + 1) by omega]
    exact run.count cost reflect (by rwa [show m + (k + 1) = m + 1 + k by ring])

theorem Reaches.blocks {o : ℕ} {Z : List ℕ → Prop} {f : ℕ → ℕ} (hZ : Reaches o Z f)
    (tight : Tight 1 Z) (hf : ∀ n, n ≤ f n) :
    ∀ r, Reaches (o + r) (Blocks Z r) (Wainer.rise f r)
  | 0 => hZ
  | r + 1 => (Reaches.blocks hZ tight hf r).zeros (tight.blocks r) (Wainer.le_rise hf r)

/-- If the number of zero blocks is free, choose it as large as the argument. This is the step to
the next limit level. -/
theorem Reaches.diagonal {o : ℕ} {Z : List ℕ → Prop} {f : ℕ → ℕ} (hZ : Reaches o Z f)
    (tight : Tight 1 Z) (hf : ∀ n, n ≤ f n) :
    Reaches o (fun w => ∃ r, Blocks Z r w) (fun n => Wainer.rise f n n) := by
  refine ⟨fun t => ?_, fun n t hn ht => ?_⟩
  · obtain ⟨m, hm, run⟩ := hZ.double t
    exact ⟨m, hm, run.mono fun w hw => ⟨0, hw⟩⟩
  · -- First n + 1 blocks, only to double the time, and then n blocks.
    obtain ⟨m, hm, run⟩ := (hZ.blocks tight hf (n + 1)).double (t - (n + 1))
    obtain ⟨l, hl, run'⟩ := (hZ.blocks tight hf n).reach n (m + 1) hn (by omega)
    refine ⟨l + n, by omega, ?_⟩
    have first := run.shift (o' := o) (d := n + 1) le_rfl
    have second := run'.shift (o' := o) (d := n) le_rfl
    rw [show t - (n + 1) + (n + 1) = t by omega] at first
    rw [show m + 1 + n = m + (n + 1) by ring] at second
    refine (first.append second fun _ _ => tight.not_sublist).mono ?_
    rintro w (hw | hw)
    exacts [⟨_, hw⟩, ⟨_, hw⟩]

/-- Words with s twos reach level ω·(s + 1). -/
theorem reaches_block : ∀ s, Reaches s (fun w => ∃ r, Blocks (Tail s) r w) (Wainer.block (s + 1))
  | 0 => reaches_zero.diagonal (tight_one 0) Nat.le_succ
  | s + 1 => by
    have ih := reaches_block s
    have add {n m : ℕ} (h : WordRun s (fun w => ∃ r, Blocks (Tail s) r w) n m) :
        WordRun (s + 1) (Tail (s + 1)) n m := by
      obtain ⟨x, hx, bad⟩ := h
      refine ⟨fun t => 2 :: x t, fun t h1 h2 => ?_, fun i j h1 h2 h3 h =>
        bad i j h1 h2 h3 (List.cons_sublist_cons.mp h)⟩
      obtain ⟨⟨r, hr⟩, len⟩ := hx t h1 h2
      exact ⟨⟨r, _, hr, rfl⟩, Nat.succ_le_succ len⟩
    have top : Reaches (s + 1) (Tail (s + 1)) (Wainer.block (s + 1)) :=
      ⟨fun t => (ih.double t).imp fun _ h => h.imp_right add,
        fun n t hn ht => (ih.reach n t hn ht).imp fun _ h => h.imp_right add⟩
    exact top.diagonal (tight_one (s + 1)) (Wainer.le_block (s + 1))

theorem lt_three_of_blocks : ∀ {s r w}, Blocks (Tail s) r w → ∀ a ∈ w, a < 3
  | 0, 0, _, ⟨_, rfl⟩, a, ha => by rw [List.eq_of_mem_replicate ha]; decide
  | s + 1, 0, _, ⟨r, y, hy, rfl⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · exact lt_three_of_blocks hy a ha
  | s, r + 1, _, ⟨b, y, hy, rfl⟩, a, ha => by
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; decide
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · exact lt_three_of_blocks hy a ha

/-! ### From the first word on

Friedman's words start with length two. To reach level ω² at k the run above needs a start near 5k.
The words before that use a letter from three on, which never comes back. -/

/-- Seventeen words with the letter three. -/
def opening : List (List ℕ) :=
  [[3, 3], [2, 0, 3], [3, 2, 2, 2], [2, 2, 1, 3, 0], [0, 0, 3, 1, 0, 2], [1, 2, 1, 2, 3, 1],
    [3, 2, 0, 0, 1, 1], [2, 3, 2, 0, 0, 2], [1, 3, 1, 1, 0, 2], [3, 1, 2, 0, 2, 1],
    [2, 2, 2, 1, 3, 2], [1, 1, 0, 3, 1, 2], [0, 3, 1, 0, 1, 0], [1, 2, 3, 2, 1, 0],
    [0, 3, 1, 0, 1, 2], [0, 2, 1, 1, 2, 3], [1, 1, 3, 2, 1, 0]]

/-- Words in k letters with a letter from three on. -/
def Early (k : ℕ) (w : List ℕ) : Prop := (∀ a ∈ w, a < k) ∧ ∃ a ∈ w, 3 ≤ a

theorem exists_early_run {k : ℕ} (hk : 4 ≤ k) : ∃ T, 5 * k ≤ T + 3 ∧ WordRun 2 (Early k) 0 T := by
  induction k, hk using Nat.le_induction with
  | base =>
    have good : ∀ t : Fin 17, (∀ a ∈ opening.getD t [], a < 4) ∧ (3 ∈ opening.getD t []) ∧
        (opening.getD t []).length ≤ t + 2 := by decide
    have bad : ∀ s t : Fin 17, s < t → ¬ (opening.getD s []).Sublist (opening.getD t []) := by
      decide +kernel
    exact ⟨17, by decide, fun t => opening.getD t [], fun t _ h =>
      ⟨⟨(good ⟨t, h⟩).1, 3, (good ⟨t, h⟩).2.1, le_rfl⟩, (good ⟨t, h⟩).2.2⟩,
      fun s t _ h h' => bad ⟨s, h.trans h'⟩ ⟨t, h'⟩ h⟩
  | succ k hk ih =>
    obtain ⟨T, hT, run⟩ := ih
    have next : WordRun 2 (fun w => ∃ a, w = k :: List.replicate a 0) T (2 * T + 2) := by
      refine ⟨fun t => k :: List.replicate (2 * T + 1 - t) 0, fun t h1 h2 => ⟨⟨_, rfl⟩, ?_⟩,
        fun s t h1 h2 h3 h => ?_⟩
      · simp only [List.length_cons, List.length_replicate]; omega
      · have := h.length_le
        simp only [List.length_cons, List.length_replicate] at this
        omega
    refine ⟨_, by omega, (run.append next ?_).mono ?_⟩
    · rintro w _ ⟨lt, a, ha, ge⟩ ⟨b, rfl⟩ h
      have := lt a ha
      rcases List.mem_cons.mp (h.subset ha) with h | h
      · omega
      · have := List.eq_of_mem_replicate h
        omega
    · rintro w (⟨lt, big⟩ | ⟨b, rfl⟩)
      · exact ⟨fun a ha => (lt a ha).trans (Nat.lt_succ_self k), big⟩
      · refine ⟨fun a ha => ?_, k, List.mem_cons_self, by omega⟩
        rcases List.mem_cons.mp ha with rfl | h
        · omega
        · have := List.eq_of_mem_replicate h
          omega

/-- With four or more letters, bad sequences of words outlast level ω². -/
theorem exists_bad_words {k : ℕ} (hk : 4 ≤ k) : ∃ m, Wainer.block k k ≤ m ∧
    ∃ w : Fin m → List (Fin k), (∀ i, (w i).length ≤ i.val + 2) ∧
      ∀ i j, i < j → ¬ (w i).Sublist (w j) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ k)
  obtain ⟨T, hT, early⟩ := exists_early_run hk
  -- s + 2 twos cost s + 2 letters in every word, two of which are free.
  obtain ⟨m, hm, main⟩ := (reaches_block (s + 2)).reach (s + 3) (T - s) (by omega) (by omega)
  have hm : 4 * Wainer.block (s + 3) (s + 3) ≤ m := hm
  have main := main.shift (o' := 2) (d := s) (by omega)
  rw [show T - s + s = T by omega] at main
  obtain ⟨x, hx, bad⟩ := (early.append main fun u v hu ⟨r, hv⟩ h => by
    obtain ⟨-, a, ha, big⟩ := hu
    exact absurd (lt_three_of_blocks hv a (h.subset ha)) (by omega)).mono
      (T := fun w => ∀ a ∈ w, a < s + 3) (by
        rintro w (⟨lt, -⟩ | ⟨r, hw⟩)
        · exact lt
        · exact fun a ha => (lt_three_of_blocks hw a ha).trans_le (by omega))
  have back (t : ℕ) (h : t < m + s) :
      ((x t).map (Fin.ofNat (s + 3))).map Fin.val = x t := by
    rw [List.map_map]
    exact (List.map_congr_left fun a ha =>
      Nat.mod_eq_of_lt ((hx t (Nat.zero_le t) h).1 a ha)).trans (List.map_id _)
  refine ⟨m + s, by omega, fun i => (x i).map (Fin.ofNat (s + 3)), fun i => ?_, fun i j hij h => ?_⟩
  · rw [List.length_map]
    exact (hx i (Nat.zero_le _) i.isLt).2
  · have := h.map Fin.val
    rw [back i i.isLt, back j j.isLt] at this
    exact bad i j (Nat.zero_le _) hij j.isLt this

end Googology.CounterRuns
