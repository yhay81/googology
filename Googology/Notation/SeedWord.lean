import Googology.Notation.RunWord

/-!
# A long seed word

With three letters, the words of `Googology.RunWord` need a beginning in which every block has a
letter that never returns. Friedman calls such a beginning a special sequence. We give one in
which the last such letter, 0, stands at position 319485.

After 36 letters we write runs of twos of lengths 13, 12, …, 1, separated by zeros. If one run
starts at position g, the next one starts at 2g + 2. So a block that starts inside a run reaches
the next run as soon as it has lost its own first letter, and a block that starts in the zeros
contains the whole next run. Every block has at most four runs, and comparing the lengths of these
runs excludes all embeddings.
-/

namespace Googology.SeedWord

open BlockWord RunWord

/-! ## Words with four runs -/

/-- The word 2ᵃ 0ᵇ 2ᵉ 0ᵈ. -/
def runs (a b e d : ℕ) : List (Fin 4) :=
  List.replicate a 2 ++ (List.replicate b 0 ++ (List.replicate e 2 ++ List.replicate d 0))

/-- A run followed by another letter either fits in the first run on the right, or some letter of
the run is sent beyond it. -/
theorem split_run {c d : Fin 4} (hd : d ≠ c) {R S : List (Fin 4)} : ∀ {n n' : ℕ},
    (List.replicate n c ++ d :: R).Sublist (List.replicate n' c ++ S) →
      n ≤ n' ∧ (d :: R).Sublist S ∨ ∃ m, (c :: (List.replicate m c ++ d :: R)).Sublist S
  | 0, 0, h => .inl ⟨le_rfl, by simpa using h⟩
  | n + 1, 0, h => .inr ⟨n, by simpa [List.replicate_succ] using h⟩
  | 0, n' + 1, h => by
    simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append,
      List.cons_sublist_cons'] at h
    rcases h with h | h
    · rcases split_run hd (n := 0) (n' := n') (by simpa using h) with h | h
      · exact .inl ⟨Nat.zero_le _, h.2⟩
      · exact .inr h
    · exact absurd h.1 hd
  | n + 1, n' + 1, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons_sublist_cons] at h
    rcases split_run hd h with h | h
    · exact .inl ⟨Nat.succ_le_succ h.1, h.2⟩
    · exact .inr h

/-- What an embedding of one word with four runs in another says about the lengths. -/
theorem runs_sublist {a b e d a' b' e' d' : ℕ} (hb : 0 < b)
    (h : (runs a b e d).Sublist (runs a' b' e' d')) :
    (a ≤ a' ∧ b ≤ b' ∧ e ≤ e' ∧ d ≤ d') ∨ (e = 0 ∧ a ≤ a') ∨
      e = 0 ∧ a ≤ a' + e' ∧ b ≤ d' := by
  have twos := h.count_le 2
  simp [runs, List.count_replicate] at twos
  obtain ⟨b, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  rw [runs, runs, List.replicate_succ, List.cons_append] at h
  rcases split_run h02 h with ⟨ha, h⟩ | ⟨m, h⟩
  · rcases Nat.eq_zero_or_pos e with he | he
    · exact .inr (.inl ⟨he, ha⟩)
    obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ (n := e),
      List.cons_append] at h
    rcases split_run h20 h with ⟨hb, h⟩ | ⟨m, h⟩
    · rw [← List.cons_append, ← List.replicate_succ] at h
      have h₁ := h.count_le 2
      have h₂ := h.count_le 0
      simp [List.count_replicate] at h₁ h₂
      exact .inl ⟨ha, hb, by omega, h₂⟩
    · rcases split_run h02 (n := 0) (by simpa using h) with ⟨-, h⟩ | ⟨m', h⟩
      · have := h.subset (show (2 : Fin 4) ∈ _ by simp)
        simp at this
      · have := h.subset (List.mem_cons_self)
        simp at this
  · have h : (List.replicate (m + 1) (2 : Fin 4) ++ 0 :: (List.replicate b 0 ++
        (List.replicate e 2 ++ List.replicate d 0))).Sublist
        ([] ++ (List.replicate e' 2 ++ List.replicate d' 0)) := by
      have none : (2 : Fin 4) ∉ List.replicate b' 0 := by simp
      rw [List.replicate_succ, List.cons_append, List.nil_append]
      obtain ⟨l₁, l₂, e, h₁, h₂⟩ := List.sublist_append_iff.mp h
      cases l₁ with
      | nil => rwa [e]
      | cons c l =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact absurd (h₁.subset (by simp [e.1])) none
    have h := cut_left h02 (by simp) h
    have h₂ := h.count_le 2
    have h₀ := h.count_le 0
    simp [List.count_replicate] at h₀ h₂
    exact .inr (.inr ⟨h₂, by omega, by omega⟩)

/-! ## The seed -/

/-- The first 36 letters and the beginning of the first run, after an unused letter. -/
def head : List (Fin 4) :=
  [0, 0, 1, 1, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 0, 0, 0]

/-- The position where the run of length 13 - m starts. -/
def runStart (m : ℕ) : ℕ := 39 * 2 ^ m - 2

/-- The last position of the letter 0. -/
def last : ℕ := 319485

theorem runStart_succ (m : ℕ) : runStart (m + 1) = 2 * runStart m + 2 := by
  have : 0 < 2 ^ m := by positivity
  simp only [runStart, pow_succ]
  omega

theorem runStart_ge (m : ℕ) : 37 ≤ runStart m := by
  have : 0 < 2 ^ m := by positivity
  simp only [runStart]
  omega

/-- The properties of an infinite word that we use. -/
structure IsSeed (x : ℕ → Fin 4) : Prop where
  head : ∀ n < 37, x n = head.getD n 0
  two : ∀ m < 13, ∀ n, runStart m ≤ n → n < runStart m + (13 - m) → x n = 2
  zero : ∀ m < 13, ∀ n, runStart m + (13 - m) ≤ n → n < runStart (m + 1) → x n = 0
  tail : ∀ n, last < n → n ≤ 2 * last → x n = 2

theorem map_range'_const {x : ℕ → Fin 4} {s k : ℕ} {c : Fin 4}
    (h : ∀ n, s ≤ n → n < s + k → x n = c) :
    (List.range' s k).map x = List.replicate k c := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun y hy => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range'_1] at hn
  exact h n hn.1 hn.2

theorem block_eq_runs {x : ℕ → Fin 4} {j a b e d : ℕ} (sum : a + b + e + d = j + 1)
    (ha : ∀ n, j ≤ n → n < j + a → x n = 2) (hb : ∀ n, j + a ≤ n → n < j + a + b → x n = 0)
    (he : ∀ n, j + a + b ≤ n → n < j + a + b + e → x n = 2)
    (hd : ∀ n, j + a + b + e ≤ n → n < j + a + b + e + d → x n = 0) :
    block x j = runs a b e d := by
  rw [block, ← sum, ← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1]
  simp only [List.map_append, runs, List.append_assoc]
  rw [map_range'_const ha, map_range'_const (s := j + a) hb,
    map_range'_const (s := j + (a + b)) (fun n h₁ h₂ => he n (by omega) (by omega)),
    map_range'_const (s := j + (a + b + e)) (fun n h₁ h₂ => hd n (by omega) (by omega))]

/-- The three shapes of a block from position 37 on: it starts in a run, it starts in the zeros
before another run, or it starts in the last zeros. Here t is the distance to the start of run m. -/
inductive Shape (j m t : ℕ) : List (Fin 4) → Prop
  | run (b : ℕ) (ht : t < 13 - m) (hb : runStart m + 1 - (13 - m) ≤ b) :
      Shape j m t (runs (13 - m - t) b (min (2 * t - 1) (12 - m)) (2 * t - (13 - m)))
  | zeros (hm : m < 12) (ht : 13 - m ≤ t) :
      Shape j m t (runs 0 (runStart (m + 1) - j) (12 - m) (2 * t - (13 - m)))
  | final (hm : m = 12) (ht : 1 ≤ t) : Shape j m t (runs 0 (last + 1 - j) (2 * j - last) 0)

theorem exists_shape {x : ℕ → Fin 4} (H : IsSeed x) {j : ℕ} (hj : 37 ≤ j) (hj' : j ≤ last) :
    ∃ m t, m < 13 ∧ j = runStart m + t ∧ j < runStart (m + 1) ∧ Shape j m t (block x j) := by
  have mono : StrictMono runStart := strictMono_nat_of_lt_succ fun m => by
    rw [runStart_succ]; omega
  obtain ⟨m, h₁, h₂⟩ := exists_between mono (show runStart 0 ≤ j from hj)
  have top : runStart 13 = last + 1 := by decide
  have hm : m < 13 := by
    by_contra h
    have := mono.monotone (show 13 ≤ m by omega)
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
  have g₁ := runStart_succ m
  have g₂ := runStart_succ (m + 1)
  have g₀ := runStart_ge m
  refine ⟨m, t, hm, rfl, h₂, ?_⟩
  by_cases ht : t < 13 - m
  · rcases Nat.eq_zero_or_pos t with rfl | ht₀
    · have e : block x (runStart m + 0) = runs (13 - m - 0) (runStart m + 1 - (13 - m))
          (min (2 * 0 - 1) (12 - m)) (2 * 0 - (13 - m)) :=
        block_eq_runs (by omega) (fun n _ _ => H.two m hm n (by omega) (by omega))
          (fun n _ _ => H.zero m hm n (by omega) (by omega)) (fun n _ _ => by omega)
          (fun n _ _ => by omega)
      rw [e]
      exact .run _ ht le_rfl
    · have e : block x (runStart m + t) = runs (13 - m - t) (runStart m + 2 - (13 - m))
          (min (2 * t - 1) (12 - m)) (2 * t - (13 - m)) :=
        block_eq_runs (by omega) (fun n _ _ => H.two m hm n (by omega) (by omega))
          (fun n _ _ => H.zero m hm n (by omega) (by omega))
          (fun n _ _ => H.two (m + 1) (by omega) n (by omega) (by omega))
          (fun n _ _ => H.zero (m + 1) (by omega) n (by omega) (by omega))
      rw [e]
      exact .run _ ht (by omega)
  · rcases (show m ≤ 12 by omega).eq_or_lt with rfl | hm'
    · have e : block x (runStart 12 + t) = runs 0 (last + 1 - (runStart 12 + t))
          (2 * (runStart 12 + t) - last) 0 := by
        rw [show 12 + 1 = 13 from rfl, top] at g₁ h₂
        exact block_eq_runs (by omega) (fun n _ _ => by omega)
          (fun n _ _ => H.zero 12 hm n (by omega) (by
            rw [show 12 + 1 = 13 from rfl, top]; omega))
          (fun n _ _ => H.tail n (by omega) (by omega)) (fun n _ _ => by omega)
      rw [e]
      exact .final rfl (by omega)
    · have e : block x (runStart m + t) = runs 0 (runStart (m + 1) - (runStart m + t))
          (12 - m) (2 * t - (13 - m)) :=
        block_eq_runs (by omega) (fun n _ _ => by omega)
          (fun n _ _ => H.zero m hm n (by omega) (by omega))
          (fun n _ _ => H.two (m + 1) (by omega) n (by omega) (by omega))
          (fun n _ _ => H.zero (m + 1) (by omega) n (by omega) (by omega))
      rw [e]
      exact .zeros hm' (by omega)

/-- The first 72 letters. -/
def firstLetters : ℕ → Fin 4 := fun n =>
  if n < 37 then head.getD n 0 else if n < 50 then 2 else 0

/-- Only as many letters of a run can be used as the embedded word is long. -/
theorem shorten_run {w A B : List (Fin 4)} {n : ℕ} {c : Fin 4}
    (h : w.Sublist (A ++ (List.replicate n c ++ B))) {N : ℕ} (hN : w.length ≤ N) :
    w.Sublist (A ++ (List.replicate N c ++ B)) := by
  obtain ⟨u, v, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp h
  obtain ⟨u', v', rfl, h₃, h₄⟩ := List.sublist_append_iff.mp h₂
  refine h₁.append (List.Sublist.append ?_ h₄)
  obtain ⟨k, hk, rfl⟩ := List.sublist_replicate_iff.mp h₃
  simp only [List.length_append, List.length_replicate] at hN
  exact List.replicate_sublist_replicate _ |>.mpr (by omega)

theorem IsSeed.start_block {x : ℕ → Fin 4} (H : IsSeed x) {i : ℕ} (hi : i < 37) :
    block x i = block firstLetters i := by
  refine List.map_congr_left fun n hn => ?_
  rw [List.mem_range'_1] at hn
  have g₁ : runStart (0 + 1) = 76 := by decide
  unfold firstLetters
  by_cases h₁ : n < 37
  · rw [ite_eq_left h₁, H.head n h₁]
  · rw [ite_eq_right h₁]
    by_cases h₂ : n < 50
    · rw [ite_eq_left h₂]
      exact H.two 0 (by decide) n (show 37 ≤ n by omega) (show n < 37 + 13 by omega)
    · rw [ite_eq_right h₂]
      exact H.zero 0 (by decide) n (show 37 + 13 ≤ n by omega) (by omega)

/-- No block from the start embeds in a word with one of the three shapes. -/
theorem start_not_sublist {i j m t : ℕ} {w : List (Fin 4)} (hi : 0 < i) (hi' : i < 37)
    (hm : m < 13) (hw : Shape j m t w) : ¬(block firstLetters i).Sublist w := by
  have len : (block firstLetters i).length ≤ 37 := by
    simp only [block, List.length_map, List.length_range']
    omega
  intro h
  cases hw with
  | run b ht hb =>
    have check : ∀ i < 37, 0 < i → ∀ m < 13, ∀ t < 13 - m, ¬(block firstLetters i).Sublist
        (runs (13 - m - t) 37 (min (2 * t - 1) (12 - m)) (2 * t - (13 - m))) := by
      decide +kernel
    exact check i hi' hi m hm t ht (shorten_run h len)
  | zeros hm' ht =>
    have check : ∀ i < 37, 0 < i → ∀ m < 12, ¬(block firstLetters i).Sublist
        (runs 0 37 (12 - m) 37) := by
      decide +kernel
    have h := shorten_run h len
    have h := shorten_run (B := []) (A := List.replicate 0 2 ++ (List.replicate 37 0 ++
      List.replicate (12 - m) 2)) (by simpa [runs] using h) len
    exact check i hi' hi m hm' (by simpa [runs] using h)
  | final hm' ht =>
    have check : ∀ i < 37, 0 < i → ¬(block firstLetters i).Sublist (runs 0 37 37 0) := by
      decide +kernel
    have h := shorten_run h len
    have h := shorten_run (A := List.replicate 0 2 ++ List.replicate 37 0) (B := [])
      (by simpa [runs] using h) len
    exact check i hi' hi (by simpa [runs] using h)

/-- No block of the seed embeds in a later one. -/
theorem IsSeed.good {x : ℕ → Fin 4} (H : IsSeed x) {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hj : j ≤ last) : ¬(block x i).Sublist (block x j) := by
  intro h
  by_cases hj37 : j < 37
  · rw [H.start_block hj37, H.start_block (hij.trans hj37)] at h
    have check : ∀ j < 37, ∀ i < j, 0 < i →
        ¬(block firstLetters i).Sublist (block firstLetters j) := by decide +kernel
    exact check j hj37 i hij hi h
  obtain ⟨m', t', hm', ej, bj, sj⟩ := exists_shape H (by omega) hj
  by_cases hi37 : i < 37
  · rw [H.start_block hi37] at h
    exact start_not_sublist hi hi37 hm' sj h
  obtain ⟨m, t, hm, ei, bi, si⟩ := exists_shape H (by omega) (hij.le.trans hj)
  have mono : StrictMono runStart := strictMono_nat_of_lt_succ fun m => by
    rw [runStart_succ]; omega
  have hmm : m ≤ m' := by
    by_contra hmm
    have := mono.monotone (show m' + 1 ≤ m by omega)
    omega
  have g := runStart_ge m
  revert h
  generalize block x i = w at si
  generalize block x j = w' at sj
  intro h
  cases si with
  | run b ht hb =>
    rcases hmm.eq_or_lt with rfl | hmm <;> cases sj <;> rcases runs_sublist (by omega) h with h | h | h <;> omega
  | zeros hm₁ ht =>
    rcases hmm.eq_or_lt with rfl | hmm <;> cases sj <;> rcases runs_sublist (by omega) h with h | h | h <;> omega
  | final hm₁ ht =>
    subst hm₁
    have top : 2 * runStart 12 + 1 = last := by decide
    rcases hmm.eq_or_lt with rfl | hmm <;> cases sj <;> rcases runs_sublist (by omega) h with h | h | h <;> omega

/-- Every block of the seed has the letter 0. -/
theorem IsSeed.zero_mem {x : ℕ → Fin 4} (H : IsSeed x) {i : ℕ} (hi : 0 < i) (hi' : i ≤ last) :
    0 ∈ block x i := by
  by_cases h : i < 37
  · rw [H.start_block h]
    have check : ∀ i < 37, 0 < i → 0 ∈ block firstLetters i := by decide +kernel
    exact check i h hi
  obtain ⟨m, t, hm, e, b, s⟩ := exists_shape H (by omega) hi'
  have g := runStart_ge m
  have mem : ∀ {a b e d}, 0 < b → (0 : Fin 4) ∈ runs a b e d := fun {a b e d} hb => by
    simp [runs, hb.ne']
  generalize block x i = w at s
  cases s <;> exact mem (by omega)

end Googology.SeedWord
