import Googology.Notation.SeedWord

/-!
# Long three-letter words

Let s be the last position of the letter 0 in a seed. Up to position 2s the word goes on with twos,
then with a single one, and from position 2s + 2 on with the periods of `Googology.RunWord`. The
blocks up to position s have a zero, so they do not embed in later blocks. The blocks from there to
2s + 1 start with many twos and a one. Counting twos shows that they do not embed in later blocks
either, if the first coded part starts with many ones and s is large compared with the number k
of coordinates.
-/

namespace Googology.ThreeLetterWord

open BlockWord (block take_drop_word)
open WordStages RunWord

variable {b k s L : ℕ} {C : ℕ → List (Fin 4)}

/-- A block that starts w positions after the first two of the long run. -/
def middle (b : ℕ) (C : ℕ → List (Fin 4)) (s w : ℕ) : List (Fin 4) :=
  List.replicate (s - w) 2 ++ 1 :: (period b C 0 ++ period b C 1).take (2 * w + 1)

/-- A middle block does not embed in a later middle block. -/
theorem middle_not_sublist_middle (H : Parts k C) (hb : 0 < b)
    (first : ∃ R, C 0 = List.replicate L 1 ++ R) (hL : 4 * (b + k) ≤ L) {w w' : ℕ}
    (hw : w < w') (hw' : w' ≤ s)
    (long : 2 * s + 1 ≤ (period b C 0 ++ period b C 1).length) :
    ¬(middle b C s w).Sublist (middle b C s w') := by
  intro h
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  obtain ⟨R, hR⟩ := first
  have total : ((period b C 0 ++ period b C 1).take (2 * w' + 1)).count 2 ≤ 2 * (b + k) := by
    refine ((List.take_sublist _ _).count_le 2).trans ?_
    rw [List.count_append, count_period H, count_period H]
    omega
  have twos := h.count_le 2
  simp only [middle, List.count_append, count_run, List.count_cons_of_ne h12] at twos
  -- The displayed one of the first block goes beyond the first run of the second block.
  have right : (period b C 0 ++ period b C 1).take (2 * w' + 1) =
      List.replicate (min (2 * w' + 1) b) 2 ++ (List.replicate (min (2 * w' + 1 - b) L) 1 ++
        (R ++ period b C 1).take (2 * w' + 1 - b - L)) := by
    rw [period_eq 0, hR, List.append_assoc, List.append_assoc, List.take_append,
      List.take_replicate, List.length_replicate, List.take_append, List.take_replicate,
      List.length_replicate]
  obtain ⟨r, hr⟩ : ∃ r, (period b C 0 ++ period b C 1).take (2 * w + 1) = 2 :: r := by
    obtain ⟨b, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    exact ⟨_, by rw [period, List.replicate_succ, List.cons_append, List.cons_append,
      List.take_succ_cons]⟩
  have len := congrArg List.length hr
  rw [List.length_take, List.length_cons] at len
  rw [middle, middle, right, hr, ← List.singleton_append (l := List.replicate _ 2 ++ _),
    ← List.append_assoc] at h
  have h := cut_left h12 (by simp [List.count_append]; omega) h
  have h := (List.sublist_cons_self _ _).trans h
  have h : (2 :: r).Sublist ((R ++ period b C 1).take (2 * w' + 1 - b - L)) := by
    rcases SeedWord.split_run h12.symm (n := 0) (by simpa using h) with h | ⟨m, h⟩
    · exact h.2
    · exact ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)).trans h
  have := h.length_le
  rw [List.length_cons, List.length_take] at this
  omega

/-- A middle block does not embed in a block of periods. -/
theorem middle_not_sublist_periodBlock (H : Parts k C) (hk : 3 * k < b) {w q v : ℕ} (hw : w ≤ s)
    (hs : (period b C 0).length + k + 6 * (b + k) < 2 * s)
    (bad : ∀ r, 0 < r → r ≤ q + 1 → ¬(C 0).Sublist (C r)) :
    ¬(middle b C s w).Sublist (periodBlock b C q v) := by
  intro h
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have dv := count_drop_le (b := b) H q v
  have cv := count_take_le H (q + 2) (2 * v - b)
  have twos := h.count_le 2
  have most : (periodBlock b C q v).count 2 ≤ 3 * (b + k) := by
    rw [periodBlock, List.count_append, List.count_append, count_period H]
    have := count_period (b := b) H (q + 2) ▸
      (List.take_sublist (2 * v) (period b C (q + 2))).count_le 2
    omega
  simp only [middle, List.count_append, count_run] at twos
  -- So the first run is short, and the block reaches far beyond the first coded part.
  have far : (period b C 0).length + k < 2 * w + 1 := by omega
  have e : middle b C s w = (List.replicate (s - w) 2 ++ 1 :: List.replicate b 2) ++
      (C 0 ++ (period b C 1).take (2 * w + 1 - (period b C 0).length)) := by
    rw [middle, List.take_append, List.take_of_length_le (by omega), period_eq 0]
    simp only [List.append_assoc, List.cons_append]
  have right : min (2 * w + 1 - (period b C 0).length) b ≤
      ((period b C 1).take (2 * w + 1 - (period b C 0).length)).count 2 := by
    rw [take_period, List.count_append, count_run]
    omega
  have left : (List.replicate (s - w) (2 : Fin 4) ++ 1 :: List.replicate b 2).count 2 =
      s - w + b := by
    rw [List.count_append, count_run, List.count_cons_of_ne h12, count_run]
  rw [e] at h
  by_cases hc : s - w + v ≤ k
  · have hvb : v ≤ b := by omega
    rw [periodBlock, drop_period hvb, period_eq (q + 1),
      List.append_assoc (List.replicate (b - v) 2),
      List.append_assoc (List.replicate b 2) (C (q + 1))] at h
    have right' : (C (q + 1) ++ (period b C (q + 2)).take (2 * v)).count 2 <
        ((period b C 1).take (2 * w + 1 - (period b C 0).length)).count 2 := by
      rw [List.count_append, take_period, List.count_append, count_run, H.count,
        show 2 * v - b = 0 by omega, List.take_zero, List.count_nil]
      omega
    have h := cut h12 (U' := []) (H.first 0) (H.last 0)
      (by rw [left, List.count_nil]; omega) right' h
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have := ((List.append_sublist_append_right _).mp h.2).length_le
      simp only [List.length_append, List.length_cons, List.length_replicate] at this
      omega
    · exact bad q hq (by omega) h.1
  · rw [periodBlock, take_period (q + 2), period_eq (q + 1),
      List.append_assoc (List.replicate b 2) (C (q + 1))] at h
    have h := cut h12 (H.first 0) (H.last 0) (by rw [left]; omega) (by omega) h
    exact bad (q + 1) (by omega) le_rfl h.1

/-- A seed whose last zero is at position s ≥ 25 (k + 3) can be continued. The first coded part has
one large coordinate, and that coordinate is zero in all later parts. The other k + 2 coordinates
run through a long descent. -/
theorem exists_extension {g : ℕ → Fin 4} (hs : 25 * (k + 3) ≤ s)
    (two : ∀ n, s < n → n ≤ 2 * s → g n = 2) (one : g (2 * s + 1) = 1)
    (seed : ∀ i j, 0 < i → i < j → j ≤ s → ¬(block g i).Sublist (block g j))
    (zero : ∀ i, 0 < i → i ≤ s → 0 ∈ block g i) :
    ∃ m, arrow 2 (k + 1) 4 < m ∧ ∃ x : ℕ → Fin 4, (∀ n < 2 * s + 2, x n = g n) ∧
      (∀ n, 2 * s + 2 ≤ n → x n = 1 ∨ x n = 2) ∧
      ∀ i j, 0 < i → i < j → j < m → ¬(block x i).Sublist (block x j) := by
  obtain ⟨T, hT⟩ : ∃ T, T = arrow 2 (k + 1) 4 := ⟨_, rfl⟩
  obtain ⟨y, hy, bad⟩ := tuples_binaryArrow k 4
  rw [← hT] at hy bad ⊢
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * (k + 3) + 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 5 * (b + (k + 3)) + 1 := ⟨_, rfl⟩
  have zeros : ∀ n, (List.replicate n 0).sum = 0 := fun n => by simp
  -- The tuples.
  let z : ℕ → List ℕ := fun p =>
    if p = 0 then (4 * (b + (k + 3)) - 1) :: List.replicate (k + 2) 0
    else if p ≤ T then 0 :: y (3 + p) else List.replicate (k + 3) 0
  have z₀ : z 0 = (4 * (b + (k + 3)) - 1) :: List.replicate (k + 2) 0 := rfl
  have z₁ : ∀ p, 0 < p → p ≤ T → z p = 0 :: y (3 + p) := fun p h h' => by
    simp [z, h.ne', h']
  have z₂ : ∀ p, T < p → z p = List.replicate (k + 3) 0 := fun p h => by
    simp [z, show p ≠ 0 by omega, show ¬p ≤ T by omega]
  have len : ∀ p, (z p).length = k + 3 := fun p => by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · rw [z₀, List.length_cons, List.length_replicate]
    · by_cases h' : p ≤ T
      · rw [z₁ p h h', List.length_cons, (hy _ (by omega) (by omega)).1]
      · rw [z₂ p (by omega), List.length_replicate]
  have room := add_le_start (f₀ := 2 * s + 2) (f₁ := 2 * s + 2 + d) (d := d) le_rfl (by omega)
    (by omega)
  have mono : StrictMono (start (2 * s + 2) (2 * s + 2 + d)) :=
    strictMono_nat_of_lt_succ fun p => by
      have := room p
      omega
  obtain ⟨C, H, lenP, hC⟩ := exists_parts (b := b) (f₀ := 2 * s + 2) (f₁ := 2 * s + 2 + d)
    (by omega : 0 < k + 3) z len fun p => by
      rcases Nat.eq_zero_or_pos p with rfl | h
      · rw [z₀, List.sum_cons, zeros]
        simp only [start]
        omega
      · have := room p
        by_cases h' : p ≤ T
        · rw [z₁ p h h', List.sum_cons]
          have := (hy (3 + p) (by omega) (by omega)).2
          omega
        · rw [z₂ p (by omega), zeros]
          omega
  have badC : ∀ r r', r < r' → r' ≤ T → ¬(C r).Sublist (C r') := by
    intro r r' hr hr' h
    have h := forall₂_of_parts hC len h
    rw [z₁ r' (by omega) hr'] at h
    rcases Nat.eq_zero_or_pos r with rfl | hr₀
    · rw [z₀, List.forall₂_cons] at h
      omega
    · rw [z₁ r hr₀ (by omega), List.forall₂_cons] at h
      exact bad _ _ (by omega) (by omega) (by omega) h.2
  obtain ⟨x, hg, hx, good⟩ := exists_word H (by omega) (P := T) lenP badC g
  have long : T + (2 * s + 2) ≤ start (2 * s + 2) (2 * s + 2 + d) T := mono.add_le_nat T 0
  refine ⟨start (2 * s + 2) (2 * s + 2 + d) T, by omega, x, hg, letters_of_parts hC mono lenP hx,
    fun i j hi hij hj h => ?_⟩
  have early : ∀ i ≤ s, block x i = block g i := fun i hi =>
    List.map_congr_left fun n hn => hg n (by rw [List.mem_range'_1] at hn; omega)
  have l₀ := lenP 0
  have l₁ := lenP 1
  simp only [start] at l₀ l₁
  -- The blocks from position s + 1 to 2 s + 1.
  have mid : ∀ w ≤ s, block x (s + 1 + w) = middle b C s w := by
    intro w hw
    have e : List.range' (s + 1 + w) (s + 1 + w + 1) = List.range' (s + 1 + w) (s - w) ++
        (2 * s + 1) :: (List.range' (2 * s + 2) (period b C 0).length ++
          List.range' (2 * s + 2 + d) (period b C 1).length).take (2 * w + 1) := by
      rw [l₀, List.range'_append_1, List.take_range'_of_length_ge (by omega),
        show 2 * s + 2 = 2 * s + 1 + 1 from rfl, ← List.range'_succ]
      conv_rhs => enter [2, 1]; rw [show 2 * s + 1 = s + 1 + w + (s - w) by omega]
      rw [List.range'_append_1]
      congr 1
      omega
    have h₀ : (List.range' (2 * s + 2) (period b C 0).length).map x = period b C 0 := hx 0
    have h₁ : (List.range' (2 * s + 2 + d) (period b C 1).length).map x = period b C 1 := hx 1
    rw [block, e, List.map_append, List.map_cons, List.map_take, List.map_append, h₀, h₁,
      SeedWord.map_range'_const fun n h h' => (hg n (by omega)).trans (two n (by omega)
        (by omega)), hg _ (by omega), one, middle]
  have long : 2 * s + 1 ≤ (period b C 0 ++ period b C 1).length := by
    rw [List.length_append]
    omega
  by_cases his : i ≤ s
  · by_cases hjs : j ≤ s
    · rw [early i his, early j hjs] at h
      exact seed i j hi hij hjs h
    · have h₀ := h.subset (early i his ▸ zero i hi his)
      obtain ⟨n, hn, h₀⟩ := List.mem_map.mp h₀
      rw [List.mem_range'_1] at hn
      have : x n ≠ 0 := by
        by_cases h₁ : 2 * s + 2 ≤ n
        · rcases letters_of_parts hC mono lenP hx n h₁ with h | h <;> rw [h] <;> decide
        · rw [hg n (by omega)]
          by_cases h₂ : n ≤ 2 * s
          · rw [two n (by omega) h₂]; decide
          · rw [show n = 2 * s + 1 by omega, one]; decide
      exact this h₀
  · obtain ⟨w, rfl⟩ : ∃ w, i = s + 1 + w := ⟨i - (s + 1), by omega⟩
    by_cases hw : w ≤ s
    · rw [mid w hw] at h
      by_cases hj' : j ≤ 2 * s + 1
      · obtain ⟨w', rfl⟩ : ∃ w', j = s + 1 + w' := ⟨j - (s + 1), by omega⟩
        rw [mid w' (by omega)] at h
        obtain ⟨t, e⟩ := hC 0
        refine middle_not_sublist_middle H (by omega) (L := 4 * (b + (k + 3)))
          ⟨2 :: (enc (List.replicate (k + 2) 0) ++ List.replicate t 1), ?_⟩ le_rfl
          (by omega) (by omega) long h
        rw [e, z₀, raise, pad, enc_cons, List.append_assoc, List.cons_append]
        congr 2
      · obtain ⟨q, v, rfl, hv, e⟩ := exists_periodBlock mono lenP hx (show 2 * s + 2 ≤ j by omega)
        have hq : q < T := mono.lt_iff_lt.mp (by omega)
        rw [e] at h
        exact middle_not_sublist_periodBlock H (by omega) hw (by omega)
          (fun r hr hr' => badC 0 r hr (by omega)) h
    · exact good _ _ (by omega) hij hj h

/-- The seed, a long run of twos, and a one. -/
def seedLetters (n : ℕ) : Fin 4 :=
  if n < 37 then SeedWord.head.getD n 0
  else if n ≤ SeedWord.last then
    if ∃ m : Fin 13, SeedWord.runStart m ≤ n ∧ n < SeedWord.runStart m + (13 - m) then 2 else 0
  else if n ≤ 2 * SeedWord.last then 2 else 1

theorem seedLetters_isSeed : SeedWord.IsSeed seedLetters := by
  have mono : StrictMono SeedWord.runStart := strictMono_nat_of_lt_succ fun m => by
    rw [SeedWord.runStart_succ]
    omega
  have top : SeedWord.runStart 13 = SeedWord.last + 1 := by decide
  have le : ∀ m < 13, ∀ n < SeedWord.runStart (m + 1), n ≤ SeedWord.last := fun m hm n hn => by
    have := mono.monotone (show m + 1 ≤ 13 by omega)
    omega
  refine ⟨fun n hn => ite_eq_left hn, fun m hm n h₁ h₂ => ?_, fun m hm n h₁ h₂ => ?_,
    fun n h₁ h₂ => ?_⟩
  · have g := SeedWord.runStart_ge m
    have g' := SeedWord.runStart_succ m
    have := le m hm n (by omega)
    rw [seedLetters, ite_eq_right (by omega), ite_eq_left this, ite_eq_left ⟨⟨m, hm⟩, h₁, h₂⟩]
  · have g := SeedWord.runStart_ge m
    have := le m hm n h₂
    rw [seedLetters, ite_eq_right (by omega), ite_eq_left this, ite_eq_right]
    rintro ⟨⟨r, hr⟩, h₃, h₄⟩
    dsimp only at h₃ h₄
    rcases lt_trichotomy r m with h | rfl | h
    · have a := mono.monotone (show r + 1 ≤ m from h)
      have := SeedWord.runStart_succ r
      have := SeedWord.runStart_ge r
      omega
    · omega
    · have := mono.monotone (show m + 1 ≤ r from h)
      omega
  · have : 37 ≤ SeedWord.last := by decide
    rw [seedLetters, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h₂]

theorem seedLetters_ne_three (n : ℕ) : seedLetters n ≠ 3 := by
  have start : ∀ n < 37, SeedWord.head.getD n 0 ≠ 3 := by decide
  unfold seedLetters
  split_ifs with h
  · exact start n h
  all_goals decide

/-- One more coordinate and four steps are more than any number of steps up to 2 ^ 18. -/
theorem binaryArrow_lt_succ_four {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ 2 ^ 18) :
    arrow 2 (r + 1) n < arrow 2 (r + 2) 4 := by
  have h₁ : arrow 2 (r + 2) 3 = arrow 2 (r + 1) 4 := by rw [arrow, binaryArrow_two_arg]
  have h₂ : arrow 2 (r + 2) 4 = arrow 2 (r + 1) (arrow 2 (r + 2) 3) := by rw [arrow]
  have h₃ : arrow 2 3 4 ≤ arrow 2 (r + 1) 4 := binaryArrow_rank_mono 4 (by omega)
  have h₄ : 18 < arrow 2 2 4 := (by decide : 18 < 118).trans one_eighteen_lt
  have h₅ : arrow 2 3 4 = arrow 2 2 (arrow 2 2 4) := by
    rw [arrow, show arrow 2 3 3 = arrow 2 2 4 by rw [arrow, binaryArrow_two_arg]]
  have h₆ : 2 ^ arrow 2 2 4 ≤ arrow 2 2 (arrow 2 2 4) := by
    rw [← arrow_one]
    exact binaryArrow_rank_mono _ (by decide)
  have h₇ : 2 ^ 18 < 2 ^ arrow 2 2 4 := Nat.pow_lt_pow_right (by decide) h₄
  rw [h₂, h₁]
  exact binaryArrow_strict _ (by omega)

/-- The seed has room for 7200 coordinates. -/
theorem exists_word : ∃ m, arrow 2 7197 158386 < m ∧ ∃ w : List (Fin 3), w.length = m ∧
    ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
      ¬((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1)) := by
  obtain ⟨m, hm, x, hg, letters, good⟩ : ∃ m, arrow 2 (7197 + 1) 4 < m ∧ ∃ x : ℕ → Fin 4,
      (∀ n < 2 * SeedWord.last + 2, x n = seedLetters n) ∧
      (∀ n, 2 * SeedWord.last + 2 ≤ n → x n = 1 ∨ x n = 2) ∧
      ∀ i j, 0 < i → i < j → j < m → ¬(block x i).Sublist (block x j) :=
    exists_extension (by decide) seedLetters_isSeed.tail (by
      rw [seedLetters, ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide)])
      (fun _ _ hi hij hj => seedLetters_isSeed.good hi hij hj)
      (fun _ hi hi' => seedLetters_isSeed.zero_mem hi hi')
  have ne : ∀ n, x n ≠ 3 := fun n => by
    by_cases h : n < 2 * SeedWord.last + 2
    · rw [hg n h]
      exact seedLetters_ne_three n
    · rcases letters n (by omega) with h | h <;> rw [h] <;> decide
  -- The letter three does not occur, so the word can be written with three letters.
  let f : Fin 4 → Fin 3 := fun c => if c = 0 then 0 else if c = 1 then 1 else 2
  have back : ∀ c : Fin 4, c ≠ 3 → (f c).castSucc = c := by decide
  have cut : ∀ i, 0 < i → 2 * i ≤ m →
      ((((List.range' 1 m).map x).map f).drop (i - 1)).take (i + 1) = (block x i).map f :=
    fun i h₁ h₂ => by rw [← List.map_drop, ← List.map_take, take_drop_word x h₁ h₂]
  have inv : ∀ i, ((block x i).map f).map Fin.castSucc = block x i := fun i => by
    rw [block, List.map_map, List.map_map]
    exact List.map_congr_left fun n _ => back _ (ne n)
  refine ⟨m, (binaryArrow_lt_succ_four (r := 7196) (by decide) (by decide)).trans hm,
    ((List.range' 1 m).map x).map f, by simp, fun i j hi hij hj h => good i j hi hij (by omega) ?_⟩
  rw [cut i hi (by omega), cut j (by omega) hj] at h
  simpa only [inv] using h.map Fin.castSucc

end Googology.ThreeLetterWord
