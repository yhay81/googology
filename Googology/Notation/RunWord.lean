import Googology.Notation.WordStages

/-!
# Two-letter words with runs as markers

With only two letters a single letter cannot serve as a marker. As in §3 of Friedman's *Long
Finite Sequences*, a long run of twos marks the start of a period. A period is a run of b twos
followed by a coded part C p, which starts and ends with a one and has exactly k twos, where
3k < b. The periods start at positions f p with f (p + 2) = 2 f p + 1. So the block from offset u
of period p to its double is the rest of period p, all of period p + 1, and the first 2u letters
of period p + 2.

Suppose one such block embeds in a later one. Counting the twos before and after a coded part shows
that a full coded part of the first block lands inside a single coded part of the second one.
Three choices of the two parts cover all pairs of offsets. If no C p embeds in a later C q,
this is a contradiction, and the word can be as long as the tuple sequences of
`Googology.WordStages` allow.
-/

namespace Googology.RunWord

open BlockWord WordStages

/-! ## Cutting an embedding at a run -/

section Cut

variable {α : Type*} [DecidableEq α] {c d : α}

/-- The letter d has more letters c before it on the left than there are before the run on the
right. So it can only be sent beyond the run. -/
theorem cut_left (hd : d ≠ c) {U R U' T : List α} {b : ℕ} (count : U'.count c < U.count c)
    (h : (U ++ d :: R).Sublist (U' ++ (List.replicate b c ++ T))) : (d :: R).Sublist T := by
  have step : ∀ {A W S : List α}, (A ++ d :: R).Sublist (W ++ S) →
      (W.count c < A.count c ∨ d ∉ W) → ∃ A', (A' ++ d :: R).Sublist S := by
    intro A W S h hW
    obtain ⟨l₁, l₂, e, h₁, h₂⟩ := List.sublist_append_iff.mp h
    rcases List.append_eq_append_iff.mp e with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
    · cases t with
      | nil => exact ⟨[], by simpa [ht] using h₂⟩
      | cons a t =>
        simp only [List.cons_append, List.cons.injEq] at ht
        rcases hW with hW | hW
        · have := h₁.count_le c
          simp only [List.count_append] at this
          omega
        · exact absurd (h₁.subset (by simp [ht.1])) hW
    · exact ⟨t, ht ▸ h₂⟩
  obtain ⟨A, h⟩ := step h (.inl count)
  obtain ⟨A, h⟩ := step h (.inr fun h => hd (List.eq_of_mem_replicate h))
  exact (List.sublist_append_right _ _).trans h

/-- The mirror image of `cut_left`. -/
theorem cut_right (hd : d ≠ c) {R V T V' : List α} {b : ℕ} (count : V'.count c < V.count c)
    (h : (R ++ d :: V).Sublist (T ++ (List.replicate b c ++ V'))) :
    (R ++ [d]).Sublist T := by
  have h := h.reverse
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append] at h
  have := (cut_left hd (by simpa using count) h).reverse
  simpa using this

/-- A part M that starts and ends with another letter than c is sent into a single part M', if the
parts before and after it have enough letters c. -/
theorem cut (hd : d ≠ c) {U M V U' M' V' : List α} {b b' : ℕ}
    (first : ∃ R, M = d :: R) (last : ∃ R, M = R ++ [d])
    (left : U'.count c < U.count c) (right : V'.count c < V.count c)
    (h : (U ++ (M ++ V)).Sublist
      (U' ++ (List.replicate b c ++ (M' ++ (List.replicate b' c ++ V'))))) :
    M.Sublist M' ∧ (U ++ M).Sublist (U' ++ (List.replicate b c ++ M')) := by
  have h₁ : (U ++ M).Sublist (U' ++ (List.replicate b c ++ M')) := by
    obtain ⟨R, rfl⟩ := last
    rw [← List.append_assoc]
    refine cut_right hd right (b := b') ?_
    simpa only [List.append_assoc, List.singleton_append] using h
  obtain ⟨R, rfl⟩ := first
  exact ⟨cut_left hd left h₁, h₁⟩

end Cut

/-! ## Blocks made of periods -/

/-- The coded parts. Each has exactly k twos and starts and ends with a one. -/
structure Parts (k : ℕ) (C : ℕ → List (Fin 4)) : Prop where
  count : ∀ p, (C p).count 2 = k
  first : ∀ p, ∃ R, C p = 1 :: R
  last : ∀ p, ∃ R, C p = R ++ [1]

/-- A run of b twos and a coded part. -/
def period (b : ℕ) (C : ℕ → List (Fin 4)) (p : ℕ) : List (Fin 4) := List.replicate b 2 ++ C p

/-- The block that starts at offset u of period p. -/
def periodBlock (b : ℕ) (C : ℕ → List (Fin 4)) (p u : ℕ) : List (Fin 4) :=
  (period b C p).drop u ++ (period b C (p + 1) ++ (period b C (p + 2)).take (2 * u))

variable {b k : ℕ} {C : ℕ → List (Fin 4)}

theorem period_eq (p : ℕ) : period b C p = List.replicate b 2 ++ C p := rfl

theorem drop_period {p u : ℕ} (h : u ≤ b) :
    (period b C p).drop u = List.replicate (b - u) 2 ++ C p := by
  rw [period, List.drop_append_of_le_length (by simpa using h), List.drop_replicate]

theorem take_period (p u : ℕ) :
    (period b C p).take u = List.replicate (min u b) 2 ++ (C p).take (u - b) := by
  rw [period, List.take_append, List.take_replicate, List.length_replicate]

theorem count_take_le (H : Parts k C) (p u : ℕ) : ((C p).take u).count 2 ≤ k :=
  H.count p ▸ (List.take_sublist _ _).count_le 2

theorem count_run (n : ℕ) (c : Fin 4) : (List.replicate n c).count c = n := by simp

theorem count_period (H : Parts k C) (p : ℕ) : (period b C p).count 2 = b + k := by
  rw [period, List.count_append, count_run, H.count]

theorem count_drop_le (H : Parts k C) (p u : ℕ) :
    ((period b C p).drop u).count 2 ≤ b - u + k := by
  rw [period, List.drop_append, List.count_append, List.drop_replicate, count_run]
  have := H.count p ▸ (List.drop_sublist (u - (List.replicate b (2 : Fin 4)).length)
    (C p)).count_le 2
  omega

/-- If a block embeds in a later one, some coded part embeds in a later one. -/
theorem exists_sublist (H : Parts k C) (hk : 3 * k < b) {p q u v : ℕ}
    (hu : u < (period b C p).length) (hv : v < (period b C q).length)
    (later : p < q ∨ p = q ∧ u < v)
    (h : (periodBlock b C p u).Sublist (periodBlock b C q v)) :
    ∃ r s, r < s ∧ s ≤ q + 1 ∧ (C r).Sublist (C s) := by
  have hd : (1 : Fin 4) ≠ 2 := by decide
  -- If the two coded parts are the same one, the letters before it do not fit.
  have finish : ∀ {r s : ℕ} {U U' : List (Fin 4)}, r ≤ s → s ≤ q + 1 → (r = s → U'.length < U.length) →
      (C r).Sublist (C s) → (U ++ C r).Sublist (U' ++ C s) →
      ∃ r s, r < s ∧ s ≤ q + 1 ∧ (C r).Sublist (C s) := by
    intro r s U U' hrs hs len h₁ h₂
    rcases hrs.eq_or_lt with rfl | hrs
    · have := (List.append_sublist_append_right _).mp h₂ |>.length_le
      have := len rfl
      omega
    · exact ⟨r, s, hrs, hs, h₁⟩
  -- What lies after the full part p + 1.
  have tail : ∀ p u, ((period b C (p + 2)).take (2 * u)).count 2 =
      min (2 * u) b + ((C (p + 2)).take (2 * u - b)).count 2 := by
    intro p u
    rw [take_period, List.count_append, count_run]
  have cu := count_take_le H (p + 2) (2 * u - b)
  have cv := count_take_le H (q + 2) (2 * v - b)
  have short : ∀ {p u}, 2 * u ≤ b → ((C p).take (2 * u - b)).count 2 = 0 := by
    intro p u h
    simp [show 2 * u - b = 0 by omega]
  have dv := count_drop_le (b := b) H q v
  by_cases hu2 : 2 * u ≤ k
  · -- Part p is complete in the first block.
    have hub : u ≤ b := by omega
    have eu := tail p u
    have right : (period b C (p + 1) ++ (period b C (p + 2)).take (2 * u)).count 2 =
        b + k + 2 * u := by
      rw [List.count_append, eu, period, List.count_append, count_run, H.count, short (by omega)]
      omega
    rw [periodBlock, drop_period hub, List.append_assoc] at h
    by_cases hv2 : 2 * v < b
    · -- It goes to part q.
      have right' : (C (q + 1) ++ (period b C (q + 2)).take (2 * v)).count 2 <
          (period b C (p + 1) ++ (period b C (p + 2)).take (2 * u)).count 2 := by
        rw [right, List.count_append, tail, H.count, short (by omega)]
        omega
      have left : ([] : List (Fin 4)).count 2 < (List.replicate (b - u) (2 : Fin 4)).count 2 := by
        rw [count_run, List.count_nil]
        omega
      rw [periodBlock, drop_period (show v ≤ b by omega), period_eq (q + 1), List.append_assoc,
        List.append_assoc] at h
      have h := cut hd (H.first p) (H.last p) left right' h
      refine finish (by omega) (by omega) (fun e => ?_) h.1 h.2
      simp only [List.length_replicate]
      omega
    · -- It goes to part q + 1.
      have left : ((period b C q).drop v).count 2 <
          (List.replicate (b - u) (2 : Fin 4)).count 2 := by
        rw [count_run]
        omega
      rw [periodBlock, take_period (q + 2), period_eq (q + 1), List.append_assoc] at h
      have h := cut hd (H.first p) (H.last p) left (by rw [right]; omega) h
      exact ⟨p, q + 1, by omega, le_rfl, h.1⟩
  · have eu := tail p u
    rw [periodBlock, period_eq (p + 1), List.append_assoc, ← List.append_assoc] at h
    by_cases hc : b ≤ u ∧ v ≤ k
    · -- The second block starts early in its period, and part p + 1 goes to part q.
      have right : (C (q + 1) ++ (period b C (q + 2)).take (2 * v)).count 2 <
          ((period b C (p + 2)).take (2 * u)).count 2 := by
        rw [eu, List.count_append, tail, H.count, short (by omega)]
        omega
      have left : ([] : List (Fin 4)).count 2 <
          ((period b C p).drop u ++ List.replicate b 2).count 2 := by
        rw [List.count_append, count_run, List.count_nil]
        omega
      rw [periodBlock, drop_period (show v ≤ b by omega), period_eq (q + 1),
        List.append_assoc (List.replicate (b - v) 2),
        List.append_assoc (List.replicate b 2) (C (q + 1))] at h
      have h := cut hd (H.first (p + 1)) (H.last (p + 1)) left right h
      refine finish (by omega) (by omega) (fun e => ?_) h.1 h.2
      simp only [List.length_append, List.length_replicate, List.length_drop]
      omega
    · -- Part p + 1 goes to part q + 1.
      have left : ((period b C q).drop v).count 2 <
          ((period b C p).drop u ++ List.replicate b 2).count 2 := by
        rw [List.count_append, count_run]
        by_cases hub : u ≤ b
        · rw [drop_period hub, List.count_append, count_run, H.count]
          omega
        · omega
      have right : ((C (q + 2)).take (2 * v - b)).count 2 <
          ((period b C (p + 2)).take (2 * u)).count 2 := by omega
      rw [periodBlock, take_period (q + 2), period_eq (q + 1),
        List.append_assoc (List.replicate b 2) (C (q + 1))] at h
      have h := cut hd (H.first (p + 1)) (H.last (p + 1)) left right h
      refine finish (by omega) le_rfl (fun e => ?_) h.1
        ((List.append_assoc _ _ _).symm ▸ h.2)
      obtain rfl : p = q := by omega
      simp only [List.length_append, List.length_replicate, List.length_drop]
      omega

/-! ## The infinite word -/

/-- The first positions of the periods. -/
def start (f₀ f₁ : ℕ) : ℕ → ℕ
  | 0 => f₀
  | 1 => f₁
  | p + 2 => 2 * start f₀ f₁ p + 1

/-- In a word made of periods, every block from position start 0 on is a block of periods. -/
theorem exists_periodBlock {f₀ f₁ : ℕ} {x : ℕ → Fin 4} (mono : StrictMono (start f₀ f₁))
    (len : ∀ p, start f₀ f₁ (p + 1) = start f₀ f₁ p + (period b C p).length)
    (hx : ∀ p, (List.range' (start f₀ f₁ p) (period b C p).length).map x = period b C p)
    {i : ℕ} (hi : f₀ ≤ i) : ∃ p u, i = start f₀ f₁ p + u ∧ u < (period b C p).length ∧
      block x i = periodBlock b C p u := by
  obtain ⟨p, h₁, h₂⟩ := exists_between mono hi
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h₁
  rw [len] at h₂
  refine ⟨p, u, rfl, by omega, ?_⟩
  have l₀ := len p
  have l₁ := len (p + 1)
  have l₂ := len (p + 2)
  rw [show p + 2 + 1 = p + 1 + 2 from rfl, start, start] at l₂
  rw [show p + 1 + 1 = p + 2 from rfl, start] at l₁
  have e : List.range' (start f₀ f₁ p + u) (start f₀ f₁ p + u + 1) =
      (List.range' (start f₀ f₁ p) (period b C p).length).drop u ++
      (List.range' (start f₀ f₁ (p + 1)) (period b C (p + 1)).length ++
      (List.range' (start f₀ f₁ (p + 2)) (period b C (p + 2)).length).take (2 * u)) := by
    rw [List.drop_range', List.take_range'_of_length_ge (by omega), start, l₁,
      List.range'_append_1, mul_one]
    conv_rhs => enter [2, 1]; rw [l₀, show start f₀ f₁ p + (period b C p).length =
      start f₀ f₁ p + u + ((period b C p).length - u) by omega]
    rw [List.range'_append_1]
    congr 1
    omega
  rw [block, e]
  simp only [List.map_append, List.map_drop, List.map_take, hx, periodBlock]

/-- If the periods have the right lengths, there is an infinite word made of them in which no
block from position start 0 on embeds in a later block. This holds for all blocks that end before
period P + 2, if no coded part up to P embeds in a later one. -/
theorem exists_word (H : Parts k C) (hk : 3 * k < b) {f₀ f₁ P : ℕ}
    (len : ∀ p, start f₀ f₁ (p + 1) = start f₀ f₁ p + (period b C p).length)
    (bad : ∀ r s, r < s → s ≤ P → ¬(C r).Sublist (C s)) (g : ℕ → Fin 4) :
    ∃ x : ℕ → Fin 4, (∀ n < f₀, x n = g n) ∧
      (∀ p, (List.range' (start f₀ f₁ p) (period b C p).length).map x = period b C p) ∧
      ∀ i j, f₀ ≤ i → i < j → j < start f₀ f₁ P → ¬(block x i).Sublist (block x j) := by
  have pos : ∀ p, 0 < (period b C p).length := fun p => by
    rw [period, List.length_append, List.length_replicate]
    omega
  have mono : StrictMono (start f₀ f₁) := strictMono_nat_of_lt_succ fun p => by
    have := pos p
    rw [len]
    omega
  obtain ⟨x, hg, hx⟩ := exists_letters mono g (period b C) len
  refine ⟨x, hg, hx, fun i j hi hij hj h => ?_⟩
  obtain ⟨p, u, rfl, hu, e⟩ := exists_periodBlock mono len hx hi
  obtain ⟨q, v, rfl, hv, e'⟩ := exists_periodBlock mono len hx (hi.trans hij.le)
  rw [e, e'] at h
  have hq : q < P := mono.lt_iff_lt.mp (by omega)
  have hpq : p ≤ q := by
    by_contra hpq
    have := mono.monotone (show q + 1 ≤ p by omega)
    rw [len] at this
    omega
  obtain ⟨r, s, hrs, hs, h⟩ := exists_sublist H hk hu hv (by
    rcases hpq.eq_or_lt with rfl | hpq
    · exact .inr ⟨rfl, by omega⟩
    · exact .inl hpq) h
  exact bad r s hrs (by omega) h

/-! ## Coded tuples -/

/-- Add one to the first coordinate, so that the word of the tuple starts with a one. -/
def raise : List ℕ → List ℕ
  | [] => []
  | a :: l => (a + 1) :: l

theorem raise_length (z : List ℕ) : (raise z).length = z.length := by cases z <;> rfl

theorem raise_sum_le (z : List ℕ) : (raise z).sum ≤ z.sum + 1 := by
  cases z with
  | nil => simp [raise]
  | cons a l =>
    simp only [raise, List.sum_cons]
    omega

theorem forall₂_of_raise {z z' : List ℕ} (h : List.Forall₂ (· ≤ ·) (raise z) (raise z')) :
    List.Forall₂ (· ≤ ·) z z' := by
  cases z with
  | nil =>
    cases z' with
    | nil => exact .nil
    | cons a l => cases h
  | cons a l =>
    cases z' with
    | nil => cases h
    | cons a' l' =>
      simp only [raise, List.forall₂_cons] at h ⊢
      exact ⟨by omega, h.2⟩

/-- Coded parts that write k-tuples. A tuple fits in its period if its sum is at most the length of
the period minus b + k + 2. -/
theorem exists_parts (hk₀ : 0 < k) {f₀ f₁ : ℕ} (z : ℕ → List ℕ) (len : ∀ p, (z p).length = k)
    (fits : ∀ p, start f₀ f₁ p + (z p).sum + (b + k + 2) ≤ start f₀ f₁ (p + 1)) :
    ∃ C, Parts k C ∧ (∀ p, start f₀ f₁ (p + 1) = start f₀ f₁ p + (period b C p).length) ∧
      ∀ p, ∃ t, C p = pad (enc (raise (z p))) t := by
  let C : ℕ → List (Fin 4) := fun p => pad (enc (raise (z p)))
    (start f₀ f₁ (p + 1) - start f₀ f₁ p - b - (enc (raise (z p))).length)
  have room : ∀ p, (enc (raise (z p))).length + 1 ≤
      start f₀ f₁ (p + 1) - start f₀ f₁ p - b := fun p => by
    have h₁ := fits p
    have h₂ := raise_sum_le (z p)
    rw [enc_length, raise_length, len]
    omega
  refine ⟨C, ⟨fun p => by rw [count_pad_enc, raise_length, len], fun p => ?_, fun p => ?_⟩,
    fun p => ?_, fun p => ⟨_, rfl⟩⟩
  · have := len p
    simp only [C]
    cases h : z p with
    | nil => simp [h] at this; omega
    | cons a l =>
      simp only [raise, enc_cons, pad, List.replicate_succ, List.cons_append]
      exact ⟨_, rfl⟩
  · obtain ⟨t, ht⟩ : ∃ t, start f₀ f₁ (p + 1) - start f₀ f₁ p - b -
        (enc (raise (z p))).length = t + 1 :=
      ⟨start f₀ f₁ (p + 1) - start f₀ f₁ p - b - (enc (raise (z p))).length - 1, by
        have := room p
        omega⟩
    exact ⟨enc (raise (z p)) ++ List.replicate t 1, by
      simp only [C, ht, pad, List.replicate_succ', List.append_assoc]⟩
  · have := room p
    simp only [period, C, pad, List.length_append, List.length_replicate]
    omega

/-- Words built from coded tuples use only the letters one and two. -/
theorem letters_of_parts {f₀ f₁ : ℕ} {z : ℕ → List ℕ} {x : ℕ → Fin 4}
    (hC : ∀ p, ∃ t, C p = pad (enc (raise (z p))) t) (mono : StrictMono (start f₀ f₁))
    (len : ∀ p, start f₀ f₁ (p + 1) = start f₀ f₁ p + (period b C p).length)
    (hx : ∀ p, (List.range' (start f₀ f₁ p) (period b C p).length).map x = period b C p) :
    ∀ n, f₀ ≤ n → x n = 1 ∨ x n = 2 := by
  intro n hn
  obtain ⟨p, h₁, h₂⟩ := exists_between mono hn
  have h : x n ∈ period b C p := by
    rw [← hx p]
    exact List.mem_map_of_mem (List.mem_range'_1.mpr ⟨h₁, by rwa [← len]⟩)
  rcases List.mem_append.mp h with h | h
  · exact .inr (List.eq_of_mem_replicate h)
  · obtain ⟨t, e⟩ := hC p
    exact enc_letters _ _ _ (e ▸ h)

/-- If the coded parts embed, the tuples are in order. -/
theorem forall₂_of_parts {z : ℕ → List ℕ} (hC : ∀ p, ∃ t, C p = pad (enc (raise (z p))) t)
    (len : ∀ p, (z p).length = k) {r s : ℕ} (h : (C r).Sublist (C s)) :
    List.Forall₂ (· ≤ ·) (z r) (z s) := by
  obtain ⟨t, e⟩ := hC r
  obtain ⟨t', e'⟩ := hC s
  rw [e, e'] at h
  exact forall₂_of_raise (Emb.forall₂ ⟨_, _, h⟩ (by simp only [raise_length, len]))

/-- The distance of two neighbouring starts grows with the number of the period. -/
theorem add_le_start {f₀ f₁ d : ℕ} (h₀ : f₀ + d ≤ f₁) (h₁ : f₁ + d ≤ 2 * f₀ + 1) (hd : 3 ≤ d) :
    ∀ p, start f₀ f₁ p + d + p ≤ start f₀ f₁ (p + 1) + 1
  | 0 => by simp only [start]; omega
  | 1 => by simp only [start]; omega
  | p + 2 => by
    have := add_le_start h₀ h₁ hd p
    simp only [start] at this ⊢
    omega

theorem binaryArrow_one_arg : ∀ r, arrow 2 r 1 = 2
  | 0 => by rw [arrow]
  | r + 1 => by rw [arrow, arrow, binaryArrow_one_arg r]

theorem binaryArrow_two_arg : ∀ r, arrow 2 r 2 = 4
  | 0 => by rw [arrow]
  | r + 1 => by rw [arrow, binaryArrow_one_arg, binaryArrow_two_arg r]

theorem one_eighteen_lt : 118 < arrow 2 2 4 := by
  rw [binaryArrow_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, arrow_one]
  decide

/-- With a sixth coordinate, four steps are more than 118 steps with five coordinates. -/
theorem binaryArrow_four_lt_five : arrow 2 4 118 < arrow 2 5 4 := by
  have h' : arrow 2 2 4 ≤ arrow 2 4 4 := binaryArrow_rank_mono 4 (by decide)
  have e : arrow 2 5 3 = arrow 2 4 4 := by rw [arrow, binaryArrow_two_arg]
  rw [show arrow 2 5 4 = arrow 2 4 (arrow 2 5 3) by rw [arrow], e]
  exact binaryArrow_strict 4 (one_eighteen_lt.trans_le h')

/-- In a two-letter word that only has to be good from position 83 on, six coordinates fit. -/
theorem exists_word_from_83 : ∃ m, arrow 2 4 118 < m ∧ ∃ w : List (Fin 2), w.length = m ∧
    ∀ i j : ℕ, 83 ≤ i → i < j → 2 * j ≤ m →
      ¬((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1)) := by
  have big := binaryArrow_four_lt_five
  obtain ⟨z, hz, bad⟩ := tuples_binaryArrow 4 4
  obtain ⟨P, hP⟩ : ∃ P, arrow 2 5 4 = P + 1 := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt big) |>.imp
    fun P h => by omega
  rw [hP] at big hz bad
  have zeros : (List.replicate 6 0).sum = 0 := by decide
  -- After the last useful tuple we fill up with zeros.
  let z' : ℕ → List ℕ := fun p => if p ≤ P then z (4 + p) else List.replicate 6 0
  have h₁ : ∀ p, p ≤ P → z' p = z (4 + p) := fun p h => ite_eq_left h
  have h₂ : ∀ p, ¬p ≤ P → z' p = List.replicate 6 0 := fun p h => ite_eq_right h
  have len : ∀ p, (z' p).length = 6 := fun p => by
    by_cases h : p ≤ P
    · rw [h₁ p h, (hz _ (by omega) (by omega)).1]
    · rw [h₂ p h, List.length_replicate]
  have room := add_le_start (f₀ := 83) (f₁ := 125) (d := 42) (by decide) (by decide) (by decide)
  have mono : StrictMono (start 83 125) := strictMono_nat_of_lt_succ fun p => by
    have := room p
    omega
  obtain ⟨C, H, lenP, hC⟩ := exists_parts (b := 19) (f₀ := 83) (f₁ := 125) (by decide : 0 < 6) z' len fun p => by
    have := room p
    by_cases h : p ≤ P
    · rw [h₁ p h]
      have := (hz (4 + p) (by omega) (by omega)).2
      omega
    · rw [h₂ p h]
      omega
  obtain ⟨x, -, hx, good⟩ := exists_word H (by decide) (P := P) lenP (fun r s hrs hs h => by
    have h := forall₂_of_parts hC len h
    rw [h₁ r (by omega), h₁ s hs] at h
    exact bad _ _ (by omega) (by omega) (by omega) h) fun _ => 1
  have letters := letters_of_parts hC mono lenP hx
  have long : P + 83 ≤ start 83 125 P := mono.add_le_nat P 0
  -- Rename the letters one and two to zero and one.
  let g : Fin 4 → Fin 2 := fun c => if c = 2 then 1 else 0
  let g' : Fin 2 → Fin 4 := fun c => if c = 0 then 1 else 2
  have back : ∀ i, 83 ≤ i → ((block x i).map g).map g' = block x i := fun i hi => by
    rw [block, List.map_map, List.map_map]
    refine List.map_congr_left fun n hn => ?_
    rw [List.mem_range'_1] at hn
    rcases letters n (by omega) with h | h <;> simp [g, g', h]
  have cut : ∀ i, 0 < i → 2 * i ≤ start 83 125 P →
      ((((List.range' 1 (start 83 125 P)).map x).map g).drop (i - 1)).take (i + 1) =
        (block x i).map g := fun i h₁ h₂ => by
    rw [← List.map_drop, ← List.map_take, take_drop_word x h₁ h₂]
  refine ⟨start 83 125 P, by omega, ((List.range' 1 (start 83 125 P)).map x).map g, by simp,
    fun i j hi hij hj h => good i j hi hij (by omega) ?_⟩
  rw [cut i (by omega) (by omega), cut j (by omega) hj] at h
  simpa only [back i hi, back j (by omega)] using h.map g'

end Googology.RunWord
