import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Four-letter words built from marked segments

We build long words without an earlier block x[i..2i] inside a later block x[j..2j].
The four letters are 0, 1, 2, 3. Letter 3 is a marker. It stands at positions
39, 50, 64 and then at each position 2a + 1, where a is the marker three places earlier.
From position 33 on, every block therefore contains exactly three markers. An embedding of one
block in another must match these markers in order, so it embeds the two full segments between
them in the corresponding two segments. The word is good as soon as no pair of consecutive
segments embeds in a later pair.

The first 16 letters contain letter 0 so often that each of the first 16 blocks has one, and
letter 0 never returns. The next 16 letters are markers, so the next 16 blocks have more than
three markers. The comparisons inside these two groups are a small finite check.
-/

namespace Googology.BlockWord

/-- The block x[i..2i] of an infinite word. -/
def block (x : ℕ → Fin 4) (i : ℕ) : List (Fin 4) := (List.range' i (i + 1)).map x

/-- The first m letters of an infinite word, as a list, have the same blocks. -/
theorem take_drop_word (x : ℕ → Fin 4) {m i : ℕ} (hi : 0 < i) (hm : 2 * i ≤ m) :
    ((((List.range' 1 m).map x).drop (i - 1)).take (i + 1)) = block x i := by
  rw [← List.map_drop, ← List.map_take, List.drop_range',
    List.take_range'_of_length_ge (by omega), block]
  congr 2
  omega

/-- Every number from f 0 on lies between two consecutive values of f. -/
theorem exists_between {f : ℕ → ℕ} (mono : StrictMono f) {n : ℕ} (hn : f 0 ≤ n) :
    ∃ p, f p ≤ n ∧ n < f (p + 1) := by
  have ex : ∃ p, n < f (p + 1) := ⟨n, (Nat.lt_succ_self n).trans_le mono.le_apply⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => exact hn
  | succ p => exact not_lt.mp (Nat.find_min ex (h ▸ Nat.lt_succ_self p))

/-- There is an infinite word with given letters before position f 0 and given pieces s p from
position f p on. -/
theorem exists_letters {f : ℕ → ℕ} (mono : StrictMono f) (g : ℕ → Fin 4)
    (s : ℕ → List (Fin 4)) (len : ∀ p, f (p + 1) = f p + (s p).length) :
    ∃ x : ℕ → Fin 4, (∀ n < f 0, x n = g n) ∧
      ∀ p, (List.range' (f p) (s p).length).map x = s p := by
  refine ⟨fun n => if n < f 0 then g n else
    let p := Nat.findGreatest (fun p => f p ≤ n) n
    (s p).getD (n - f p) 0, fun n hn => ite_eq_left hn, fun p => ?_⟩
  apply List.ext_getElem (by simp)
  intro n _ hn
  have h₀ := mono.monotone (Nat.zero_le p)
  have hp : Nat.findGreatest (fun q => f q ≤ f p + n) (f p + n) = p := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨mono.le_apply.trans (Nat.le_add_right _ _), fun _ => Nat.le_add_right _ _,
      fun q hq _ h => ?_⟩
    have := mono.monotone (show p + 1 ≤ q from hq)
    rw [len] at this
    omega
  simp only [List.getElem_map, List.getElem_range', one_mul, hp,
    ite_eq_right (show ¬f p + n < f 0 by omega), Nat.add_sub_cancel_left]
  exact List.getD_eq_getElem _ _ hn

/-- Marker positions. -/
def mark : ℕ → ℕ
  | 0 => 39
  | 1 => 50
  | 2 => 64
  | p + 3 => 2 * mark p + 1

/-- The number of letters strictly between marker p and the next marker. -/
def gap (p : ℕ) : ℕ := mark (p + 1) - mark p - 1

theorem mark_add_le : ∀ p, mark p + 2 * p + 11 ≤ mark (p + 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | p + 3 => by
    have := mark_add_le p
    rw [show p + 3 + 1 = (p + 1) + 3 by omega, mark, mark]
    omega

theorem mark_strictMono : StrictMono mark :=
  strictMono_nat_of_lt_succ fun p => by have := mark_add_le p; omega

theorem mark_succ (p : ℕ) : mark (p + 1) = mark p + 1 + gap p := by
  have := mark_add_le p
  unfold gap
  omega

theorem le_gap (p : ℕ) : 2 * p + 10 ≤ gap p := by
  have := mark_add_le p
  unfold gap
  omega

/-- Match the first marker on both sides. If the right remainder has no more markers than the left
one, the parts before the marker embed, and so do the parts after it. -/
theorem split_marker {α : Type*} [DecidableEq α] {c : α} {y y' r r' : List α}
    (hy : c ∉ y) (hy' : c ∉ y') (hr : r'.count c ≤ r.count c)
    (h : (y ++ c :: r).Sublist (y' ++ c :: r')) : y.Sublist y' ∧ r.Sublist r' := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := List.sublist_append_iff.mp h
  have hl : c ∉ l₁ := fun hc => hy' (h₁.subset hc)
  rcases List.append_eq_append_iff.mp e with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
  · cases t with
    | nil =>
      simp only [List.nil_append] at ht
      subst ht
      exact ⟨by simpa using h₁, List.cons_sublist_cons.mp h₂⟩
    | cons d t =>
      simp only [List.cons_append, List.cons.injEq] at ht
      exact absurd (by simp [ht.1]) hl
  · cases t with
    | nil =>
      simp only [List.nil_append] at ht
      subst ht
      exact ⟨by simpa using h₁, List.cons_sublist_cons.mp h₂⟩
    | cons d t =>
      have hd : d ≠ c := fun hd => hy (by simp [hd])
      subst ht
      have h₃ := h₂
      rw [List.cons_append, List.cons_sublist_cons'] at h₃
      rcases h₃ with h₃ | h₃
      · have := h₃.count_le c
        simp only [List.count_cons, List.count_append, beq_self_eq_true, ite_true] at this
        omega
      · exact absurd h₃.1 hd

/-- The beginning of the word, with an unused letter at index zero. -/
def start : List (Fin 4) :=
  [0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 0,
    3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1,
    3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3]

/-- The first two segments, as they appear in the start. -/
def firstSegment : List (Fin 4) := [1, 2, 2, 2, 2, 2, 2, 2, 2, 1]

/-- See `firstSegment`. -/
def secondSegment : List (Fin 4) := [1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Segments of the right lengths can be put between the markers. -/
theorem exists_word (s : ℕ → List (Fin 4)) (len : ∀ p, (s p).length = gap p)
    (s₀ : s 0 = firstSegment) (s₁ : s 1 = secondSegment) :
    ∃ x : ℕ → Fin 4, (∀ n < 65, x n = start.getD n 0) ∧ (∀ p, x (mark p) = 3) ∧
      ∀ p, (List.range' (mark p + 1) (gap p)).map x = s p := by
  obtain ⟨x, hx, hs⟩ := exists_letters mark_strictMono (start.getD · 0) (fun p => 3 :: s p)
    fun p => by rw [List.length_cons, len, mark_succ]; omega
  have hs : ∀ p, x (mark p) = 3 ∧ (List.range' (mark p + 1) (gap p)).map x = s p := fun p => by
    simpa only [List.length_cons, len, List.range'_succ, List.map_cons, List.cons.injEq]
      using hs p
  refine ⟨x, fun n hn => ?_, fun p => (hs p).1, fun p => (hs p).2⟩
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := (hs 2).1
  simp only [s₀, s₁, mark, show gap 0 = 10 by decide, show gap 1 = 13 by decide, List.range',
    List.map_cons, List.map_nil, firstSegment, secondSegment, List.cons.injEq, and_true]
    at h₀ h₁ h₂
  by_cases h : n < 39
  · exact hx n h
  · interval_cases n <;> simp [start, h₀, h₁, h₂]

/-- A block that starts at position 33 or later is a remainder of a segment, then a marker and a
full segment, twice, then a marker and the beginning of a segment. -/
theorem exists_split {x : ℕ → Fin 4} {s : ℕ → List (Fin 4)}
    (hx : ∀ n < 65, x n = start.getD n 0) (hm : ∀ p, x (mark p) = 3)
    (hs : ∀ p, (List.range' (mark p + 1) (gap p)).map x = s p) (no : ∀ p, 3 ∉ s p)
    (i : ℕ) (hi : 33 ≤ i) :
    ∃ p y z, block x i = y ++ 3 :: (s p ++ 3 :: (s (p + 1) ++ 3 :: z)) ∧
      3 ∉ y ∧ 3 ∉ z ∧ y.length + i = mark p ∧ mark (p + 2) ≤ 2 * i ∧ ∀ q < p, mark q < i := by
  have ne : ∀ p n, mark p < n → n < mark (p + 1) → x n ≠ 3 := by
    intro p n h₁ h₂ h
    refine no p (h ▸ hs p ▸ List.mem_map_of_mem ?_)
    rw [List.mem_range'_1, ← mark_succ]
    exact ⟨h₁, h₂⟩
  have ex : ∃ p, i ≤ mark p := ⟨i, mark_strictMono.le_apply⟩
  obtain ⟨p, hp, least⟩ : ∃ p, i ≤ mark p ∧ ∀ q < p, mark q < i :=
    ⟨Nat.find ex, Nat.find_spec ex, fun q hq => not_le.mp (Nat.find_min ex hq)⟩
  have facts : (∀ n, i ≤ n → n < mark p → x n ≠ 3) ∧ mark (p + 2) ≤ 2 * i := by
    cases p with
    | zero =>
      refine ⟨fun n h₁ h₂ => ?_, show 64 ≤ 2 * i by omega⟩
      change n < 39 at h₂
      have h₃ : 33 ≤ n := hi.trans h₁
      rw [hx n (by omega)]
      interval_cases n <;> decide
    | succ p =>
      have h := least p (Nat.lt_succ_self p)
      refine ⟨fun n h₁ h₂ => ne p n (by omega) h₂, ?_⟩
      rw [show p + 1 + 2 = p + 3 from rfl, mark]
      omega
  have last : 2 * i < mark (p + 3) := by rw [mark]; omega
  have h₀ := mark_succ p
  have h₁ := mark_succ (p + 1)
  have h₂ := facts.2
  rw [show p + 1 + 1 = p + 2 from rfl] at h₁
  refine ⟨p, (List.range' i (mark p - i)).map x,
    (List.range' (mark (p + 2) + 1) (2 * i - mark (p + 2))).map x, ?_, ?_, ?_, ?_, h₂, least⟩
  · have e : List.range' i (i + 1) = List.range' i (mark p - i) ++ mark p ::
        (List.range' (mark p + 1) (gap p) ++ mark (p + 1) ::
        (List.range' (mark (p + 1) + 1) (gap (p + 1)) ++ mark (p + 2) ::
          List.range' (mark (p + 2) + 1) (2 * i - mark (p + 2)))) := by
      rw [← List.range'_succ, h₁, List.range'_append_1, ← List.range'_succ, h₀,
        List.range'_append_1, ← List.range'_succ]
      conv_rhs => enter [2, 1]; rw [show mark p = i + (mark p - i) by omega]
      rw [List.range'_append_1]
      congr 1
      omega
    rw [block, e]
    simp only [List.map_append, List.map_cons, hm, hs]
  · simp only [List.mem_map, List.mem_range'_1, not_exists, not_and]
    exact fun n hn => facts.1 n hn.1 (by omega)
  · simp only [List.mem_map, List.mem_range'_1, not_exists, not_and]
    exact fun n hn => ne (p + 2) n (by omega) (show n < mark (p + 3) by omega)
  · simp only [List.length_map, List.length_range']
    omega

/-- If no pair of consecutive segments embeds in a later pair, the word is good up to marker P.
Only the segments before marker P matter. -/
theorem exists_good (s : ℕ → List (Fin 4)) (len : ∀ p, (s p).length = gap p)
    (s₀ : s 0 = firstSegment) (s₁ : s 1 = secondSegment)
    (letters : ∀ p, ∀ c ∈ s p, c = 1 ∨ c = 2) (P : ℕ)
    (bad : ∀ p q, p < q → q + 2 ≤ P →
      ¬((s p).Sublist (s q) ∧ (s (p + 1)).Sublist (s (q + 1)))) :
    ∃ x : ℕ → Fin 4, ∀ i j, 0 < i → i < j → 2 * j ≤ mark P →
      ¬(block x i).Sublist (block x j) := by
  obtain ⟨x, hx, hm, hs⟩ := exists_word s len s₀ s₁
  have no : ∀ p, (3 : Fin 4) ∉ s p := fun p h => by
    rcases letters p _ h with h | h <;> exact absurd h (by decide)
  have no₀ : ∀ p, (0 : Fin 4) ∉ s p := fun p h => by
    rcases letters p _ h with h | h <;> exact absurd h (by decide)
  have split := exists_split hx hm hs no
  -- The first 32 blocks lie in the fixed start.
  have early : ∀ i < 33, block x i = block (start.getD · 0) i := fun i hi =>
    List.map_congr_left fun n hn => hx n (by rw [List.mem_range'_1] at hn; omega)
  have zero : ∀ n, 17 ≤ n → x n ≠ 0 := by
    intro n hn h
    by_cases h39 : n < 39
    · rw [hx n (by omega)] at h
      interval_cases n <;> revert h <;> decide
    · obtain ⟨p, low, hp⟩ := exists_between mark_strictMono (not_lt.mp h39)
      rcases low.eq_or_lt with rfl | low
      · rw [hm] at h
        exact absurd h (by decide)
      · refine no₀ p (h ▸ hs p ▸ List.mem_map_of_mem ?_)
        rw [List.mem_range'_1, ← mark_succ]
        exact ⟨low, hp⟩
  refine ⟨x, fun i j hi hij hj hsub => ?_⟩
  by_cases hi33 : i < 33
  · by_cases hj33 : j < 33
    · rw [early i hi33, early j hj33] at hsub
      have check : ∀ j < 33, ∀ i < j, 0 < i →
          ¬(block (start.getD · 0) i).Sublist (block (start.getD · 0) j) := by decide +kernel
      exact check j hj33 i hij hi hsub
    · by_cases hi17 : i < 17
      · have check : ∀ i < 17, 0 < i → (0 : Fin 4) ∈ block (start.getD · 0) i := by
          decide +kernel
        have h₀ := hsub.subset (early i hi33 ▸ check i hi17 hi)
        obtain ⟨n, hn, h⟩ := List.mem_map.mp h₀
        rw [List.mem_range'_1] at hn
        exact zero n (by omega) h
      · have check : ∀ i < 33, 17 ≤ i → 4 ≤ (block (start.getD · 0) i).count 3 := by
          decide +kernel
        have h₁ := check i hi33 (by omega)
        have h₂ := hsub.count_le 3
        obtain ⟨q, y, z, e, hy, hz, -⟩ := split j (by omega)
        rw [early i hi33, e] at h₂
        simp only [List.count_append, List.count_cons_self, List.count_eq_zero.mpr hy,
          List.count_eq_zero.mpr hz, List.count_eq_zero.mpr (no _)] at h₂
        omega
  · obtain ⟨p, y, z, e, hy, hz, hyl, hp, hpl⟩ := split i (by omega)
    obtain ⟨q, y', z', e', hy', hz', hyl', hq, hql⟩ := split j (by omega)
    rw [e, e'] at hsub
    have cnt : ∀ {w : List (Fin 4)}, 3 ∉ w → w.count 3 = 0 := List.count_eq_zero.mpr
    obtain ⟨h₁, hsub⟩ := split_marker hy hy' (by simp [cnt hz, cnt hz', cnt (no _)]) hsub
    obtain ⟨h₂, hsub⟩ := split_marker (no p) (no q) (by simp [cnt hz, cnt hz', cnt (no _)]) hsub
    obtain ⟨h₃, -⟩ := split_marker (no _) (no _) (by simp [cnt hz, cnt hz']) hsub
    have hpq : p ≤ q := by
      by_contra h
      have := hpl q (by omega)
      omega
    rcases hpq.eq_or_lt with rfl | hpq
    · have := h₁.length_le
      omega
    · exact bad p q hpq (mark_strictMono.le_iff_le.mp (hq.trans hj)) ⟨h₂, h₃⟩

end Googology.BlockWord
