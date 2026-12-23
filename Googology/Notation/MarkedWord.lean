import Googology.Notation.BlockWord
import Googology.Notation.CounterRuns

/-!
# Any sequence of words as one word with markers

Take words w 0, w 1, … on k letters, where w p has at most p + 2 letters and no word is a
subsequence of a later one. This file writes them into a single word for Friedman's n(k + 4). One of
the new letters is a marker. It stands at the positions 6, 9 and then at 2 a + 1, where a is the
marker two places earlier. So the block from i to 2 i contains exactly two markers for i ≥ 5, and
between them lies one complete segment. Segment p is the word w p, filled up with a second new
letter. If a block embeds in a later one, the markers go to the markers, and w p is a subsequence of
a later word.

The two other letters protect the first four blocks. One stands at the positions 1 and 2, and the
other one at 3 and 4.

The four letters are no loss in the end. Words that start with a letter of their own can delay the
start of the long run from `Googology.CounterRuns`, and every such letter doubles the starting
time. A later start reaches a higher level of the hierarchy.
-/

namespace Googology.MarkedWord

open BlockWord (split_marker exists_between)
open CounterRuns

variable {α : Type*}

/-! ### Blocks of an infinite word -/

/-- The block x[i..2i] of an infinite word. -/
def piece (x : ℕ → α) (i : ℕ) : List α := (List.range' i (i + 1)).map x

theorem take_drop (x : ℕ → α) {m i : ℕ} (hi : 0 < i) (hm : 2 * i ≤ m) :
    (((List.range' 1 m).map x).drop (i - 1)).take (i + 1) = piece x i := by
  rw [← List.map_drop, ← List.map_take, List.drop_range',
    List.take_range'_of_length_ge (by omega), piece]
  congr 2
  omega

/-- There is an infinite word with given letters before position f 0 and given pieces s p from
position f p on. -/
theorem exists_letters {f : ℕ → ℕ} (mono : StrictMono f) (g : ℕ → α) (s : ℕ → List α)
    (len : ∀ p, f (p + 1) = f p + (s p).length) :
    ∃ x : ℕ → α, (∀ n < f 0, x n = g n) ∧ ∀ p, (List.range' (f p) (s p).length).map x = s p := by
  refine ⟨fun n => if n < f 0 then g n else
    let p := Nat.findGreatest (fun p => f p ≤ n) n
    (s p).getD (n - f p) (g 0), fun n hn => ite_eq_left hn, fun p => ?_⟩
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

theorem piece_cons (x : ℕ → α) (i : ℕ) :
    piece x i = x i :: (List.range' (i + 1) i).map x := by
  rw [piece, List.range'_succ, List.map_cons]

theorem not_mem_range {x : ℕ → α} {c : α} {i l : ℕ} (h : ∀ n, i ≤ n → x n ≠ c) :
    c ∉ (List.range' i l).map x := by
  simp only [List.mem_map, List.mem_range'_1, not_exists, not_and]
  exact fun n hn => h n hn.1

/-- A letter that stands only at the positions i and i + 1 protects the two blocks from there. -/
theorem protect {x : ℕ → α} {c : α} {i : ℕ} (hi : 0 < i) (h₀ : x i = c) (h₁ : x (i + 1) = c)
    (no : ∀ n, i + 2 ≤ n → x n ≠ c) {a j : ℕ} (ha : a = i ∨ a = i + 1) (haj : a < j) :
    ¬ (piece x a).Sublist (piece x j) := by
  intro h
  have late (hj : i + 2 ≤ j) : c ∉ piece x j := not_mem_range fun n hn => no n (hj.trans hn)
  rcases ha with rfl | rfl
  · have two : [c, c].Sublist (piece x a) := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [piece_cons, List.range'_succ, List.map_cons, h₀, h₁]
      exact ((List.nil_sublist _).cons_cons _).cons_cons _
    have h := two.trans h
    rcases (show a + 1 ≤ j from haj).eq_or_lt with rfl | hj
    · rw [piece_cons, h₁, List.cons_sublist_cons] at h
      exact not_mem_range no (h.subset List.mem_cons_self)
    · exact late hj (h.subset List.mem_cons_self)
  · exact late haj (h.subset (by rw [piece_cons, h₁]; exact List.mem_cons_self))

/-! ### The word -/

/-- The positions of the marker. -/
def mark : ℕ → ℕ
  | 0 => 6
  | 1 => 9
  | p + 2 => 2 * mark p + 1

/-- The gaps between the markers have room for the words. -/
theorem room : ∀ p, mark p + p + 3 ≤ mark (p + 1)
  | 0 => by decide
  | 1 => by decide
  | p + 2 => by
    have := room p
    simp only [mark] at this ⊢
    omega

theorem mark_strict : StrictMono (mark) :=
  strictMono_nat_of_lt_succ fun p => by have := room p; omega

/-- From position 5 on, a block has two markers with a full segment between them. -/
theorem exists_split {x : ℕ → α} {c : α} {s : ℕ → List α} (h₅ : x 5 ≠ c)
    (len : ∀ p, mark (p + 1) = mark p + (c :: s p).length)
    (hs : ∀ p, (List.range' (mark p) (c :: s p).length).map x = c :: s p) (no : ∀ p, c ∉ s p)
    {i : ℕ} (hi : 5 ≤ i) : ∃ p y z, piece x i = y ++ c :: (s p ++ c :: z) ∧ c ∉ y ∧ c ∉ z ∧
      y.length + i = mark p ∧ mark (p + 1) ≤ 2 * i ∧ ∀ q < p, mark q < i := by
  simp only [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq] at hs len
  have ne : ∀ p n, mark p < n → n < mark (p + 1) → x n ≠ c := by
    intro p n h₁ h₂ h
    refine no p (h ▸ (hs p).2 ▸ List.mem_map_of_mem ?_)
    rw [List.mem_range'_1]
    have := len p
    omega
  have ex : ∃ p, i ≤ mark p := ⟨i, mark_strict.le_apply⟩
  obtain ⟨p, hp, least⟩ : ∃ p, i ≤ mark p ∧ ∀ q < p, mark q < i := by
    classical
    exact ⟨Nat.find ex, Nat.find_spec ex, fun q hq => not_le.mp (Nat.find_min ex hq)⟩
  have facts : (∀ n, i ≤ n → n < mark p → x n ≠ c) ∧ mark (p + 1) ≤ 2 * i := by
    cases p with
    | zero =>
      refine ⟨fun n h₁ h₂ => ?_, show 9 ≤ 2 * i by omega⟩
      change n < 6 at h₂
      rwa [show n = 5 by omega]
    | succ p =>
      have h := least p (Nat.lt_succ_self p)
      refine ⟨fun n h₁ h₂ => ne p n (by omega) h₂, ?_⟩
      rw [show p + 1 + 1 = p + 2 from rfl, mark]
      omega
  have last : 2 * i < mark (p + 2) := by rw [mark]; omega
  have h₀ := len p
  have h₁ := facts.2
  refine ⟨p, (List.range' i (mark p - i)).map x,
    (List.range' (mark (p + 1) + 1) (2 * i - mark (p + 1))).map x,
    ?_, ?_, ?_, ?_, h₁, least⟩
  · have e : List.range' i (i + 1) = List.range' i (mark p - i) ++ mark p ::
        (List.range' (mark p + 1) (s p).length ++ mark (p + 1) ::
          List.range' (mark (p + 1) + 1) (2 * i - mark (p + 1))) := by
      rw [← List.range'_succ, h₀, show mark p + ((s p).length + 1) =
        mark p + 1 + (s p).length by ring, List.range'_append_1, ← List.range'_succ]
      conv_rhs => enter [2, 1]; rw [show mark p = i + (mark p - i) by omega]
      rw [List.range'_append_1]
      congr 1
      omega
    rw [piece, e]
    simp only [List.map_append, List.map_cons, (hs _).1, (hs _).2]
  · simp only [List.mem_map, List.mem_range'_1, not_exists, not_and]
    exact fun n hn => facts.1 n hn.1 (by omega)
  · simp only [List.mem_map, List.mem_range'_1, not_exists, not_and]
    exact fun n hn => ne (p + 1) n (by omega) (show n < mark (p + 2) by omega)
  · simp only [List.length_map, List.length_range']
    omega

/-- A bad sequence of m words on k letters gives a word on k + 4 letters with m or more letters, in
which no block from i to 2 i is a subsequence of a later one. -/
theorem exists_word {k m : ℕ} (w : Fin m → List (Fin k)) (bound : ∀ i, (w i).length ≤ i.val + 2)
    (bad : ∀ i j, i < j → ¬ (w i).Sublist (w j)) :
    ∃ l, m ≤ l ∧ ∃ v : List (Fin (k + 4)), v.length = l ∧ ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ l →
      ¬ ((v.drop (i - 1)).take (i + 1)).Sublist ((v.drop (j - 1)).take (j + 1)) := by
  let old : Fin k → Fin (k + 4) := Fin.castAdd 4
  let new : Fin 4 → Fin (k + 4) := Fin.natAdd k
  have old_ne (a : Fin k) (b : Fin 4) : old a ≠ new b := fun h => by
    have := congrArg Fin.val h
    simp only [old, new, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have new_ne {a b : Fin 4} (h : a ≠ b) : new a ≠ new b := (Fin.natAdd_injective 4 k).ne h
  let u (p : ℕ) : List (Fin k) := if h : p < m then w ⟨p, h⟩ else []
  have hu (p : ℕ) : (u p).length ≤ p + 2 := by
    simp only [u]
    split_ifs with h
    · exact bound ⟨p, h⟩
    · simp
  -- The letter 1 is the marker, and the letter 0 fills the segments.
  let s (p : ℕ) : List (Fin (k + 4)) := (u p).map old ++
    List.replicate (mark (p + 1) - mark p - 1 - (u p).length) (new 0)
  have mem_s {p : ℕ} {a : Fin (k + 4)} (h : a ∈ s p) : (∃ b, old b = a) ∨ a = new 0 := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b, -, h⟩ := List.mem_map.mp h
      exact .inl ⟨b, h⟩
    · exact .inr (List.eq_of_mem_replicate h)
  have not_s {b : Fin 4} (hb : b ≠ 0) (p : ℕ) : new b ∉ s p := fun h => by
    rcases mem_s h with ⟨a, h⟩ | h
    exacts [old_ne a b h, new_ne hb h]
  have len (p : ℕ) : mark (p + 1) = mark p + (new 1 :: s p).length := by
    have := room p
    have := hu p
    simp only [s, List.length_cons, List.length_append, List.length_map, List.length_replicate]
    omega
  obtain ⟨x, hx, hs⟩ := exists_letters mark_strict
    (fun n => if n ≤ 2 then new 2 else if n ≤ 4 then new 3 else new 0) (fun p => new 1 :: s p) len
  have hx : ∀ n < 6, x n = if n ≤ 2 then new 2 else if n ≤ 4 then new 3 else new 0 := hx
  have late {b : Fin 4} (hb : b ≠ 0) (hb' : b ≠ 1) {n : ℕ} (hn : 5 ≤ n) : x n ≠ new b := by
    rcases hn.eq_or_lt with rfl | hn
    · rw [hx 5 (by decide)]
      exact new_ne hb.symm
    · obtain ⟨p, h₁, h₂⟩ := exists_between mark_strict (show mark 0 ≤ n from hn)
      have h : x n ∈ new 1 :: s p := by
        rw [← hs p]
        exact List.mem_map_of_mem (List.mem_range'_1.mpr ⟨h₁, by rwa [← len]⟩)
      intro e
      rcases List.mem_cons.mp (e ▸ h) with h | h
      exacts [new_ne hb' h, not_s hb p h]
  have good : ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ mark m → ¬ (piece x i).Sublist (piece x j) := by
    intro i j hi hij hj h
    by_cases h2 : i ≤ 2
    · refine protect (c := new 2) (i := 1) one_pos (hx 1 (by decide)) (hx 2 (by decide))
        (fun n hn => ?_) (by omega) hij h
      by_cases h5 : 5 ≤ n
      · exact late (by decide) (by decide) h5
      · rw [hx n (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact new_ne (by decide)
    by_cases h4 : i ≤ 4
    · exact protect (c := new 3) (i := 3) (by decide) (hx 3 (by decide)) (hx 4 (by decide))
        (fun n hn => late (by decide) (by decide) hn) (by omega) hij h
    have h₅ : x 5 ≠ new 1 := by rw [hx 5 (by decide)]; exact new_ne (by decide)
    obtain ⟨p, y, z, e, hy, hz, ly, -, least⟩ :=
      exists_split h₅ len hs (not_s (by decide)) (show 5 ≤ i by omega)
    obtain ⟨q, y', z', e', hy', hz', ly', hq, -⟩ :=
      exists_split h₅ len hs (not_s (by decide)) (show 5 ≤ j by omega)
    rw [e, e'] at h
    have cnt {l : List (Fin (k + 4))} : new 1 ∉ l → l.count (new 1) = 0 := List.count_eq_zero.mpr
    have cs (p : ℕ) := cnt (not_s (b := 1) (by decide) p)
    obtain ⟨h₁, h⟩ := split_marker hy hy' (by simp [cnt hz, cnt hz', cs]) h
    obtain ⟨h₂, -⟩ := split_marker (not_s (by decide) p) (not_s (by decide) q)
      (by simp [cnt hz, cnt hz']) h
    have hqm : q < m := mark_strict.lt_iff_lt.mp (lt_of_lt_of_le
      (mark_strict (Nat.lt_succ_self q)) (hq.trans hj))
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · have h₃ := h₂.filter (· ≠ new 0)
      have fil (p : ℕ) : (s p).filter (· ≠ new 0) = (u p).map old := by
        rw [List.filter_append, List.filter_replicate_of_neg (by simp), List.append_nil,
          List.filter_eq_self]
        rintro a ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        simpa using old_ne b 0
      rw [fil, fil] at h₃
      obtain ⟨t, ht, e⟩ := List.sublist_map_iff.mp h₃
      rw [← List.map_injective_iff.mpr (Fin.castAdd_injective k 4) e] at ht
      simp only [u, hqm, hpq.trans hqm, dite_true] at ht
      exact bad ⟨p, _⟩ ⟨q, _⟩ hpq ht
    · have := h₁.length_le
      omega
    · have := least q hpq
      omega
  have long : m + 6 ≤ mark m := mark_strict.add_le_nat m 0
  refine ⟨mark m, by omega, (List.range' 1 (mark m)).map x, by simp,
    fun i j hi hij hj => ?_⟩
  rw [take_drop x hi (by omega), take_drop x (by omega) hj]
  exact good i j hi hij hj

/-! ### Longer sequences of words -/

/-- One more letter doubles the time before the long run. -/
theorem double_early {k T : ℕ} (hk : 4 ≤ k) (run : WordRun 2 (Early k) 0 T) :
    WordRun 2 (Early (k + 1)) 0 (2 * T + 2) := by
  have next : WordRun 2 (fun w => ∃ a, w = k :: List.replicate a 0) T (2 * T + 2) := by
    refine ⟨fun t => k :: List.replicate (2 * T + 1 - t) 0, fun t h1 h2 => ⟨⟨_, rfl⟩, ?_⟩,
      fun s t h1 h2 h3 h => ?_⟩
    · simp only [List.length_cons, List.length_replicate]; omega
    · have := h.length_le
      simp only [List.length_cons, List.length_replicate] at this
      omega
  refine (run.append next ?_).mono ?_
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

/-- With k ≥ 6 letters, bad sequences of words outlast level ω² at k + 5. -/
theorem exists_longer_words {k : ℕ} (hk : 6 ≤ k) : ∃ m, Wainer.block (k + 5) (k + 5) ≤ m ∧
    ∃ w : Fin m → List (Fin k), (∀ i, (w i).length ≤ i.val + 2) ∧
      ∀ i j, i < j → ¬ (w i).Sublist (w j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  obtain ⟨T₀, hT₀, early⟩ := exists_early_run (show 4 ≤ a by omega)
  have early := double_early (by omega) (double_early (by omega) early)
  obtain ⟨T, hT, early⟩ : ∃ T, 5 * a + 32 ≤ T ∧ WordRun 2 (Early (a + 1 + 1)) 0 T :=
    ⟨_, by omega, early⟩
  -- a + 6 twos cost a + 6 letters in every word, two of which are free.
  obtain ⟨m, hm, main⟩ := (reaches_block (a + 6)).reach (a + 7) (T - (a + 4)) (by omega) (by omega)
  have hm : 4 * Wainer.block (a + 7) (a + 7) ≤ m := hm
  have main := main.shift (o' := 2) (d := a + 4) (by omega)
  rw [show T - (a + 4) + (a + 4) = T by omega] at main
  obtain ⟨x, hx, bad⟩ := (early.append main fun u v hu ⟨r, hv⟩ h => by
    obtain ⟨-, b, hb, big⟩ := hu
    exact absurd (lt_three_of_blocks hv b (h.subset hb)) (by omega)).mono
      (T := fun w => ∀ b ∈ w, b < a + 2) (by
        rintro w (⟨lt, -⟩ | ⟨r, hw⟩)
        · exact lt
        · exact fun b hb => (lt_three_of_blocks hw b hb).trans_le (by omega))
  have back (t : ℕ) (h : t < m + (a + 4)) :
      ((x t).map (Fin.ofNat (a + 2))).map Fin.val = x t := by
    rw [List.map_map]
    exact (List.map_congr_left fun b hb =>
      Nat.mod_eq_of_lt ((hx t (Nat.zero_le t) h).1 b hb)).trans (List.map_id _)
  refine ⟨m + (a + 4), show Wainer.block (a + 7) (a + 7) ≤ _ by omega,
    fun i => (x i).map (Fin.ofNat (a + 2)), fun i => ?_, fun i j hij h => ?_⟩
  · rw [List.length_map]
    exact (hx i (Nat.zero_le _) i.isLt).2
  · have := h.map Fin.val
    rw [back i i.isLt, back j j.isLt] at this
    exact bad i j (Nat.zero_le _) hij j.isLt this

end Googology.MarkedWord
