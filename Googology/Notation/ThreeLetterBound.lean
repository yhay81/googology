import Googology.Notation.WordBox
import Mathlib.Data.Fintype.Prod

/-!
# Three-letter words without nested blocks are shorter than Graham's number

Let `x₁ x₂ …` be a word on three letters in which no block embeds in a later one, and let `M` be the
number of its blocks. The first block `x₁ x₂` already forces a simple structure.

**The first two letters differ.** Write them `a b`, and `c` for the third letter. If an `a` stands
at position `q ≥ 2` and the next letter other than `c` is a `b`, at position `r`, then `r > 2q`,
because otherwise block `q` contains `a b`. So block `q + 1` consists of `q` letters `c` and two
more letters. The same two letters cannot occur again at a later place of this kind, so there are at
most nine such places. The stretches between them use only two letters, and `WordBox.two_letters_le`
bounds each of them.

**The first two letters agree.** Then every later block has at most one `a`. If `a` stands at `q`,
then block `q` is `a` followed by `q` letters other than `a`, and these words avoid the word
`x₃ x₄`. As long as each `a` at `q` has a successor up to `2q + 2`, the positions form a clock that
at most doubles, and three iterations of a finite level bound them. Then some block has no `a` at
all. Later blocks avoid it, so they consist of a bounded number of runs around at most one `a`.

Each step costs at most a few iterations of level ω, and Graham's sequence reaches 64 steps.
-/

namespace Googology.ThreeLetterBound

open DiagonalScale ResidualBox WordBox

variable {x : ℕ → Fin 3} {M : ℕ}

/-- The word `x` has `M` blocks and none embeds in a later one. -/
def Good (x : ℕ → Fin 3) (M : ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ M → ¬ (block x i).Sublist (block x j)

/-- A stretch on two letters that starts at `p` ends before `stretch p`. -/
def stretch (p : ℕ) : ℕ := Wainer.block 1 (p + 2)

theorem stretch_mono : Monotone stretch := fun _ _ h =>
  (inflating_block 1).strict.monotone (by omega)

theorem le_stretch (p : ℕ) : p + 2 ≤ stretch p := (inflating_block 1).strict.le_apply

theorem Good.le_stretch_of (good : Good x M) {b c : Fin 3} {p e : ℕ} (hp : 1 ≤ p) (he : e ≤ M)
    (letters : ∀ q, p ≤ q → q ≤ e → x q = b ∨ x q = c) : e ≤ stretch p :=
  two_letters_le hp letters fun i j hi hij hj => good i j (by omega) hij (by omega)

theorem block_eq_cons (x : ℕ → Fin 3) (q : ℕ) :
    block x q = x q :: (List.range' (q + 1) q).map x := by
  rw [block, List.range'_succ, List.map_cons]

theorem block_one (x : ℕ → Fin 3) : block x 1 = [x 1, x 2] := rfl

/-- The first two letters do not occur in this order within a block that starts with the first one.
-/
theorem Good.not_pair (good : Good x M) {q r : ℕ} (hq : 2 ≤ q) (hM : q ≤ M) (hr : q < r)
    (h : r ≤ 2 * q) (first : x q = x 1) : x r ≠ x 2 := by
  intro second
  refine good 1 q le_rfl (by omega) hM ?_
  rw [block_one, block_eq_cons, first, ← second]
  refine (List.singleton_sublist.mpr (List.mem_map_of_mem ?_)).cons_cons _
  rw [List.mem_range'_1]
  omega

/-! ## Different first letters -/

/-- A stretch with letters `b`, `c`, then one with `a`, `c`, and the next `b`. -/
def round (p : ℕ) : ℕ := stretch (stretch p + 1) + 1

theorem round_mono : Monotone round := fun _ _ h => by
  have := stretch_mono (Nat.add_le_add_right (stretch_mono h) 1)
  unfold round
  omega

/-- From position `p` on, either the word ends within one round, or the round contains a place where
block `q + 1` has `q` letters `c` and two more letters. -/
theorem Good.round (good : Good x M) {c : Fin 3} (third : ∀ l, l = x 1 ∨ l = x 2 ∨ l = c) {p : ℕ}
    (hp : 2 ≤ p) : M ≤ round p ∨ ∃ q r, p ≤ q ∧ q + 1 < r ∧ r ≤ M ∧ r ≤ round p ∧
      block x (q + 1) = List.replicate q c ++ [x (2 * q + 1), x (2 * q + 2)] := by
  have up : stretch p ≤ ThreeLetterBound.round p := by
    have := le_stretch (stretch p + 1)
    unfold ThreeLetterBound.round
    omega
  by_cases h1 : ∃ q, p ≤ q ∧ q ≤ M ∧ x q = x 1
  swap
  · refine Or.inl ((good.le_stretch_of (b := x 2) (c := c) (by omega) le_rfl fun q h h' =>
      (third (x q)).resolve_left fun e => h1 ⟨q, h, h', e⟩).trans up)
  obtain ⟨hpq, hqM, hq⟩ := Nat.find_spec h1
  have before : ∀ q, p ≤ q → q < Nat.find h1 → x q ≠ x 1 := fun q h h' e =>
    Nat.find_min h1 h' ⟨h, by omega, e⟩
  generalize Nat.find h1 = s at *
  have hs : s - 1 ≤ stretch p := good.le_stretch_of (b := x 2) (c := c) (by omega) (by omega)
    fun q h h' => (third (x q)).resolve_left (before q h (by omega))
  have bound : stretch s ≤ stretch (stretch p + 1) := stretch_mono (by omega)
  have ac {q : ℕ} (h : x q ≠ x 2) : x q = x 1 ∨ x q = c :=
    (third (x q)).imp_right fun h' => h'.resolve_left h
  by_cases h2 : ∃ r, s < r ∧ r ≤ M ∧ x r = x 2
  swap
  · have := good.le_stretch_of (b := x 1) (c := c) (by omega : 1 ≤ s) le_rfl fun q h h' =>
      (Nat.eq_or_lt_of_le h).elim (fun e => Or.inl (e ▸ hq)) fun h => ac fun e =>
        h2 ⟨q, h, h', e⟩
    unfold ThreeLetterBound.round
    omega
  obtain ⟨hsr, hrM, hr⟩ := Nat.find_spec h2
  have middle : ∀ q, s < q → q < Nat.find h2 → x q ≠ x 2 := fun q h h' e =>
    Nat.find_min h2 h' ⟨h, by omega, e⟩
  generalize Nat.find h2 = r at *
  have hr' : r - 1 ≤ stretch s := good.le_stretch_of (b := x 1) (c := c) (by omega) (by omega)
    fun q h h' => (Nat.eq_or_lt_of_le h).elim (fun e => Or.inl (e ▸ hq)) fun h =>
      ac (middle q h (by omega))
  let q := Nat.findGreatest (fun q => x q = x 1) (r - 1)
  have hsq : s ≤ q := Nat.le_findGreatest (by omega) hq
  have hqr : q ≤ r - 1 := Nat.findGreatest_le _
  have xq : x q = x 1 := Nat.findGreatest_spec (P := fun q => x q = x 1) (by omega : s ≤ r - 1) hq
  have after : ∀ t, q < t → t < r → x t = c := fun t h h' =>
    (ac (middle t (by omega) h')).resolve_left
      (Nat.findGreatest_is_greatest (P := fun q => x q = x 1) h (by omega))
  have far : 2 * q < r := by
    by_contra! near
    exact good.not_pair (by omega) (by omega) (by omega) near xq hr
  refine Or.inr ⟨q, r, by omega, by omega, hrM, by unfold ThreeLetterBound.round; omega, ?_⟩
  rw [block, show q + 1 + 1 = q + 2 from rfl, ← List.range'_append_1, List.map_append]
  congr 1
  · refine List.eq_replicate_iff.mpr ⟨by simp, fun l hl => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range'_1] at ht
    exact after t (by omega) (by omega)
  · simp [List.range'_succ, show q + 1 + q = 2 * q + 1 by omega]

/-- After `s` more rounds the nine pairs of letters are used up. The set `P` holds the pairs that
have already occurred. -/
theorem Good.le_rounds (good : Good x M) {c : Fin 3} (third : ∀ l, l = x 1 ∨ l = x 2 ∨ l = c) :
    ∀ (s p : ℕ) (P : Finset (Fin 3 × Fin 3)), 2 ≤ p → 9 ≤ P.card + s →
      (∀ k ∈ P, ∃ q, q < p ∧ block x (q + 1) = List.replicate q c ++ [k.1, k.2]) →
      M ≤ ThreeLetterBound.round^[s + 1] p := by
  have up (n p : ℕ) : p ≤ ThreeLetterBound.round^[n] p :=
    Function.id_le_iterate_of_id_le (fun p => by
      have := le_stretch p
      have := le_stretch (stretch p + 1)
      unfold ThreeLetterBound.round
      simp only [id]
      omega) n p
  have fresh {p q r : ℕ} {P : Finset (Fin 3 × Fin 3)} (hpq : p ≤ q) (hqr : q + 1 < r) (hr : r ≤ M)
      (eq : block x (q + 1) = List.replicate q c ++ [x (2 * q + 1), x (2 * q + 2)])
      (used : ∀ k ∈ P, ∃ q, q < p ∧ block x (q + 1) = List.replicate q c ++ [k.1, k.2]) :
      (x (2 * q + 1), x (2 * q + 2)) ∉ P := by
    intro mem
    obtain ⟨q', hq', eq'⟩ := used _ mem
    refine good (q' + 1) (q + 1) (by omega) (by omega) (by omega) ?_
    rw [eq, eq']
    exact ((List.replicate_sublist_replicate c).mpr (by omega)).append (List.Sublist.refl _)
  intro s
  induction s with
  | zero =>
    intro p P hp card used
    rcases good.round third hp with h | ⟨q, r, hpq, hqr, hr, -, eq⟩
    · exact h
    · have : P = Finset.univ := Finset.eq_univ_of_card P
        (le_antisymm (Finset.card_le_univ P) (by simpa using card))
      exact absurd (this ▸ Finset.mem_univ _) (fresh hpq hqr hr eq used)
  | succ s ih =>
    intro p P hp card used
    rw [Function.iterate_succ_apply]
    rcases good.round third hp with h | ⟨q, r, hpq, hqr, hr, hround, eq⟩
    · exact h.trans (up _ _)
    · refine (ih r (insert (x (2 * q + 1), x (2 * q + 2)) P) (by omega) ?_ ?_).trans
        (round_mono.iterate _ hround)
      · rw [Finset.card_insert_of_notMem (fresh hpq hqr hr eq used)]
        omega
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact ⟨q, by omega, eq⟩
        · obtain ⟨q', hq', eq'⟩ := used k hk
          exact ⟨q', by omega, eq'⟩

/-! ## Equal first letters -/

theorem rise_rise (f : ℕ → ℕ) (a : ℕ) : ∀ b, Wainer.rise (Wainer.rise f a) b = Wainer.rise f (a + b)
  | 0 => rfl
  | b + 1 => by
    funext n
    change (Wainer.rise (Wainer.rise f a) b)^[n] n = (Wainer.rise f (a + b))^[n] n
    rw [rise_rise f a b]

/-- If `x₁ x₂` is a pair of equal letters, then some occurrence of this letter at a small position
`q` has no successor up to `2q + 2`. -/
theorem Good.exists_gap (good : Good x M) (same : x 2 = x 1) {b c : Fin 3}
    (third : ∀ l, l ≠ x 1 → l = b ∨ l = c) (large : Wainer.block 1 9 ≤ M) :
    ∃ q, 2 ≤ q ∧ q ≤ Wainer.block 1 9 ∧ x q = x 1 ∧ ∀ r, q < r → r ≤ 2 * q + 2 → x r ≠ x 1 := by
  by_contra! next
  choose! f lt le val using next
  let s (n : ℕ) : ℕ := f^[n] 2
  have succ (n : ℕ) : s (n + 1) = f (s n) := Function.iterate_succ_apply' f n 2
  -- The letters after an occurrence at `q`, up to `2q`.
  let tail (q : ℕ) : List (Fin 3) := (List.range' (q + 1) q).map x
  have two : 2 ≤ Wainer.block 1 9 :=
    (by omega : 2 ≤ 9).trans (inflating_block 1).strict.le_apply
  have letters {q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ M) (h : x q = x 1) :
      ∀ l ∈ tail q, l = b ∨ l = c := by
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range'_1] at hr
    exact third _ (same ▸ good.not_pair h2 hq (by omega) (by omega) h)
  obtain ⟨L, dims, box, cover⟩ := exists_cover b c (tail 2) (letters le_rfl (by omega) same)
  have key (n : ℕ) : n + 2 ≤ s n ∧ s n ≤ Wainer.block 1 9 ∧ x (s n) = x 1 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    cases n with
    | zero => exact ⟨le_rfl, two, same⟩
    | succ n =>
    have old {i : ℕ} (hi : i ≤ n) := ih i (by omega)
    have step {i : ℕ} (hi : i ≤ n) : s i < s (i + 1) ∧ s (i + 1) ≤ 2 * s i + 2 := by
      obtain ⟨h1, h2, h3⟩ := old hi
      rw [succ]
      exact ⟨lt _ (by omega) h2 h3, le _ (by omega) h2 h3⟩
    have mono {i : ℕ} : ∀ {j}, i < j → j ≤ n → s i < s j := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => exact fun h => (step (by omega)).1
      | succ j _ ih => exact fun h => (ih (by omega)).trans (step (by omega)).1
    have bad {i j : ℕ} (hij : i < j) (hj : j ≤ n) : ¬ (tail (s i)).Sublist (tail (s j)) := by
      intro h
      obtain ⟨h1, h2, h3⟩ := old (hij.le.trans hj)
      obtain ⟨h4, h5, h6⟩ := old hj
      refine good (s i) (s j) (by omega) (mono hij hj) (by omega) ?_
      rw [block_eq_cons, block_eq_cons, h3, h6]
      exact h.cons_cons _
    have clock := clock_lt_finish ((inflating_block 0).rise 1) (D := 2) n L
      (fun i => s (i + 1) + 2) (fun i => tail (s (i + 1))) (r := List.Sublist)
      (size := List.length)
      (fun p hp => by
        have := List.mem_map_of_mem (f := Prod.fst) hp
        simp only [dims, List.mem_range'_1, tail, List.length_map, List.length_range'] at this
        exact ⟨by omega, box p hp⟩)
      (fun i hi => by
        obtain ⟨h1, h2, h3⟩ := old (i := i + 1) (by omega)
        exact cover _ (letters (by omega) (by omega) h3)
          (bad (i := 0) (by omega) (by omega)))
      (fun i _ => by simp [tail])
      (fun i hi => by
        have := (step (i := i + 1) (by omega)).2
        have h : Wainer.rise Nat.succ 1 (s (i + 1) + 2 + 1) = _ := ArrowBases.rise_one _
        change _ ≤ Wainer.rise Nat.succ 1 _
        omega)
      (fun i j hij hj => bad (by omega) (by omega))
    have count (j : ℕ) : boxes L j ≤ 1 := by
      rw [boxes, dims]
      exact List.nodup_iff_count_le_one.mp List.nodup_range' j
    have first := (step (Nat.zero_le n)).2
    change s 1 ≤ 2 * 2 + 2 at first
    have value : finish (Wainer.rise (Wainer.block 0) 1) (boxes L) (s 1 + 2) 2 ≤
        Wainer.block 1 9 := by
      refine (finish_le_iterate ((inflating_block 0).rise 1) fun j _ => count j).trans ?_
      refine (iterate_le_iterate (((inflating_block 0).rise 1).rise 2)
        (by omega : 1 * (2 + 1) ≤ 9) (by omega : s 1 + 2 + 1 ≤ 9)).trans ?_
      rw [rise_rise]
      have top (n : ℕ) (hn : 4 ≤ n) :
          (Wainer.rise (Wainer.block 0) (1 + 2))^[n] n ≤ Wainer.block 1 n :=
        rise_level_mono (inflating_block 0) (by omega : 1 ≤ n) hn
      exact top 9 (by decide)
    have := clock.trans value
    obtain ⟨h1, h2, h3⟩ := old le_rfl
    refine ⟨by have := (step le_rfl).1; omega, by omega, ?_⟩
    rw [succ]
    exact val _ (by omega) h2 h3
  have := key (Wainer.block 1 9)
  omega

/-- After a block without the repeated letter, every later block is made of at most two words that
avoid it. -/
theorem Good.le_of_gap (good : Good x M) (same : x 2 = x 1) {b c : Fin 3}
    (third : ∀ l, l ≠ x 1 → l = b ∨ l = c) {q : ℕ} (hq : q + 1 ≤ M)
    (gap : ∀ r, q < r → r ≤ 2 * q + 2 → x r ≠ x 1) : M ≤ Wainer.block 1 ((2 * q + 6) ^ 3) := by
  obtain ⟨L, dims, box, cover⟩ := exists_cover b c (block x (q + 1)) fun l hl => by
    obtain ⟨r, h1, h2, rfl⟩ := mem_block.mp hl
    exact third _ (gap r (by omega) (by omega))
  rw [length_block] at dims
  have dim {p : ℕ × Set (List (Fin 3))} (hp : p ∈ L) : p.1 ≤ q + 2 := by
    have := List.mem_map_of_mem (f := Prod.fst) hp
    rw [dims, List.mem_range'_1] at this
    omega
  have len : L.length = q + 2 := by simpa using congrArg List.length dims
  let L' := L ++ (L ×ˢ L).map fun p => (p.1.1 + p.2.1, join (x 1) p.1.2 p.2.2)
  have count (j : ℕ) : boxes L' j ≤ (q + 2) + (q + 2) * (q + 2) := by
    refine List.count_le_length.trans (le_of_eq ?_)
    simp [L', len, List.length_product]
  have clock := clock_lt_finish (inflating_block 0) (D := 2 * (q + 2)) (M - (q + 1)) L'
    (fun i => q + 3 + i) (fun i => block x (q + 2 + i)) (r := List.Sublist) (size := List.length)
    (fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨by have := dim hp; omega, box p hp⟩
      · obtain ⟨⟨s, t⟩, hst, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hs, ht⟩ := List.mem_product.mp hst
        have := dim hs
        have := dim ht
        exact ⟨by dsimp only; omega, box_join _ rfl (box s hs) (box t ht)⟩)
    (fun i hi => by
      have avoid : ¬ (block x (q + 1)).Sublist (block x (q + 2 + i)) :=
        good _ _ (by omega) (by omega) (by omega)
      by_cases mem : x 1 ∈ block x (q + 2 + i)
      · obtain ⟨u, v, eq, hu⟩ := List.eq_append_cons_of_mem mem
        have hv : x 1 ∉ v := by
          intro hv
          refine good 1 (q + 2 + i) le_rfl (by omega) (by omega) ?_
          rw [block_one, same, eq]
          exact ((List.singleton_sublist.mpr hv).cons_cons _).trans (List.sublist_append_right _ _)
        rw [eq] at avoid ⊢
        obtain ⟨s, hs, hus⟩ := cover u (fun l hl => third l fun e => hu (e ▸ hl))
          fun h => avoid (h.trans (List.sublist_append_left _ _))
        obtain ⟨t, ht, hvt⟩ := cover v (fun l hl => third l fun e => hv (e ▸ hl))
          fun h => avoid (h.trans ((List.sublist_cons_self _ _).trans
            (List.sublist_append_right _ _)))
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_product.mpr ⟨hs, ht⟩)), u, hus, v, hvt, rfl⟩
      · obtain ⟨p, hp, h⟩ := cover _ (fun l hl => third l fun e => mem (e ▸ hl)) avoid
        exact ⟨p, List.mem_append_left _ hp, h⟩)
    (fun i _ => by simp; omega) (fun i _ => le_rfl)
    (fun i j hij hj => good _ _ (by omega) (by omega) (by omega))
  have value := clock.trans (finish_le_iterate (inflating_block 0) fun j _ => count j)
  have cube : ((q + 2) + (q + 2) * (q + 2)) * (2 * (q + 2) + 1) ≤ (2 * q + 6) ^ 3 := by
    ring_nf
    omega
  have base : 2 * q + 6 ≤ (2 * q + 6) ^ 3 := Nat.le_self_pow (by decide) _
  have := value.trans ((iterate_le_iterate ((inflating_block 0).rise _) cube
    (by omega : q + 3 + 0 + 1 ≤ (2 * q + 6) ^ 3)).trans
      (rise_level_mono (inflating_block 0) (by omega : 1 ≤ (2 * q + 6) ^ 3)
        (by omega : 2 * (q + 2) + 1 ≤ (2 * q + 6) ^ 3)))
  have : q + 3 + (M - (q + 1)) + 1 ≤ Wainer.block 1 ((2 * q + 6) ^ 3) := this
  omega

/-! ## Graham's number -/

open ArrowBases

theorem two_mul_grahamSeq_le (j : ℕ) : 2 * grahamSeq j + 25 ≤ grahamSeq (j + 1) := by
  have pos := add_four_le_grahamSeq j
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ grahamSeq j)
  change _ ≤ threes (grahamSeq j)
  rw [hn]
  have := two_mul_threes_le n
  have := add_nine_le_threes n
  omega

/-- One stretch costs two steps of Graham's sequence. -/
theorem stretch_le_grahamSeq {p j : ℕ} (h : p < grahamSeq j) :
    stretch p + 3 ≤ grahamSeq (j + 2) := by
  have big := two_mul_grahamSeq_le j
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ grahamSeq (j + 1))
  have h1 : stretch p ≤ threes (2 * (p + 2)) := block_le_threes (by omega)
  have h2 : threes (2 * (p + 2)) ≤ threes n := threes_strict.monotone (by omega)
  have h3 := two_mul_threes_le n
  change _ ≤ threes (grahamSeq (j + 1))
  rw [hn]
  omega

theorem rounds_lt_grahamSeq (n : ℕ) : round^[n] 2 < grahamSeq (4 * n) := by
  induction n with
  | zero => exact (by decide : 2 < 4)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := stretch_le_grahamSeq ih
    have h2 := stretch_le_grahamSeq (by omega :
      stretch (ThreeLetterBound.round^[n] 2) + 1 < grahamSeq (4 * n + 2))
    rw [ThreeLetterBound.round, show 4 * (n + 1) = 4 * n + 2 + 2 by ring]
    omega

theorem cube_le_grahamSeq {q j : ℕ} (h : q + 3 ≤ grahamSeq j) :
    (2 * q + 6) ^ 3 ≤ grahamSeq (j + 3) := by
  have h1 := two_mul_grahamSeq_le j
  have h2 := two_mul_grahamSeq_le (j + 1)
  have small : 2 * q + 6 ≤ 3 ^ (2 * q + 6) := (Nat.lt_pow_self (by decide)).le
  calc (2 * q + 6) ^ 3 = (2 * q + 6) * (2 * q + 6) * (2 * q + 6) := by ring
    _ ≤ 3 ^ (2 * q + 6) * 3 ^ (2 * q + 6) := Nat.mul_le_mul (sq_le_three_pow _) small
    _ = arrow3 1 (2 * (2 * q + 6)) := by rw [arrow3_one, two_mul (2 * q + 6), ← pow_add]
    _ ≤ arrow3 (2 * (2 * q + 6)) (2 * (2 * q + 6)) := arrow3_level_mono (by omega) (by omega)
    _ ≤ threes (2 * (2 * q + 6) + 1) :=
      arrow3_le_threes_succ (by have := add_nine_le_threes (2 * (2 * q + 6)); omega)
    _ ≤ threes (grahamSeq (j + 2)) := threes_strict.monotone (by
      change _ ≤ grahamSeq (j + 1 + 1)
      omega)

/-- A word on three letters in which no block embeds in a later one has fewer than `g₄₀` blocks. -/
theorem Good.lt_grahamSeq (good : Good x M) : M < grahamSeq 40 := by
  have mono := grahamSeq_strictMono.monotone
  rcases eq_or_ne (x 2) (x 1) with same | different
  · obtain ⟨b, c, third⟩ : ∃ b c, ∀ l, l ≠ x 1 → l = b ∨ l = c := by
      generalize x 1 = a
      decide +revert
    have start : stretch 7 + 3 ≤ grahamSeq (1 + 2) :=
      stretch_le_grahamSeq ((by decide : 7 < 4 + 9).trans_le (add_nine_le_threes 4))
    rw [show stretch 7 = Wainer.block 1 9 from rfl] at start
    generalize hj : 1 + 2 = j at start
    rcases Nat.lt_or_ge M (Wainer.block 1 9 + 1) with small | large
    · exact (by omega : M < grahamSeq j).trans_le (mono (by omega))
    obtain ⟨q, -, hq, -, gap⟩ := good.exists_gap same third (by omega)
    have h1 := good.le_of_gap same third (by omega) gap
    have h2 := cube_le_grahamSeq (by omega : q + 3 ≤ grahamSeq j)
    have h3 := two_mul_grahamSeq_le (j + 3)
    have h4 := stretch_le_grahamSeq (by omega : (2 * q + 6) ^ 3 < grahamSeq (j + 3 + 1))
    have h5 : Wainer.block 1 ((2 * q + 6) ^ 3) ≤ stretch ((2 * q + 6) ^ 3) :=
      (inflating_block 1).strict.monotone (by omega)
    exact (by omega : M < grahamSeq (j + 3 + 1 + 2)).trans_le (mono (by omega))
  · obtain ⟨c, third⟩ : ∃ c, ∀ l, l = x 1 ∨ l = x 2 ∨ l = c := by
      generalize x 1 = a, x 2 = b at *
      decide +revert
    exact (good.le_rounds third 9 2 ∅ le_rfl (by simp) (by simp)).trans_lt (rounds_lt_grahamSeq 10)

end Googology.ThreeLetterBound
