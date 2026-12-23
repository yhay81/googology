import Googology.Notation.ResidualBox
import Mathlib.Data.List.Range

/-!
# Two-letter words that avoid a word

A word on the letters `b` and `c` that does not contain `P = p₁ p₂ … pₙ` as a subsequence can be cut
at the first `p₁`, the first `p₂` after it, and so on. In front of each cut there is a run of the
other letter, and the matching stops before `pₙ` is found. So the word consists of `d ≤ n` runs with
fixed letters between them. For each `d` these words are a box of dimension `d`, because a longer
run contains a shorter one.

In Friedman's problem for one word on two letters, the block at position `k` has `k + 1` letters and
later blocks avoid it. They lie in one box of each dimension from 1 to `k + 1`, which bounds the
word by three iterations of level `k + 1` at `k + 2`, and so by level ω at `k + 2`.
-/

namespace Googology.WordBox

open DiagonalScale ResidualBox

variable {α : Type*}

/-- The boxes for the subsequence order on words, measured by their length. -/
abbrev WBox (d : ℕ) (Y : Set (List α)) : Prop := Box List.Sublist List.length d Y

/-- The runs of one letter are a box of dimension 1. -/
theorem box_run (q : α) : WBox 1 {w | ∃ n, w = List.replicate n q} := by
  rintro _ ⟨n, rfl⟩
  refine ⟨(List.range n).map fun i => {List.replicate i q}, by simp, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hZ
    rintro _ rfl _ rfl
    exact List.Sublist.refl _
  · rintro _ ⟨i, rfl⟩ h
    refine ⟨_, List.mem_map_of_mem (List.mem_range.mpr ?_), rfl⟩
    by_contra! le
    exact h (List.replicate_sublist_replicate q |>.mpr le)

theorem residual {d : ℕ} {Y : Set (List α)} (hY : WBox d Y) {y : List α} (hy : y ∈ Y) :
    ∃ L : List (Set (List α)), L.length ≤ y.length ∧ (∀ Z ∈ L, ∃ e, d = e + 1 ∧ WBox e Z) ∧
      ∀ z ∈ Y, ¬ y.Sublist z → ∃ Z ∈ L, z ∈ Z := by
  cases d with
  | zero => exact ⟨[], by simp, by simp, fun z hz h => absurd (hY y hy z hz) h⟩
  | succ d =>
    obtain ⟨L, hL, box, cover⟩ := hY y hy
    exact ⟨L, hL, fun Z hZ => ⟨d, rfl, box Z hZ⟩, cover⟩

/-- The words from one box, a fixed letter, and the words from another box. -/
def join (a : α) (Y Z : Set (List α)) : Set (List α) := {w | ∃ y ∈ Y, ∃ z ∈ Z, w = y ++ a :: z}

/-- If `y a z` does not embed in `y' a z'`, then `y` does not embed in `y'` or `z` not in `z'`. So
the dimensions add up. -/
theorem box_join (a : α) {n : ℕ} : ∀ {d e : ℕ} {Y Z : Set (List α)}, d + e = n → WBox d Y →
    WBox e Z → WBox n (join a Y Z) := by
  induction n with
  | zero =>
    rintro d e Y Z h hY hZ _ ⟨y, hy, z, hz, rfl⟩ _ ⟨y', hy', z', hz', rfl⟩
    obtain ⟨rfl, rfl⟩ : d = 0 ∧ e = 0 := by omega
    exact (hY y hy y' hy').append ((hZ z hz z' hz').cons_cons a)
  | succ n ih =>
    rintro d e Y Z h hY hZ _ ⟨y, hy, z, hz, rfl⟩
    obtain ⟨L, hL, boxL, coverL⟩ := residual hY hy
    obtain ⟨R, hR, boxR, coverR⟩ := residual hZ hz
    refine ⟨L.map (join a · Z) ++ R.map (join a Y ·), by simp; omega, fun W hW => ?_, ?_⟩
    · rcases List.mem_append.mp hW with hW | hW
      · obtain ⟨Y', hY', rfl⟩ := List.mem_map.mp hW
        obtain ⟨d', rfl, box⟩ := boxL Y' hY'
        exact ih (by omega) box hZ
      · obtain ⟨Z', hZ', rfl⟩ := List.mem_map.mp hW
        obtain ⟨e', rfl, box⟩ := boxR Z' hZ'
        exact ih (by omega) hY box
    · rintro _ ⟨y', hy', z', hz', rfl⟩ not
      by_cases le : y.Sublist y'
      · obtain ⟨W, hW, mem⟩ := coverR z' hz' fun h => not (le.append (h.cons_cons a))
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hW), y', hy', z', mem, rfl⟩
      · obtain ⟨W, hW, mem⟩ := coverL y' hy' le
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hW), y', mem, z', hz', rfl⟩

/-- The words on `b` and `c` that avoid `P` are covered by one box of each dimension from 1 to the
length of `P`. -/
theorem exists_cover (b c : α) : ∀ P : List α, (∀ l ∈ P, l = b ∨ l = c) →
    ∃ L : List (ℕ × Set (List α)), L.map Prod.fst = List.range' 1 P.length ∧
      (∀ p ∈ L, WBox p.1 p.2) ∧
      ∀ w : List α, (∀ l ∈ w, l = b ∨ l = c) → ¬ P.Sublist w → ∃ p ∈ L, w ∈ p.2
  | [], _ => ⟨[], rfl, by simp, fun w _ h => absurd (List.nil_sublist w) h⟩
  | p :: P, hP => by
    obtain ⟨L, dims, box, cover⟩ := exists_cover b c P fun l hl => hP l (List.mem_cons_of_mem _ hl)
    obtain ⟨q, hq⟩ : ∃ q, ∀ l, l = b ∨ l = c → l = p ∨ l = q := by
      rcases hP p List.mem_cons_self with rfl | rfl
      · exact ⟨c, fun _ h => h⟩
      · exact ⟨b, fun _ h => h.symm⟩
    let run : Set (List α) := {w | ∃ n, w = List.replicate n q}
    refine ⟨(1, run) :: L.map fun s => (s.1 + 1, join p run s.2), ?_, ?_, fun w hw not => ?_⟩
    · have : (L.map fun s => s.1 + 1) = (L.map Prod.fst).map (1 + ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun s _ => Nat.add_comm _ _
      rw [List.map_cons, List.map_map, List.length_cons, List.range'_succ]
      refine congrArg _ (this.trans ?_)
      rw [dims, List.map_add_range']
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact box_run q
      · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs
        exact box_join p (Nat.add_comm 1 s.1) (box_run q) (box s hs')
    · by_cases mem : p ∈ w
      · obtain ⟨u, v, rfl, first⟩ := List.eq_append_cons_of_mem mem
        have hu : u = List.replicate u.length q := List.eq_replicate_iff.mpr ⟨rfl, fun l hl =>
          (hq l (hw l (List.mem_append_left _ hl))).resolve_left fun h => first (h ▸ hl)⟩
        obtain ⟨s, hs, hv⟩ := cover v (fun l hl => hw l (by simp [hl])) fun h =>
          not ((h.cons_cons p).trans (List.sublist_append_right u _))
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hs), u, ⟨_, hu⟩, v, hv, rfl⟩
      · exact ⟨_, List.mem_cons_self, w.length, List.eq_replicate_iff.mpr ⟨rfl, fun l hl =>
          (hq l (hw l hl)).resolve_left fun h => mem (h ▸ hl)⟩⟩

/-! ## One word on two letters -/

/-- The block from position `j` through position `2 * j` of a word given as a function. -/
def block (x : ℕ → α) (j : ℕ) : List α := (List.range' j (j + 1)).map x

@[simp] theorem length_block (x : ℕ → α) (j : ℕ) : (block x j).length = j + 1 := by simp [block]

theorem mem_block {x : ℕ → α} {j : ℕ} {l : α} :
    l ∈ block x j ↔ ∃ q, j ≤ q ∧ q ≤ 2 * j ∧ x q = l := by
  simp only [block, List.mem_map, List.mem_range'_1]
  exact exists_congr fun q => ⟨fun h => ⟨h.1.1, by omega, h.2⟩, fun h => ⟨by omega, h.2.2⟩⟩

/-- The same block of a word given as a list. The letter `d` stands at the positions outside. -/
theorem block_getD (w : List α) (d : α) {j : ℕ} (hj : 0 < j) (h : 2 * j ≤ w.length) :
    block (fun q => w.getD (q - 1) d) j = (w.drop (j - 1)).take (j + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    rw [length_block] at h1
    have inside : j - 1 + n < w.length := by omega
    simp [block, show j + n - 1 = j - 1 + n by omega, inside]

/-- A word on two letters without nested blocks from position `k` on ends before level ω at `k + 2`.
The letters before position `k` are not restricted. -/
theorem two_letters_le {x : ℕ → α} {b c : α} {k e : ℕ} (hk : 1 ≤ k)
    (letters : ∀ q, k ≤ q → q ≤ e → x q = b ∨ x q = c)
    (bad : ∀ i j, k ≤ i → i < j → 2 * j ≤ e → ¬ (block x i).Sublist (block x j)) :
    e ≤ Wainer.block 1 (k + 2) := by
  have level := inflating_block 0 |>.rise
  have double {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ Wainer.rise Nat.succ (k + 1) n := by
    have := rise_level_mono (inflating_block 0) hn (by omega : 1 ≤ k + 1)
    have h : Wainer.rise Nat.succ 1 n = n + n := ArrowBases.rise_one n
    change Wainer.rise Nat.succ 1 n ≤ Wainer.rise Nat.succ (k + 1) n at this
    omega
  suffices h : e ≤ (Wainer.rise Nat.succ (k + 1))^[3] (k + 2) from
    h.trans (Function.monotone_iterate_of_id_le (fun _ => (level (k + 1)).strict.le_apply)
      (by omega : 3 ≤ k + 2) (k + 2))
  have grow (n : ℕ) : n ≤ Wainer.rise Nat.succ (k + 1) n := (level (k + 1)).strict.le_apply
  rcases Nat.lt_or_ge e (2 * (k + 2)) with short | long
  · exact short.le.trans ((double (by omega)).trans ((grow _).trans (grow _)))
  have good (j : ℕ) (h : k ≤ j) (h' : 2 * j ≤ e) : ∀ l ∈ block x j, l = b ∨ l = c := by
    intro l hl
    obtain ⟨q, h1, h2, rfl⟩ := mem_block.mp hl
    exact letters q (by omega) (by omega)
  obtain ⟨L, dims, box, cover⟩ := exists_cover b c (block x k) (good k le_rfl (by omega))
  rw [length_block] at dims
  have count (j : ℕ) : boxes L j ≤ 1 := by
    rw [boxes, dims]
    exact List.nodup_iff_count_le_one.mp List.nodup_range' j
  have clock := clock_lt_finish (inflating_block 0) (D := k + 1) (e / 2 - k) L
    (fun i => k + 2 + i) (fun i => block x (k + 1 + i)) (r := List.Sublist) (size := List.length)
    (fun p hp => by
      have := List.mem_map_of_mem (f := Prod.fst) hp
      rw [dims, List.mem_range'_1] at this
      exact ⟨by omega, box p hp⟩)
    (fun i hi => cover _ (good _ (by omega) (by omega))
      (bad _ _ le_rfl (by omega) (by omega)))
    (fun i _ => by simp; omega) (fun i _ => le_rfl)
    (fun i j hij hj => bad _ _ (by omega) (by omega) (by omega))
  have low : finish Nat.succ (boxes L) (k + 2) k ≤ Wainer.rise Nat.succ (k + 1) (k + 2) := by
    refine (finish_le_iterate (inflating_block 0) fun j _ => count j).trans ?_
    rw [Nat.one_mul]
    refine ((level k).strict.monotone.iterate (k + 1)
      ((level k).lt (by omega : 1 ≤ k + 2))).trans ?_
    rw [← Function.iterate_succ_apply]
    exact le_rfl
  have high := clock.trans (iterate_le_iterate (level (k + 1)) (count (k + 1)) low)
  change k + 2 + (e / 2 - k) + 1 ≤ _ at high
  refine (by omega : e ≤ 2 * (k + 2 + (e / 2 - k) + 1)).trans ((Nat.mul_le_mul_left 2 high).trans
    (double ?_))
  exact (by omega : 1 ≤ k + 2).trans ((grow _).trans (grow _))

end Googology.WordBox
