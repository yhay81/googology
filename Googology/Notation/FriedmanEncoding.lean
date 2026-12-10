module

import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log

/-!
# Encoding a bad sequence of words in a single word

Put a marker at each position 2^(t+1) - 1 (counting from one). Every interval
[i, 2i] then has exactly one marker. We place the input words between markers
so that each such interval contains a whole word on at least one side. This can be the one-letter
word we insert before the input sequence, using a third fresh letter.
-/

namespace Googology.FriedmanEncoding

/-- A unique marker in the target forces a sublist embedding to respect the split. -/
private theorem split_marker {α : Type} {a : α} {u v s t : List α}
    (hs : a ∉ s) (ht : a ∉ t) (h : (u ++ a :: v).Sublist (s ++ a :: t)) :
    u.Sublist s ∧ v.Sublist t := by
  induction s generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨List.nil_sublist _, List.cons_sublist_cons.mp h⟩
    | cons x u =>
      have h' : (u ++ a :: v).Sublist t := h.of_cons_cons
      exact False.elim (ht (h'.subset (by simp)))
  | cons b s ih =>
    have hs' : a ∉ s := fun ha => hs (List.mem_cons_of_mem b ha)
    rcases List.sublist_cons_iff.mp h with h | ⟨r, he, h⟩
    · obtain ⟨hl, hr⟩ := ih hs' h
      exact ⟨hl.cons _, hr⟩
    · cases u with
      | nil => exact False.elim (hs (List.mem_cons.mpr (.inl (List.cons.inj he).1)))
      | cons x u =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨hl, hr⟩ := ih (u := u) hs' h
        exact ⟨hl.cons_cons _, hr⟩

variable {α : Type}

/-- Block t consists of this body followed by a marker. We use `none` for the
marker, `some none` for padding, and `some (some a)` for a letter a. -/
private def body (p : ℕ → List α) (t : ℕ) : List (Option (Option α)) :=
  List.replicate (t - 1) (some none) ++ (p t).map (fun a => some (some a)) ++
    List.replicate (2 ^ t - 1 - (t - 1) - (p t).length) (some none)

private theorem no_marker (p : ℕ → List α) (t : ℕ) : none ∉ body p t := by
  simp [body, List.mem_replicate]

private theorem fits (t : ℕ) : 2 * t ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    have : 0 < 2 ^ t := Nat.pow_pos (by decide)
    omega

variable {p : ℕ → List α} (hlen : ∀ t, (p t).length ≤ t)

include hlen in
private theorem length_body (t : ℕ) : (body p t).length = 2 ^ t - 1 := by
  simp only [body, List.length_append, List.length_map, List.length_replicate]
  have := hlen t
  have := fits t
  omega

private theorem decode {u : List α} {s : ℕ}
    (h : (u.map (fun a => some (some a))).Sublist (body p s)) : u.Sublist (p s) := by
  simpa [body, List.filterMap_append, List.filterMap_map, List.filterMap_replicate,
    Function.comp_def, Option.join] using h.filterMap Option.join

private theorem left_word {t d : ℕ} (hd : d < t) :
    ((p t).map (fun a => some (some a))).Sublist ((body p t).drop d) := by
  unfold body
  rw [List.append_assoc, List.drop_append_of_le_length (by rw [List.length_replicate]; omega)]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

include hlen in
private theorem right_word {t d : ℕ} (hd : t ≤ d) :
    ((p (t + 1)).map (fun a => some (some a))).Sublist
      ((body p (t + 1)).take (2 * d + 1)) := by
  unfold body
  rw [List.take_append, List.take_of_length_le (by
    rw [List.length_append, List.length_replicate, List.length_map]
    have := hlen (t + 1)
    omega)]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

private def code (p : ℕ → List α) : ℕ → List (Option (Option α))
  | 0 => []
  | t + 1 => code p t ++ (body p t ++ [none])

include hlen in
private theorem length_code (n : ℕ) : (code p n).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [code, List.length_append, List.length_append, ih, length_body hlen, pow_succ]
    have : 0 < 2 ^ n := Nat.pow_pos (by decide)
    simp only [List.length_singleton]
    omega

private theorem extend (p : ℕ → List α) {t n : ℕ} (h : t ≤ n) :
    ∃ tail, code p n = code p t ++ tail := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨tail, he⟩ := ih
    rw [code, he, List.append_assoc]
    exact ⟨_, rfl⟩

include hlen in
/-- Write i = 2^t + d. The window starts d letters into block t and takes
exactly 2d + 1 letters of the following block after the unique marker. -/
private theorem window {i n : ℕ} (hi : 0 < i) (hi' : 2 * i ≤ (code p n).length) :
    ∃ t d : ℕ, t + 2 ≤ n ∧ d < 2 ^ t ∧ i = 2 ^ t + d ∧
      ((code p n).drop (i - 1)).take (i + 1) =
        (body p t).drop d ++ none :: (body p (t + 1)).take (2 * d + 1) := by
  let t := Nat.log 2 i
  let d := i - 2 ^ t
  have hlo : 2 ^ t ≤ i := Nat.pow_log_le_self 2 hi.ne'
  have hhi : i < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) i
  rw [pow_succ] at hhi
  have hd : d < 2 ^ t := by unfold d; omega
  have he : i = 2 ^ t + d := (Nat.add_sub_of_le hlo).symm
  have ht : t + 1 < n := by
    rw [length_code hlen] at hi'
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  refine ⟨t, d, ht, hd, he, ?_⟩
  obtain ⟨tail, hc⟩ := extend p (show t + 2 ≤ n from ht)
  have hcode : code p n =
      code p t ++ (body p t ++ none :: (body p (t + 1) ++ none :: tail)) := by
    rw [hc, code, code]
    simp [List.append_assoc]
  rw [hcode, show i - 1 = (code p t).length + d by rw [length_code hlen]; omega,
    ← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by
      rw [length_body hlen]; omega), List.take_append, List.take_of_length_le (by
      rw [List.length_drop, length_body hlen]; omega),
    show i + 1 - ((body p t).drop d).length = 2 * d + 1 + 1 by
      rw [List.length_drop, length_body hlen]; omega,
    List.take_succ_cons, List.take_append_of_le_length (by
      rw [length_body hlen, pow_succ]; omega)]

include hlen in
private theorem bad_windows {n : ℕ}
    (bad : ∀ t s, 0 < t → t < s → s < n → ¬ (p t).Sublist (p s)) :
    ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ (code p n).length →
      ¬ (((code p n).drop (i - 1)).take (i + 1)).Sublist
        (((code p n).drop (j - 1)).take (j + 1)) := by
  intro i j hi hij hj h
  obtain ⟨t, d, _, hd, hi', wi⟩ := window hlen hi (n := n) (by omega)
  obtain ⟨s, e, hs, he, hj', wj⟩ := window hlen (hi.trans hij) hj
  rw [wi, wj] at h
  obtain ⟨hl, hr⟩ := split_marker
    (fun ha => no_marker p s ((List.drop_sublist e _).subset ha))
    (fun ha => no_marker p (s + 1) ((List.take_sublist (2 * e + 1) _).subset ha)) h
  -- In the same block the earlier window has a longer part before the marker.
  have hts : t < s := by
    by_contra! hst
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hst
    have hlength := hl.length_le
    rw [List.length_drop, List.length_drop, length_body hlen, length_body hlen] at hlength
    omega
  -- If the start cuts past the leading padding, the end covers the next word.
  by_cases hdt : d < t
  · apply bad t s (by omega) hts (by omega)
    exact decode (((left_word hdt).trans hl).trans (List.drop_sublist _ _))
  · apply bad (t + 1) (s + 1) (by omega) (by omega) (by omega)
    exact decode (((right_word hlen (le_of_not_gt hdt)).trans hr).trans (List.take_sublist _ _))

/-- Block zero is just a marker. Give block one its own letter, then use
the original words in order, starting in block two. -/
private def payload {m : ℕ} (u : Fin m → List α) : ℕ → List (Option α)
  | 0 => []
  | 1 => [none]
  | t + 2 => if h : t < m then (u ⟨t, h⟩).map some else []

private theorem payload_length {m : ℕ} {u : Fin m → List α}
    (hu : ∀ i, (u i).length ≤ i.val + 2) : ∀ t, (payload u t).length ≤ t := by
  rintro (_ | _ | t)
  · simp [payload]
  · simp [payload]
  · by_cases ht : t < m
    · simpa [payload, ht] using hu ⟨t, ht⟩
    · simp [payload, ht]

private theorem payload_bad {m : ℕ} {u : Fin m → List α}
    (hu : ∀ i j, i < j → ¬ (u i).Sublist (u j)) :
    ∀ t s, 0 < t → t < s → s < m + 2 → ¬ (payload u t).Sublist (payload u s) := by
  intro t s ht hts hs
  obtain ⟨s, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  have hs' : s < m := by omega
  rw [payload, dite_eq_left hs']
  rcases t with _ | _ | t
  · omega
  · intro h
    have := h.subset (show none ∈ payload u 1 by simp [payload])
    simp at this
  · have ht' : t < m := by omega
    rw [payload, dite_eq_left ht']
    intro h
    obtain ⟨v, hv, he⟩ := List.sublist_map_iff.mp h
    apply hu ⟨t, ht'⟩ ⟨s, hs'⟩ (by simp; omega)
    exact (List.map_injective_iff.mpr (Option.some_injective α) he).symm ▸ hv

/-- Giving the three new letters distinct numbers preserves the forbidden-sublist condition. -/
private theorem renumber {k l : ℕ} (h : k + 3 ≤ l) (v : List (Option (Option (Option (Fin k)))))
    (bad : ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ v.length →
      ¬ ((v.drop (i - 1)).take (i + 1)).Sublist ((v.drop (j - 1)).take (j + 1))) :
    ∃ w : List (Fin l), w.length = v.length ∧
      ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ v.length →
        ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1)) := by
  obtain ⟨f⟩ : Nonempty (Option (Option (Option (Fin k))) ↪ Fin l) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_option, Fintype.card_fin]
      omega)
  refine ⟨v.map f, List.length_map _, ?_⟩
  intro i j hi hij hj hs
  simp only [← List.map_drop, ← List.map_take] at hs
  obtain ⟨u, hu, he⟩ := List.sublist_map_iff.mp hs
  exact bad i j hi hij hj ((List.map_injective_iff.mpr f.injective he).symm ▸ hu)

/-- A bad sequence of m words of lengths at most 2, 3, … gives a word of length
2^(m+2) - 1 with no earlier complete window embedding into a later one. -/
public theorem encode {k l m : ℕ} (h : k + 3 ≤ l) (u : Fin m → List (Fin k))
    (hu : ∀ i, (u i).length ≤ i.val + 2)
    (bad : ∀ i j, i < j → ¬ (u i).Sublist (u j)) :
    ∃ w : List (Fin l), w.length = 2 ^ (m + 2) - 1 ∧
      ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ 2 ^ (m + 2) - 1 →
        ¬ ((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1)) := by
  have hw := renumber h _ (bad_windows (payload_length hu) (payload_bad bad))
  rwa [length_code (payload_length hu)] at hw

end Googology.FriedmanEncoding
