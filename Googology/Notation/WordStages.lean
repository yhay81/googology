import Googology.Notation.BinaryArrow
import Googology.Notation.BlockWord
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Iterate

/-!
# Long descents of two-letter words

A tuple (z₁, …, zₖ) of natural numbers is written as the word 1^z₁ 2 1^z₂ 2 … 1^zₖ 2 followed by
any number of ones. Between words from tuples of the same length, embedding implies the
coordinatewise order. So a sequence of tuples in which no tuple is at most a later one gives a
sequence of words in which no word embeds in a later one. If the tuple at time t has sum at most t,
such sequences of k-tuples reach the k-th level of the Ackermann hierarchy.

A stage consists of such a sequence for a k that is as large as the current time. One stage turns
the time M into at least 3 ↑ᴹ M. At the start of the next stage k must grow, and a countdown
written in a second word pays for that. A countdown from n therefore gives n stages.
-/

namespace Googology.WordStages

open BlockWord (split_marker)

/-! ## Words for tuples -/

/-- The word 1^z₁ 2 1^z₂ 2 … 1^zₖ 2. -/
def enc (L : List ℕ) : List (Fin 4) := L.flatMap fun z => List.replicate z 1 ++ [2]

/-- Lengthen a word with ones. -/
def pad (w : List (Fin 4)) (t : ℕ) : List (Fin 4) := w ++ List.replicate t 1

/-- The word of L embeds in the word of L' for some numbers of final ones. -/
def Emb (L L' : List ℕ) : Prop := ∃ t t', (pad (enc L) t).Sublist (pad (enc L') t')

theorem enc_cons (z : ℕ) (L : List ℕ) : enc (z :: L) = List.replicate z 1 ++ 2 :: enc L := by
  simp [enc]

theorem enc_length (L : List ℕ) : (enc L).length = L.sum + L.length := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [enc_cons, List.length_append, List.length_replicate, List.length_cons, ih,
      List.sum_cons]
    omega

theorem count_pad_enc (L : List ℕ) (t : ℕ) : (pad (enc L) t).count 2 = L.length := by
  induction L with
  | nil => simp [pad, enc, List.count_replicate]
  | cons z L ih =>
    rw [pad] at ih ⊢
    rw [enc_cons, List.append_assoc, List.count_append, List.cons_append, List.count_cons_self, ih]
    simp [List.count_replicate]

theorem Emb.length_le {L L' : List ℕ} (h : Emb L L') : L.length ≤ L'.length := by
  obtain ⟨t, t', h⟩ := h
  simpa only [count_pad_enc] using h.count_le 2

/-- For tuples of the same length, embedding implies the coordinatewise order. -/
theorem Emb.forall₂ {L L' : List ℕ} (h : Emb L L') (len : L.length = L'.length) :
    List.Forall₂ (· ≤ ·) L L' := by
  obtain ⟨t, t', h⟩ := h
  induction L generalizing L' with
  | nil => rw [List.length_eq_zero_iff.mp len.symm]; exact .nil
  | cons z L ih =>
    cases L' with
    | nil => simp at len
    | cons z' L' =>
      have len : L.length = L'.length := by simpa using len
      simp only [pad, enc_cons, List.append_assoc, List.cons_append] at h
      have no : ∀ n, (2 : Fin 4) ∉ List.replicate n 1 := fun n h =>
        absurd (List.eq_of_mem_replicate h) (by decide)
      obtain ⟨h₁, h₂⟩ := split_marker (no _) (no _) (by
        rw [← pad, ← pad, count_pad_enc, count_pad_enc, len]) h
      exact .cons (by simpa using h₁.length_le) (ih len h₂)

/-- A one before a two does not occur in 2…21…1. -/
theorem not_one_two (n t : ℕ) :
    ¬[(1 : Fin 4), 2].Sublist (pad (enc (List.replicate n 0)) t) := by
  induction n with
  | zero =>
    intro h
    have := h.subset (show (2 : Fin 4) ∈ [1, 2] by decide)
    simp [pad, enc] at this
  | succ n ih =>
    intro h
    rw [List.replicate_succ, pad, enc_cons] at h
    simp only [List.replicate_zero, List.nil_append, List.cons_append,
      List.cons_sublist_cons'] at h
    rcases h with h | h
    · exact ih h
    · exact absurd h.1 (by decide)

theorem one_two_sublist (z t : ℕ) (L : List ℕ) :
    [(1 : Fin 4), 2].Sublist (pad (enc ((z + 1) :: L)) t) := by
  rw [pad, enc_cons, List.replicate_succ', List.append_assoc, List.append_assoc]
  refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  simp

/-- A tuple with a positive first entry is not below a tuple of zeros. -/
theorem not_emb_zeros (z n : ℕ) (L : List ℕ) : ¬Emb ((z + 1) :: L) (List.replicate n 0) :=
  fun ⟨t, t', h⟩ => not_one_two n t' ((one_two_sublist z t L).trans h)

/-- A tuple that starts with two ones is not below (1, 0, …, 0), of any length. -/
theorem not_emb_first (n : ℕ) (L : List ℕ) : ¬Emb (1 :: 1 :: L) (1 :: List.replicate n 0) := by
  rintro ⟨t, t', h⟩
  have h : [(1 : Fin 4), 2, 1, 2].Sublist (pad (enc (1 :: List.replicate n 0)) t') := by
    refine List.Sublist.trans ?_ h
    simp [pad, enc_cons]
  rw [pad, enc_cons, List.append_assoc, List.cons_append, ← pad] at h
  simp only [List.replicate_one, List.singleton_append, List.cons_sublist_cons] at h
  exact not_one_two n t' h

/-! ## Tuples -/

/-- From every time B there is a sequence of k-tuples during at least f B steps. The tuple at time
t has sum at most t, and no tuple is at most a later one. -/
def Tuples (k : ℕ) (f : ℕ → ℕ) : Prop := ∀ B, ∃ z : ℕ → List ℕ,
  (∀ t, B ≤ t → t < B + f B → (z t).length = k ∧ (z t).sum ≤ t) ∧
  ∀ t t', B ≤ t → t < t' → t' < B + f B → ¬List.Forall₂ (· ≤ ·) (z t) (z t')

theorem tuples_one : Tuples 1 (· + 1) := by
  intro B
  refine ⟨fun t => [2 * B - t], fun t h₁ _ => ⟨rfl, ?_⟩, fun t t' h₁ h₂ (h₃ : t' < B + (B + 1)) h => ?_⟩
  · simp only [List.sum_singleton]
    omega
  · simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at h
    omega

/-- A new first coordinate counts down from B. For each of its values we run through a sequence
for the old coordinates. After the first coordinate d there are h (d + 1) e steps, where e is what
the time leaves for the other coordinates. -/
theorem Tuples.succ {k : ℕ} {f : ℕ → ℕ} (hf : Tuples k f) (h : ℕ → ℕ → ℕ)
    (h₀ : ∀ e, h 0 e ≤ f e) (hs : ∀ d e, h (d + 1) e ≤ f e + h d (e + 1 + f e)) :
    Tuples (k + 1) fun B => h B 0 := by
  have claim : ∀ d e, ∃ z : ℕ → List ℕ,
      (∀ t, d + e ≤ t → t < d + e + h d e →
        ∃ a l, z t = a :: l ∧ a ≤ d ∧ l.length = k ∧ (z t).sum ≤ t) ∧
      ∀ t t', d + e ≤ t → t < t' → t' < d + e + h d e →
        ¬List.Forall₂ (· ≤ ·) (z t) (z t') := by
    intro d
    induction d with
    | zero =>
      intro e
      obtain ⟨z, h₁, h₂⟩ := hf e
      have le := h₀ e
      refine ⟨fun t => 0 :: z t, fun t a b => ?_, fun t t' a b c => ?_⟩
      · obtain ⟨u, v⟩ := h₁ t (by omega) (by omega)
        exact ⟨0, z t, rfl, le_rfl, u, by simpa using v⟩
      · rw [List.forall₂_cons]
        exact fun H => h₂ t t' (by omega) b (by omega) H.2
    | succ d ih =>
      intro e
      obtain ⟨z, h₁, h₂⟩ := hf e
      obtain ⟨z', h₁', h₂'⟩ := ih (e + 1 + f e)
      have le := hs d e
      refine ⟨fun t => if t < d + 1 + e + f e then (d + 1) :: z (t - (d + 1)) else z' t,
        fun t a b => ?_, fun t t' a b c => ?_⟩
      · by_cases ht : t < d + 1 + e + f e
        · simp only [ht, ite_true]
          obtain ⟨u, v⟩ := h₁ (t - (d + 1)) (by omega) (by omega)
          refine ⟨d + 1, _, rfl, le_rfl, u, ?_⟩
          rw [List.sum_cons]
          omega
        · simp only [ht, ite_false]
          obtain ⟨a, l, u₁, u₂, u₃⟩ := h₁' t (by omega) (by omega)
          exact ⟨a, l, u₁, by omega, u₃⟩
      · by_cases ht : t < d + 1 + e + f e
        · by_cases ht' : t' < d + 1 + e + f e
          · simp only [ht, ht', ite_true, List.forall₂_cons]
            exact fun H => h₂ (t - (d + 1)) (t' - (d + 1)) (by omega) (by omega) (by omega) H.2
          · simp only [ht, ht', ite_true, ite_false]
            obtain ⟨a, l, u₁, u₂, -⟩ := h₁' t' (by omega) (by omega)
            rw [u₁, List.forall₂_cons]
            exact fun H => absurd H.1 (by omega)
        · simp only [ht, show ¬t' < d + 1 + e + f e by omega, ite_false]
          exact h₂' t t' (by omega) b (by omega)
  intro B
  obtain ⟨z, h₁, h₂⟩ := claim B 0
  refine ⟨z, fun t a b => ?_, h₂⟩
  obtain ⟨a, l, u₁, -, u₂, u₃⟩ := h₁ t a b
  exact ⟨by rw [u₁, List.length_cons, u₂], u₃⟩

/-- For pairs the exact count from this construction is 2 ^ (B + 2) - (B + 3). -/
theorem tuples_two : Tuples 2 fun B => 2 ^ (B + 2) - (B + 3) := by
  have := tuples_one.succ (fun d e => 2 ^ (d + 1) * (e + 2) - (e + 3 + d))
    (fun e => by simp only [zero_add, pow_one]; omega) (fun d e => by
      have h : 2 ^ (d + 1 + 1) * (e + 2) = 2 * (2 ^ (d + 1) * (e + 2)) := by ring
      have h' : 2 ^ (d + 1) * (e + 1 + (e + 1) + 2) = 2 * (2 ^ (d + 1) * (e + 2)) := by ring
      have h₁ : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
      have h₂ : (d + 2) * (e + 2) ≤ 2 ^ (d + 1) * (e + 2) := Nat.mul_le_mul_right _ h₁
      have h₃ : (d + 2) * (e + 2) = d * e + 2 * d + 2 * e + 4 := by ring
      rw [h, h']
      omega)
  intro B
  have e : 2 ^ (B + 1) * (0 + 2) - (0 + 3 + B) = 2 ^ (B + 2) - (B + 3) := by
    rw [pow_succ 2 (B + 1)]
    omega
  simpa only [e] using this B

/-- A new coordinate iterates the previous length function. -/
theorem Tuples.iterate {k : ℕ} {f : ℕ → ℕ} (hf : Tuples k f) (mono : Monotone f) :
    Tuples (k + 1) fun B => f^[B + 1] 0 := by
  refine hf.succ (fun d e => f^[d + 1] e) (fun e => le_rfl) fun d e => ?_
  rw [Function.iterate_succ_apply]
  exact ((mono.iterate _) (by omega)).trans (Nat.le_add_left _ _)

theorem Tuples.mono {k : ℕ} {f g : ℕ → ℕ} (hf : Tuples k f) (le : ∀ B, g B ≤ f B) :
    Tuples k g := fun B => by
  obtain ⟨z, h₁, h₂⟩ := hf B
  have := le B
  exact ⟨z, fun t a b => h₁ t a (by omega), fun t t' a b c => h₂ t t' a b (by omega)⟩

theorem arrow3_iterate (k n : ℕ) : arrow3 (k + 1) n = (arrow3 k)^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, arrow3_succ_succ]

/-- With k + 3 coordinates there are sequences of length 3 ↑ᵏ⁺¹ B. -/
theorem tuples_arrow : ∀ k, Tuples (k + 3) (arrow3 (k + 1))
  | 0 => ((tuples_two.mono fun B => (by
      have : B < 2 ^ B := Nat.lt_two_pow_self
      rw [pow_add]
      omega : 3 * B + 1 ≤ _)).iterate fun a b h => by omega).mono fun B => by
      rw [Function.iterate_succ_apply, arrow3_iterate]
      exact Monotone.iterate_le_of_le (arrow3_mono 0) (fun a => (arrow3_zero a).trans_le (by omega)) _ _
  | k + 1 => ((tuples_arrow k).iterate (arrow3_mono _)).mono fun B => by
      rw [Function.iterate_succ_apply, arrow3_succ_zero, arrow3_iterate]

/-- With base 2 one coordinate fewer is enough: k + 2 coordinates give length 2 ↑ᵏ⁺¹ B. -/
theorem tuples_binaryArrow : ∀ k, Tuples (k + 2) (arrow 2 (k + 1))
  | 0 => tuples_two.mono fun B => by
      have : B < 2 ^ B := Nat.lt_two_pow_self
      rw [arrow_one, pow_add]
      omega
  | k + 1 => ((tuples_binaryArrow k).iterate (binaryArrow_strict _).monotone).mono fun B => by
      rw [Function.iterate_succ_apply, binaryArrow_iterate (k + 1) B, arrow]

/-! ## Stages -/

/-- One stage at time M reaches the time 3 ↑ᴹ M. -/
def jump (M : ℕ) : ℕ := arrow3 M M

theorem jump_mono : Monotone jump := by
  intro a b h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact (arrow3_zero 0).trans_le (Nat.zero_le _)
  · exact (arrow3_mono a h).trans (arrow3_level_mono h (ha.trans_le h))

theorem le_jump (M : ℕ) : M ≤ jump M := by
  have := three_mul_le_arrow3 M M
  unfold jump
  omega

/-- The first tuple of a stage. It has one coordinate more than the later tuples of the stage. -/
def head (M : ℕ) : List ℕ := 1 :: List.replicate (M + 4) 0

/-- A countdown from n gives n stages. At time r there are a tuple L r and the current value κ r of
the countdown. Tuples with the same value of the countdown do not embed in later ones (`same`).
The same holds for the tuples one step later (`next`), including the first tuple of the next
stage. The bound `reach` says how late the time is after a given number of stages. -/
structure Stages (n M R R' : ℕ) (κ : ℕ → ℕ) (L : ℕ → List ℕ) : Prop where
  le : R ≤ R'
  finish : jump^[n] M ≤ R' + 3
  first : 0 < n → R < R' ∧ L R = head M ∧ κ R = n - 1
  lt : ∀ r, R ≤ r → r < R' → κ r < n
  reach : ∀ r, R ≤ r → r < R' → jump^[n - 1 - κ r] M ≤ r + 3
  length : ∀ r, R ≤ r → r < R' → (enc (L r)).length ≤ 4 * r + 10
  shape : ∀ r, R ≤ r → r < R' → ∃ l, L r = 1 :: l ∧ 2 ≤ l.length
  anti : ∀ r r', R ≤ r → r < r' → r' < R' → κ r' ≤ κ r
  same : ∀ r r', R ≤ r → r < r' → r' < R' → κ r = κ r' → ¬Emb (L r) (L r')
  next : ∀ r r', R ≤ r → r < r' → r' + 1 < R' → κ r = κ r' → ¬Emb (L (r + 1)) (L (r' + 1))

theorem exists_stages : ∀ n M R, 1 ≤ M → M ≤ R + 3 → ∃ R' κ L, Stages n M R R' κ L
  | 0, M, R, _, hR => ⟨R, fun _ => 0, fun _ => [], by
      constructor <;> first | exact le_rfl | exact hR | (intros; omega)⟩
  | n + 1, M, R, hM, hR => by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    obtain ⟨z, hz, bad⟩ := tuples_arrow k (R + 3)
    -- The first stage ends at S. The tuple at time r has sum at most r + 2.
    obtain ⟨S, hS⟩ : ∃ S, S = R + 1 + arrow3 (k + 1) (R + 3) := ⟨_, rfl⟩
    have big : jump (k + 1) ≤ S + 3 :=
      (arrow3_mono (k + 1) hR).trans (by omega)
    obtain ⟨R', κ, L, H⟩ := exists_stages n (jump (k + 1)) S (hM.trans (le_jump _)) big
    have hz' : ∀ r, R + 1 ≤ r → r < S → (z (r + 2)).length = k + 3 ∧ (z (r + 2)).sum ≤ r + 2 :=
      fun r a b => hz (r + 2) (by omega) (by omega)
    have bad' : ∀ r r', R + 1 ≤ r → r < r' → r' < S →
        ¬Emb (1 :: 1 :: z (r + 2)) (1 :: 1 :: z (r' + 2)) := by
      intro r r' a b c h
      have h := h.forall₂ (by simp [hz' r a (by omega), hz' r' (by omega) c])
      simp only [List.forall₂_cons, le_rfl, true_and] at h
      exact bad (r + 2) (r' + 2) (by omega) (by omega) (by omega) h
    let L' : ℕ → List ℕ := fun r =>
      if r < S then if r = R then head (k + 1) else 1 :: 1 :: z (r + 2) else L r
    let κ' : ℕ → ℕ := fun r => if r < S then n else κ r
    have L₀ : L' R = head (k + 1) := by simp [L', show R < S by omega]
    have L₁ : ∀ r, R < r → r < S → L' r = 1 :: 1 :: z (r + 2) := fun r a b => by
      simp [L', b, show r ≠ R by omega]
    have L₂ : ∀ r, S ≤ r → L' r = L r := fun r a => by simp [L', show ¬r < S by omega]
    have κ₁ : ∀ r, r < S → κ' r = n := fun r a => by simp [κ', a]
    have κ₂ : ∀ r, S ≤ r → κ' r = κ r := fun r a => by simp [κ', show ¬r < S by omega]
    have hle := H.le
    refine ⟨R', κ', L', ⟨by omega, ?_, fun _ => ⟨by omega, L₀, κ₁ R (by omega)⟩,
      fun r a b => ?_, fun r a b => ?_, fun r a b => ?_, fun r a b => ?_,
      fun r r' a b c => ?_, fun r r' a b c => ?_, fun r r' a b c => ?_⟩⟩
    · rw [Function.iterate_succ_apply]
      exact H.finish
    · by_cases h : r < S
      · rw [κ₁ r h]; omega
      · rw [κ₂ r (by omega)]
        exact (H.lt r (by omega) b).trans (Nat.lt_succ_self n)
    · by_cases h : r < S
      · rw [κ₁ r h, show n + 1 - 1 - n = 0 by omega]
        exact hR.trans (by omega)
      · have h₁ := H.lt r (by omega) b
        have h₂ := H.reach r (by omega) b
        rwa [← Function.iterate_succ_apply,
          show (n - 1 - κ r).succ = n + 1 - 1 - κ r by omega, ← κ₂ r (by omega)] at h₂
    · by_cases h : r < S
      · rcases a.eq_or_lt with rfl | a
        · rw [L₀, enc_length]
          have : (head (k + 1)).sum = 1 := by simp [head]
          have : (head (k + 1)).length = k + 6 := by simp [head]
          omega
        · rw [L₁ r a h, enc_length]
          have := hz' r a h
          simp only [List.sum_cons, List.length_cons]
          omega
      · rw [L₂ r (by omega)]
        exact H.length r (by omega) b
    · by_cases h : r < S
      · rcases a.eq_or_lt with rfl | a
        · exact ⟨_, L₀, by simp⟩
        · exact ⟨_, L₁ r a h, by rw [List.length_cons, (hz' r a h).1]; omega⟩
      · rw [L₂ r (by omega)]
        exact H.shape r (by omega) b
    · by_cases h : r' < S
      · rw [κ₁ r' h, κ₁ r (by omega)]
      · rw [κ₂ r' (by omega)]
        by_cases h' : r < S
        · rw [κ₁ r h']
          exact (H.lt r' (by omega) c).le
        · rw [κ₂ r (by omega)]
          exact H.anti r r' (by omega) b c
    · by_cases h : r < S
      · by_cases h' : r' < S
        · intro _
          rw [L₁ r' (by omega) h']
          rcases a.eq_or_lt with rfl | a
          · rw [L₀]
            intro e
            have := e.length_le
            simp only [head, List.length_cons, List.length_replicate,
              (hz' r' (by omega) h').1] at this
            omega
          · rw [L₁ r a h]
            exact bad' r r' a b h'
        · intro e
          rw [κ₁ r h, κ₂ r' (by omega)] at e
          exact absurd (H.lt r' (by omega) c) (by omega)
      · rw [κ₂ r (by omega), κ₂ r' (by omega), L₂ r (by omega), L₂ r' (by omega)]
        exact H.same r r' (by omega) b c
    · by_cases h : r < S
      · by_cases h' : r' < S
        · intro _
          rw [L₁ (r + 1) (by omega) (by omega)]
          by_cases h'' : r' + 1 < S
          · rw [L₁ (r' + 1) (by omega) h'']
            exact bad' (r + 1) (r' + 1) (by omega) (by omega) h''
          · obtain rfl : S = r' + 1 := by omega
            have hn : 0 < n := by
              have := H.lt (r' + 1) le_rfl c
              omega
            rw [L₂ _ le_rfl, (H.first hn).2.1]
            exact not_emb_first _ _
        · intro e
          rw [κ₁ r h, κ₂ r' (by omega)] at e
          exact absurd (H.lt r' (by omega) (by omega)) (by omega)
      · rw [κ₂ r (by omega), κ₂ r' (by omega), L₂ (r + 1) (by omega), L₂ (r' + 1) (by omega)]
        exact H.next r r' (by omega) b c

/-! ## The long word -/

/-- The tuple that records the countdown. The last c + 1 values are written with zeros only. The
values c + 1 and c + 2 belong to the first two stages, which come before there is room for
c + 1 letters. -/
def counter (c κ : ℕ) : List ℕ :=
  if κ ≤ c then List.replicate (κ + 1) 0 else 1 :: List.replicate (κ - c - 1) 0

/-- The counter never embeds in a later, smaller counter. -/
theorem not_emb_counter {c κ κ' : ℕ} (h : κ' < κ) : ¬Emb (counter c κ) (counter c κ') := by
  intro e
  by_cases h₁ : κ ≤ c
  · have := e.length_le
    simp only [counter, h₁, h.le.trans h₁, ite_true, List.length_replicate] at this
    omega
  · by_cases h₂ : κ' ≤ c
    · simp only [counter, h₁, h₂, ite_true, ite_false] at e
      exact not_emb_zeros 0 _ _ e
    · have := e.length_le
      simp only [counter, h₁, h₂, ite_false, List.length_cons, List.length_replicate] at this
      omega

/-- A tuple of a stage never embeds in a counter. -/
theorem not_emb_shape {c κ : ℕ} (hκ : κ < c + 3) {l : List ℕ} (hl : 2 ≤ l.length) :
    ¬Emb (1 :: l) (counter c κ) := by
  intro e
  by_cases h : κ ≤ c
  · simp only [counter, h, ite_true] at e
    exact not_emb_zeros 0 _ _ e
  · have := e.length_le
    simp only [counter, h, ite_false, List.length_cons, List.length_replicate] at this
    omega

theorem enc_letters (L : List ℕ) (t : ℕ) : ∀ a ∈ pad (enc L) t, a = 1 ∨ a = 2 := by
  intro a ha
  simp only [pad, enc, List.mem_append, List.mem_flatMap, List.mem_replicate,
    List.mem_singleton] at ha
  tauto

/-- With c + 3 stages from time 3 the word is longer than the time reached at the end. The count c
may be anything up to the time after two stages. -/
theorem exists_long_word (c : ℕ) (hc : c ≤ jump (jump 3)) :
    ∃ m, jump^[c + 3] 3 < m ∧ ∃ w : List (Fin 4), w.length = m ∧
      ∀ i j : ℕ, 0 < i → i < j → 2 * j ≤ m →
        ¬((w.drop (i - 1)).take (i + 1)).Sublist ((w.drop (j - 1)).take (j + 1)) := by
  obtain ⟨R, κ, L, H⟩ := exists_stages (c + 3) 3 0 (by decide) (by decide)
  obtain ⟨hR, L₀, κ₀⟩ := H.first (by omega)
  -- Even segments carry the tuples and odd segments carry the counter.
  let core : ℕ → List ℕ := fun p =>
    if p / 2 < R then if p % 2 = 0 then L (p / 2) else counter c (κ (p / 2)) else []
  have even : ∀ r < R, core (2 * r) = L r := fun r h => by
    simp [core, h]
  have odd : ∀ r < R, core (2 * r + 1) = counter c (κ r) := fun r h => by
    simp [core, h, show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega]
  have zeros : ∀ n, (List.replicate n 0).sum = 0 := fun n => by simp
  have fits : ∀ p, (enc (core p)).length ≤ BlockWord.gap p := by
    intro p
    have hg := BlockWord.le_gap p
    by_cases hp : p / 2 < R
    · rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
      · rw [even r (by omega)]
        have := H.length r (Nat.zero_le _) (by omega)
        omega
      · have hr : r < R := by omega
        rw [odd r hr, enc_length]
        have h₁ := H.lt r (Nat.zero_le _) hr
        by_cases h : κ r ≤ c
        · have h₂ := H.reach r (Nat.zero_le _) hr
          have h₃ : jump^[2] 3 ≤ jump^[c + 3 - 1 - κ r] 3 :=
            Function.monotone_iterate_of_id_le le_jump (show 2 ≤ c + 3 - 1 - κ r by omega) 3
          have h₄ : c ≤ jump^[2] 3 := hc
          simp only [counter, h, ite_true, zeros, List.length_replicate]
          omega
        · simp only [counter, h, ite_false, List.sum_cons, zeros, List.length_cons,
            List.length_replicate]
          omega
    · simp [core, hp, enc]
  let s : ℕ → List (Fin 4) := fun p => pad (enc (core p)) (BlockWord.gap p - (enc (core p)).length)
  have emb : ∀ {p q}, (s p).Sublist (s q) → Emb (core p) (core q) := fun h => ⟨_, _, h⟩
  have start₀ : s 0 = BlockWord.firstSegment := by
    simp only [s, even 0 hR, L₀]
    decide
  have start₁ : s 1 = BlockWord.secondSegment := by
    simp only [s, odd 0 hR, κ₀, counter, show ¬c + 3 - 1 ≤ c by omega, ite_false,
      show c + 3 - 1 - c - 1 = 1 by omega]
    decide
  obtain ⟨x, good⟩ := BlockWord.exists_good s
    (fun p => by
      have := fits p
      simp only [s, pad, List.length_append, List.length_replicate]
      omega)
    start₀ start₁ (fun p => enc_letters _ _) (2 * R) (by
      rintro p q hpq hq ⟨h₁, h₂⟩
      replace h₁ := emb h₁
      replace h₂ := emb h₂
      rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' q with ⟨r', rfl | rfl⟩
      · rw [even r (by omega), even r' (by omega)] at h₁
        rw [odd r (by omega), odd r' (by omega)] at h₂
        have h₃ := H.anti r r' (Nat.zero_le _) (by omega) (by omega)
        rcases h₃.eq_or_lt with h₃ | h₃
        · exact H.same r r' (Nat.zero_le _) (by omega) (by omega) h₃.symm h₁
        · exact not_emb_counter h₃ h₂
      · rw [even r (by omega), odd r' (by omega)] at h₁
        obtain ⟨l, e, hl⟩ := H.shape r (Nat.zero_le _) (by omega)
        rw [e] at h₁
        exact not_emb_shape (H.lt r' (Nat.zero_le _) (by omega)) hl h₁
      · rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, even (r + 1) (by omega),
          odd r' (by omega)] at h₂
        obtain ⟨l, e, hl⟩ := H.shape (r + 1) (Nat.zero_le _) (by omega)
        rw [e] at h₂
        exact not_emb_shape (H.lt r' (Nat.zero_le _) (by omega)) hl h₂
      · rw [odd r (by omega), odd r' (by omega)] at h₁
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, even (r + 1) (by omega),
          show 2 * r' + 1 + 1 = 2 * (r' + 1) by omega, even (r' + 1) (by omega)] at h₂
        have h₃ := H.anti r r' (Nat.zero_le _) (by omega) (by omega)
        rcases h₃.eq_or_lt with h₃ | h₃
        · exact H.next r r' (Nat.zero_le _) (by omega) (by omega) h₃.symm h₂
        · exact not_emb_counter h₃ h₁)
  refine ⟨BlockWord.mark (2 * R), ?_, (List.range' 1 (BlockWord.mark (2 * R))).map x,
    by simp, fun i j hi hij hj h => good i j hi hij hj ?_⟩
  · have h₁ := H.finish
    obtain ⟨p, hp⟩ : ∃ p, 2 * R = p + 1 := ⟨2 * R - 1, by omega⟩
    have h₂ := BlockWord.mark_add_le p
    rw [← hp] at h₂
    omega
  · rwa [BlockWord.take_drop_word x hi (by omega), BlockWord.take_drop_word x (by omega) hj] at h

/-! ## Comparison with the published functions -/

theorem binaryArrow_le_arrow3 : ∀ k n, arrow 2 k n ≤ arrow3 k n
  | 0, n => by rw [arrow3_zero, arrow]; omega
  | k + 1, n => by
    rw [binaryArrow_iterate, arrow3_iterate]
    exact (binaryArrow_strict k).monotone.iterate_le_of_le (binaryArrow_le_arrow3 k) n 1

/-- Friedman's diagonal function Aₙ(n) is at most one stage. -/
theorem diagonal_le_jump (n : ℕ) : arrow 2 (n - 1) n ≤ jump n := by
  cases n with
  | zero => simp [arrow]
  | succ n => exact (binaryArrow_le_arrow3 _ _).trans (arrow3_level_succ_le n _ (by omega))

/-- One step of the Graham sequence is at most one stage. -/
theorem grahamSeq_le_jump : ∀ n, grahamSeq n ≤ jump^[n + 1] 3
  | 0 => (show 4 ≤ 3 + 9 by decide).trans (add_nine_le_arrow3_three 3)
  | n + 1 => by
    have ih := grahamSeq_le_jump n
    have h := grahamSeq_strictMono.monotone (Nat.zero_le n)
    rw [grahamSeq_zero] at h
    rw [Function.iterate_succ_apply', grahamSeq_succ]
    exact (arrow3_mono _ (by omega)).trans (jump_mono ih)

theorem le_jump_three : 187196 ≤ jump 3 := by
  have h : 187196 ≤ arrow3 2 3 := by rw [arrow3_two_three]; decide
  exact h.trans (arrow3_level_succ_le 2 3 (by decide))

/-- Two stages from 3 pass Friedman's A(187196). -/
theorem diagonal_le_two_jumps : arrow 2 (187196 - 1) 187196 ≤ jump (jump 3) :=
  (diagonal_le_jump _).trans (jump_mono le_jump_three)

theorem diagonal_iterate_le (n : ℕ) : (fun n => arrow 2 (n - 1) n)^[n] 1 ≤ jump^[n + 3] 3 := by
  have h₁ : ∀ i, (fun n => arrow 2 (n - 1) n)^[i] 1 ≤ jump^[i] 3 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (diagonal_le_jump _).trans (jump_mono ih)
  exact (h₁ n).trans (Function.monotone_iterate_of_id_le le_jump (by omega) 3)

end Googology.WordStages
