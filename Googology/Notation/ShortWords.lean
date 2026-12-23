import Googology.Notation.CounterRuns
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Sequences of words on one and two letters

The first word of a bad sequence on two letters has at most two letters, and all later words avoid
it. If it is 01, they have the form 1…10…0. If it is 00, they have the form 1…1 or 1…101…1. So a
later word is a pair of numbers or a single number.

A chosen pair (a, b) leaves the pairs with a smaller first or a smaller second number, which are a
rows and b columns. Whoever then chooses a pair in a row makes this row finite, and all rows behind
it. So at any time there are some infinite rows and columns left and a finite set of other pairs.
A finite set of K objects is worth at most K steps, and it is best to use up the infinite lines one
at a time, the last one first. This gives the bound 27, and there is a sequence of 27 words.
-/

namespace Googology.ShortWords

open CounterRuns

/-! ## Pairs and numbers -/

/-- A pair of numbers, for a word with two blocks, or a number, for a word with one block. -/
abbrev Code := (ℕ × ℕ) ⊕ ℕ

/-- The length of the word. The letter between two blocks counts o. -/
def size (o : ℕ) : Code → ℕ
  | .inl (a, b) => a + b + o
  | .inr c => c

def Fits : Code → Code → Prop
  | .inl (a, b), .inl (a', b') => a ≤ a' ∧ b ≤ b'
  | .inl _, .inr _ => False
  | .inr c, .inl (a, b) => c ≤ a + b
  | .inr c, .inr c' => c ≤ c'

/-- The latest end of a run at time T that has s infinite lines of pairs, and also all the single
numbers if `single` is true. A finite set of K other objects counts as K units of time. -/
def last (o : ℕ) (single : Bool) : ℕ → ℕ → ℕ
  | 0, T => if single then 2 * T + 1 else T
  | s + 1, T => last o single s (2 * T + 1 - s - o)

theorem last_line {o n A B K K' a b : ℕ} (single : Bool) (ho : o ≤ 1) (hn : 4 ≤ n)
    (hs : A + B ≤ 3) (ha : a < A) (size : a + b + o ≤ n) (hK : K' ≤ K + (A - a) * (b - B)) :
    last o single (a + B) (n + 1 + K') ≤ last o single (A + B) (n + K) := by
  have hA : A ≤ 3 := by omega
  have hB : B ≤ 2 := by omega
  interval_cases A <;> interval_cases B <;> try omega
  all_goals interval_cases a
  all_goals cases single <;> simp [last] <;> omega

theorem last_single {o n s K K' c : ℕ} (ho : o ≤ 1) (hs : s ≤ 2) (size : c ≤ n)
    (hK : K' ≤ K + c + s * c) : last o false 0 (n + 1 + K') ≤ last o true s (n + K) := by
  interval_cases s <;> simp [last] <;> omega

/-- The bound for a run whose objects lie in the first A rows, in the first B columns, among the
single numbers, or in a finite set. -/
theorem end_le_last {o m : ℕ} (ho : o ≤ 1) : ∀ (k n A B : ℕ) (single : Bool) (F : Finset Code)
    (S : Code → Prop), m - n = k → 4 ≤ n → A + B ≤ 3 → (single = true → A + B ≤ 2) →
    (∀ y, S y → (∃ a b, y = .inl (a, b) ∧ (a < A ∨ b < B)) ∨ (∃ c, y = .inr c ∧ single = true) ∨
      y ∈ F) →
    Run (size o) Fits 0 S n m → m ≤ last o single (A + B) (n + F.card) := by
  intro k
  induction k with
  | zero =>
    intro n A B single F S hk hn hs hs' _ _
    have : n + F.card ≤ last o single (A + B) (n + F.card) := by
      interval_cases A + B <;> cases single <;> simp [last] <;> omega
    omega
  | succ k ih =>
    rintro n A B single F S hk hn hs hs' cover ⟨x, hx, bad⟩
    obtain ⟨member, small⟩ := hx n le_rfl (by omega)
    have rest : Run (size o) Fits 0 (fun y => S y ∧ ¬ Fits (x n) y) (n + 1) m :=
      ⟨x, fun t h1 h2 => ⟨⟨(hx t (by omega) h2).1, bad n t le_rfl h1 h2⟩, (hx t (by omega) h2).2⟩,
        fun s t h1 h2 h3 => bad s t (by omega) h2 h3⟩
    generalize x n = z at *
    rcases cover z member with ⟨a, b, rfl, line⟩ | ⟨c, rfl, rfl⟩ | hz
    · simp only [size] at small
      rcases line with ha | hb
      · refine (ih (n + 1) a B single (F ∪ (Finset.Ico a A ×ˢ Finset.Ico B b).map .inl) _ (by omega)
          (by omega) (by omega) (fun h => by have := hs' h; omega) ?_ rest).trans
          (last_line single ho hn hs ha small ((Finset.card_union_le _ _).trans (by simp)))
        rintro y ⟨hy, no⟩
        rcases cover y hy with ⟨a', b', rfl, h⟩ | h | h
        · simp only [Fits] at no
          by_cases h' : a' < a ∨ b' < B
          · exact .inl ⟨a', b', rfl, h'⟩
          · refine .inr (.inr (Finset.mem_union_right _ ?_))
            simp
            omega
        · exact .inr (.inl h)
        · exact .inr (.inr (Finset.mem_union_left _ h))
      · rw [Nat.add_comm A B]
        refine (ih (n + 1) A b single (F ∪ (Finset.Ico A a ×ˢ Finset.Ico b B).map .inl) _ (by omega)
          (by omega) (by omega) (fun h => by have := hs' h; omega) ?_ rest).trans
          (Nat.add_comm A b ▸ last_line (b := a) single ho hn (by omega) hb (by omega)
            ((Finset.card_union_le _ _).trans (by simp [Nat.mul_comm])))
        rintro y ⟨hy, no⟩
        rcases cover y hy with ⟨a', b', rfl, h⟩ | h | h
        · simp only [Fits] at no
          by_cases h' : a' < A ∨ b' < b
          · exact .inl ⟨a', b', rfl, h'⟩
          · refine .inr (.inr (Finset.mem_union_right _ ?_))
            simp
            omega
        · exact .inr (.inl h)
        · exact .inr (.inr (Finset.mem_union_left _ h))
    · simp only [size] at small
      refine (ih (n + 1) 0 0 false (F ∪ (((Finset.range c).map .inr) ∪
        ((Finset.range A ×ˢ Finset.range c) ∪ (Finset.range c ×ˢ Finset.range B)).map .inl)) _
        (by omega) (by omega) (by omega) (fun h => by simp at h) ?_ rest).trans
        (last_single ho (hs' rfl) small ?_)
      · rintro y ⟨hy, no⟩
        refine .inr (.inr ?_)
        rcases cover y hy with ⟨a, b, rfl, h⟩ | ⟨c', rfl, -⟩ | h
        · simp only [Fits] at no
          simp
          omega
        · simp only [Fits] at no
          simp
          omega
        · exact Finset.mem_union_left _ h
      · have h1 := Finset.card_union_le (Finset.range A ×ˢ Finset.range c)
          (Finset.range c ×ˢ Finset.range B)
        simp only [Finset.card_product, Finset.card_range] at h1
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm B c]
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (Finset.card_union_le _ _).trans ?_
        simp only [Finset.card_map, Finset.card_range]
        omega
    · have pos := Finset.card_pos.mpr ⟨z, hz⟩
      refine (ih (n + 1) A B single (F.erase z) _ (by omega) (by omega) hs hs' ?_ rest).trans
        (le_of_eq ?_)
      · rintro y ⟨hy, no⟩
        refine (cover y hy).imp_right (Or.imp_right fun h => Finset.mem_erase.mpr ⟨?_, h⟩)
        rintro rfl
        rcases y with ⟨a, b⟩ | c
        · exact no ⟨le_rfl, le_rfl⟩
        · exact no (le_refl c)
      · rw [Finset.card_erase_of_mem hz, show n + 1 + (F.card - 1) = n + F.card by omega]

/-! ## Words on two letters -/

/-- The word of a pair or a number. It avoids x, x.rev if o = 0, and x, x if o = 1. -/
def word (o : ℕ) (x : Fin 2) : Code → List (Fin 2)
  | .inl (a, b) =>
    List.replicate a x.rev ++ if o = 0 then List.replicate b x else x :: List.replicate b x.rev
  | .inr c => List.replicate c x.rev

theorem eq_or_eq_rev : ∀ x l : Fin 2, l = x ∨ l = x.rev := by decide

theorem exists_code_zero (x : Fin 2) : ∀ {w : List (Fin 2)}, ¬ [x, x.rev].Sublist w →
    ∃ a b, w = word 0 x (.inl (a, b))
  | [], _ => ⟨0, 0, rfl⟩
  | l :: w, h => by
    obtain ⟨a, b, rfl⟩ := exists_code_zero x fun e => h (e.cons l)
    rcases eq_or_eq_rev x l with rfl | rfl
    · cases a with
      | zero => exact ⟨0, b + 1, rfl⟩
      | succ a => exact absurd ((List.singleton_sublist.mpr (by simp [word])).cons_cons l) h
    · exact ⟨a + 1, b, rfl⟩

theorem exists_code_one (x : Fin 2) : ∀ {w : List (Fin 2)}, ¬ [x, x].Sublist w →
    ∃ y, w = word 1 x y
  | [], _ => ⟨.inr 0, rfl⟩
  | l :: w, h => by
    obtain ⟨y, rfl⟩ := exists_code_one x fun e => h (e.cons l)
    rcases eq_or_eq_rev x l with rfl | rfl
    · rcases y with ⟨a, b⟩ | c
      · exact absurd ((List.singleton_sublist.mpr (by simp [word])).cons_cons l) h
      · exact ⟨.inl (0, c), rfl⟩
    · rcases y with ⟨a, b⟩ | c
      · exact ⟨.inl (a + 1, b), rfl⟩
      · exact ⟨.inr (c + 1), rfl⟩

theorem size_le_length {o : ℕ} (ho : o ≤ 1) (x : Fin 2) (y : Code) :
    size o y ≤ (word o x y).length := by
  rcases y with ⟨a, b⟩ | c
  · interval_cases o <;> simp [size, word]
    omega
  · simp [size, word]

theorem sublist_of_fits {o : ℕ} {x : Fin 2} {y y' : Code} (h : Fits y y')
    (single : o = 0 → ∃ p, y = .inl p) : (word o x y).Sublist (word o x y') := by
  have rep {a a' : ℕ} (h : a ≤ a') (l : Fin 2) := List.replicate_sublist_replicate l |>.mpr h
  rcases y with ⟨a, b⟩ | c <;> rcases y' with ⟨a', b'⟩ | c'
  · refine (rep h.1 _).append ?_
    split_ifs
    · exact rep h.2 _
    · exact (rep h.2 _).cons_cons _
  · exact h.elim
  · have : o ≠ 0 := fun h => by simpa using single h
    simp only [word, ite_eq_right this]
    refine (rep h _).trans ?_
    rw [List.replicate_add]
    exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  · exact rep h _

/-- A bad sequence whose word i has at most i + 2 letters, out of two, has at most 27 members. -/
theorem length_le {m : ℕ} (w : Fin m → List (Fin 2)) (bound : ∀ i, (w i).length ≤ i.val + 2)
    (bad : ∀ i j, i < j → ¬ (w i).Sublist (w j)) : m ≤ 27 := by
  by_contra! hm
  -- The later words avoid a word with two letters.
  obtain ⟨x, o, ho, codes⟩ : ∃ (x : Fin 2) (o : ℕ), o ≤ 1 ∧ ∀ i : Fin m, 0 < i.val →
      ∃ y, w i = word o x y ∧ (o = 0 → ∃ p, y = .inl p) := by
    obtain ⟨x, y, first⟩ : ∃ x y : Fin 2, (w ⟨0, by omega⟩).Sublist [x, y] := by
      have := bound ⟨0, by omega⟩
      match w ⟨0, by omega⟩, this with
      | [], _ => exact ⟨0, 0, List.nil_sublist _⟩
      | [x], _ => exact ⟨x, x, (List.nil_sublist _).cons_cons x⟩
      | [x, y], _ => exact ⟨x, y, List.Sublist.refl _⟩
      | _ :: _ :: _ :: _, h => simp at h
    have avoid (i : Fin m) (hi : 0 < i.val) : ¬ [x, y].Sublist (w i) :=
      fun h => bad ⟨0, by omega⟩ i hi (first.trans h)
    rcases eq_or_eq_rev x y with rfl | rfl
    · refine ⟨y, 1, le_rfl, fun i hi => ?_⟩
      obtain ⟨c, hc⟩ := exists_code_one y (avoid i hi)
      exact ⟨c, hc, by simp⟩
    · refine ⟨x, 0, zero_le_one, fun i hi => ?_⟩
      obtain ⟨a, b, h⟩ := exists_code_zero x (avoid i hi)
      exact ⟨_, h, fun _ => ⟨_, rfl⟩⟩
  choose y hy hp using codes
  -- Word i comes at time i + 2, and the second word at time three.
  let z (t : ℕ) : Code := if h : 0 < t - 2 ∧ t - 2 < m then y ⟨t - 2, h.2⟩ h.1 else .inr 0
  have hz (t : ℕ) (h1 : 3 ≤ t) (h2 : t < m + 2) : ∃ h : t - 2 < m, z t = y ⟨t - 2, h⟩ (by
      dsimp only; omega) := ⟨by omega, dite_eq_left (by omega)⟩
  have small (t : ℕ) (h1 : 3 ≤ t) (h2 : t < m + 2) : size o (z t) ≤ t := by
    obtain ⟨h, e⟩ := hz t h1 h2
    rw [e]
    have := bound ⟨t - 2, h⟩
    have := size_le_length ho x (y ⟨t - 2, h⟩ (by dsimp only; omega))
    rw [← hy] at this
    dsimp only at *
    omega
  have pair (t : ℕ) (h1 : 3 ≤ t) (h2 : t < m + 2) (h0 : o = 0) : ∃ p, z t = .inl p := by
    obtain ⟨h, e⟩ := hz t h1 h2
    rw [e]
    exact hp _ _ h0
  have no (s t : ℕ) (h1 : 3 ≤ s) (h2 : s < t) (h3 : t < m + 2) : ¬ Fits (z s) (z t) := by
    intro fits
    have h := sublist_of_fits (x := x) fits (pair s h1 (by omega))
    obtain ⟨_, e⟩ := hz s h1 (by omega)
    obtain ⟨_, e'⟩ := hz t (by omega) h3
    rw [e, e', ← hy, ← hy] at h
    exact bad _ _ (Fin.mk_lt_mk.mpr (by omega)) h
  have run (A B : ℕ) (F : Finset Code) (hs : A + B ≤ 3) (hs' : o ≠ 0 → A + B ≤ 2)
      (cover : ∀ c, ¬ Fits (z 3) c → (o = 0 → ∃ p, c = .inl p) →
        (∃ a b, c = .inl (a, b) ∧ (a < A ∨ b < B)) ∨ (∃ n, c = .inr n ∧ decide (o ≠ 0) = true) ∨
          c ∈ F) :
      m + 2 ≤ last o (decide (o ≠ 0)) (A + B) (4 + F.card) :=
    end_le_last ho _ 4 A B _ F (fun c => ¬ Fits (z 3) c ∧ (o = 0 → ∃ p, c = .inl p)) rfl le_rfl hs
      (fun h => hs' (by simpa using h)) (fun c h => cover c h.1 h.2)
      ⟨z, fun t h1 h2 => ⟨⟨no 3 t le_rfl h1 h2, pair t (by omega) h2⟩, small t (by omega) h2⟩,
        fun s t h1 h2 h3 => no s t (by omega) h2 h3⟩
  have start := small 3 le_rfl (by omega)
  have first := pair 3 le_rfl (by omega)
  rcases h3 : z 3 with ⟨a, b⟩ | c <;> rw [h3] at start first run <;> simp only [size] at start
  · have := run a b ∅ (by omega) (by omega) fun y no h => ?_
    · generalize a + b = s at *
      rw [Finset.card_empty] at this
      have : s ≤ 3 := by omega
      interval_cases s <;> interval_cases o <;> simp [last] at * <;> omega
    · rcases y with ⟨a', b'⟩ | c
      · simp only [Fits] at no
        exact .inl ⟨a', b', rfl, by omega⟩
      · exact .inr (.inl ⟨c, rfl, decide_eq_true fun h0 => by simpa using h h0⟩)
  · have := run 0 0 ((Finset.range c ×ˢ Finset.range c).map .inl) (by omega) (by omega)
      fun y no h => ?_
    · have square : c * c ≤ 3 * 3 := Nat.mul_le_mul start start
      have : o ≠ 0 := fun h0 => by simpa using first h0
      simp [last, this] at *
      omega
    · rcases y with ⟨a', b'⟩ | c'
      · simp only [Fits] at no
        refine .inr (.inr ?_)
        simp
        omega
      · exact .inr (.inl ⟨c', rfl, decide_eq_true fun h0 => by simpa using h h0⟩)

/-- Twenty-seven words, each with at most one zero, and only ones at the end. -/
theorem exists_words : ∃ w : Fin 27 → List (Fin 2), (∀ i, (w i).length ≤ i.val + 2) ∧
    ∀ i j, i < j → ¬ (w i).Sublist (w j) := by
  let zero (a b : ℕ) : List (Fin 2) := List.replicate a 1 ++ 0 :: List.replicate b 1
  let ones (a : ℕ) : List (Fin 2) := List.replicate a 1
  refine ⟨![[0, 0], zero 0 2, zero 2 1, zero 1 1, zero 0 1, zero 6 0, zero 5 0, zero 4 0, zero 3 0,
    zero 2 0, zero 1 0, zero 0 0, ones 14, ones 13, ones 12, ones 11, ones 10, ones 9, ones 8,
    ones 7, ones 6, ones 5, ones 4, ones 3, ones 2, ones 1, ones 0], ?_, ?_⟩ <;>
  decide +kernel

end Googology.ShortWords
