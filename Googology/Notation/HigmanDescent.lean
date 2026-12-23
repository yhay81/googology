import Googology.Notation.GoodsteinRun
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# A descent for Higman's order on words

A sequence of words is bad when no earlier word is a subsequence of a later one. After a word `w` a
bad sequence lives among the words that avoid `w`. For words over a set `S` of letters and
`w = a₁ … aₘ` these are covered by the `m` products

  `(S ∖ a₁)* a₁ (S ∖ a₂)* a₂ … a_{j-1} (S ∖ aⱼ)*`   for `j = 1, …, m`,

because one can cut a word at the first `a₁`, the first `a₂` after it, and so on. In a product of
sets `S*` and single letters, a word that is not above `w` fails to be above it in one of the
factors. So the words of the product that avoid `w` are covered by at most `m` products, each with
one factor `S*` replaced as above.

This gives a descent. Let a factor `S*` weigh `N ^ (|S| - 1)`, or nothing if `S` is empty, let a
product `p` have the value `N ^ e` with the sum `e` of its weights, and add up the values of a
finite family of products. With `ω` for `N` these are ordinals below `ω ^ ω ^ ω`. A word of length
less than `N` replaces one product by fewer than `N` products with smaller exponents, so the value
drops. The numbers here only need `N` to exceed the length of the next word, however large the
family is.

A Goodstein sequence whose base bounds the lengths of the words pays for one word with each step. So
it lasts longer than the bad sequence once it is above the value of the first family.
-/

namespace Googology.HigmanDescent

open GoodsteinLevels GoodsteinRun

variable {α : Type*}

/-- A product of sets `S*` and single letters. -/
abbrev Product (α : Type*) := List (Finset α ⊕ α)

/-- The words of a product. -/
def Fits : Product α → List α → Prop
  | [], w => w = []
  | .inl S :: p, w => ∃ u v, w = u ++ v ∧ (∀ a ∈ u, a ∈ S) ∧ Fits p v
  | .inr a :: p, w => ∃ v, w = a :: v ∧ Fits p v

/-- The weight of `S*` when `S` has the given number of letters. -/
def weight (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => N ^ c

/-- The sum of the weights of the factors. -/
def exponent (N : ℕ) : Product α → ℕ
  | [] => 0
  | .inl S :: p => weight N S.card + exponent N p
  | .inr _ :: p => exponent N p

/-- The value of a finite family of products. -/
def value (N : ℕ) : List (Product α) → ℕ
  | [] => 0
  | p :: P => N ^ exponent N p + value N P

theorem Fits.append {p q : Product α} {u v : List α} (hu : Fits p u) (hv : Fits q v) :
    Fits (p ++ q) (u ++ v) := by
  induction p generalizing u with
  | nil => cases hu; exact hv
  | cons x p ih =>
    cases x with
    | inl S =>
      obtain ⟨s, t, rfl, hs, ht⟩ := hu
      exact ⟨s, t ++ v, List.append_assoc .., hs, ih ht⟩
    | inr a =>
      obtain ⟨t, rfl, ht⟩ := hu
      exact ⟨t ++ v, rfl, ih ht⟩

theorem exponent_append (N : ℕ) (p q : Product α) :
    exponent N (p ++ q) = exponent N p + exponent N q := by
  induction p with
  | nil => simp [exponent]
  | cons x p ih => cases x <;> simp [exponent, ih, Nat.add_assoc]

/-! ## The value drops -/

theorem value_append (N : ℕ) (P Q : List (Product α)) :
    value N (P ++ Q) = value N P + value N Q := by
  induction P with
  | nil => simp [value]
  | cons p P ih => simp [value, ih, Nat.add_assoc]

/-- Fewer than `N` products with exponents below `e` have a value below `N ^ e`. -/
theorem value_lt_pow {N e : ℕ} {Q : List (Product α)} (len : Q.length < N)
    (small : ∀ q ∈ Q, exponent N q < e) : value N Q < N ^ e := by
  have bound : ∀ Q : List (Product α), (∀ q ∈ Q, exponent N q < e) →
      value N Q ≤ Q.length * N ^ (e - 1) := by
    intro Q hQ
    induction Q with
    | nil => simp [value]
    | cons q Q ih =>
      have := Nat.pow_le_pow_right (by omega : 0 < N)
        (Nat.le_sub_one_of_lt (hQ q List.mem_cons_self))
      have := ih fun r hr => hQ r (List.mem_cons_of_mem _ hr)
      rw [value, List.length_cons, Nat.succ_mul]
      omega
  cases Q with
  | nil => exact Nat.pow_pos (by omega)
  | cons q Q =>
    have := small q List.mem_cons_self
    refine (bound _ small).trans_lt
      ((Nat.mul_lt_mul_of_pos_right len (Nat.pow_pos (by omega))).trans_eq ?_)
    rw [← pow_succ', show e - 1 + 1 = e by omega]

theorem grows_exponent (p : Product α) : Grows fun N => exponent N p := by
  induction p with
  | nil => exact .const 0
  | cons x p ih =>
    match x with
    | .inr _ => exact ih
    | .inl S =>
      simp only [exponent]
      cases S.card with
      | zero => simpa [weight] using ih
      | succ c => exact (Grows.const c).pow_add ih

theorem grows_value (P : List (Product α)) : Grows fun N => value N P := by
  induction P with
  | nil => exact .const 0
  | cons p P ih => exact (grows_exponent p).pow_add ih

/-! ## The words that avoid a given word -/

variable [DecidableEq α]

/-- The words over `S` that avoid `u` lie in `|u|` products, each with at most `|u|` factors that
have one letter less. -/
theorem exists_avoid {S : Finset α} : ∀ u : List α, (∀ a ∈ u, a ∈ S) →
    ∃ Q : List (Product α), Q.length = u.length ∧
      (∀ q ∈ Q, ∀ N, exponent N q ≤ u.length * weight N (S.card - 1)) ∧
      ∀ v, (∀ a ∈ v, a ∈ S) → ¬ u.Sublist v → ∃ q ∈ Q, Fits q v
  | [], _ => ⟨[], rfl, by simp, fun v _ h => absurd (List.nil_sublist v) h⟩
  | a :: u, hu => by
    obtain ⟨Q, len, small, cover⟩ := exists_avoid u fun b hb => hu b (List.mem_cons_of_mem _ hb)
    have card : (S.erase a).card = S.card - 1 :=
      Finset.card_erase_of_mem (hu a List.mem_cons_self)
    refine ⟨[.inl (S.erase a)] :: Q.map fun q => .inl (S.erase a) :: .inr a :: q, by simp [len],
      ?_, fun v hv not => ?_⟩
    · intro q hq N
      rw [List.length_cons, Nat.succ_mul]
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [exponent, card]
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
        have := small q hq' N
        simp only [exponent, card]
        omega
    · by_cases mem : a ∈ v
      · obtain ⟨s, t, rfl, first⟩ := List.eq_append_cons_of_mem mem
        obtain ⟨q, hq, fits⟩ := cover t (fun b hb => hv b (by simp [hb])) fun h =>
          not ((h.cons_cons a).trans (List.sublist_append_right s _))
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hq), s, a :: t, rfl,
          fun b hb => Finset.mem_erase.mpr ⟨fun e => first (e ▸ hb), hv b (by simp [hb])⟩,
          t, rfl, fits⟩
      · exact ⟨_, List.mem_cons_self, v, [], (List.append_nil v).symm,
          fun b hb => Finset.mem_erase.mpr ⟨fun e => mem (e ▸ hb), hv b hb⟩, rfl⟩

/-- The words of a product that avoid one of its words `w` lie in at most `|w|` products whose
exponents are smaller, as soon as `N` exceeds the length of `w`. -/
theorem exists_residual : ∀ (p : Product α) (w : List α), Fits p w →
    ∃ Q : List (Product α), Q.length ≤ w.length ∧
      (∀ q ∈ Q, ∀ N, w.length < N → exponent N q < exponent N p) ∧
      ∀ v, Fits p v → ¬ w.Sublist v → ∃ q ∈ Q, Fits q v
  | [], w, hw => ⟨[], by simp, by simp, fun v hv h => absurd (by rw [hw, hv]) h⟩
  | .inr a :: p, _, ⟨w, rfl, hw⟩ => by
    obtain ⟨Q, len, small, cover⟩ := exists_residual p w hw
    refine ⟨Q.map (.inr a :: ·), by simp; omega, fun q hq N hN => ?_, ?_⟩
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
      exact small q hq' N ((Nat.lt_succ_self _).trans hN)
    · rintro _ ⟨v, rfl, hv⟩ not
      obtain ⟨q, hq, fits⟩ := cover v hv fun h => not (h.cons_cons a)
      exact ⟨_, List.mem_map_of_mem hq, v, rfl, fits⟩
  | .inl S :: p, _, ⟨u, w, rfl, hu, hw⟩ => by
    obtain ⟨Q, len, small, cover⟩ := exists_residual p w hw
    obtain ⟨R, len', small', cover'⟩ := exists_avoid u hu
    refine ⟨R.map (· ++ p) ++ Q.map (.inl S :: ·), by simp; omega, fun q hq N hN => ?_, ?_⟩
    · rw [List.length_append] at hN
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        rw [exponent_append, exponent]
        refine Nat.add_lt_add_right ((small' r hr N).trans_lt ?_) _
        -- The word `u` is not empty, since `R` has as many products as `u` has letters.
        have pos : 0 < u.length := len' ▸ List.length_pos_of_mem hr
        obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos pos
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.card_pos.mpr ⟨a, hu a ha⟩)
        rw [hc, Nat.add_sub_cancel]
        cases c with
        | zero => simp [weight]
        | succ c =>
          rw [weight, weight, pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
        exact Nat.add_lt_add_left (small q hq' N (by omega)) _
    · rintro _ ⟨u', v, rfl, hu', hv⟩ not
      by_cases le : u.Sublist u'
      · obtain ⟨q, hq, fits⟩ := cover v hv fun h => not (le.append h)
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hq), u', v, rfl, hu', fits⟩
      · obtain ⟨r, hr, fits⟩ := cover' u' hu' le
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hr), fits.append hv⟩

/-! ## Bad sequences -/

/-- A Goodstein sequence that stands at the value of a family of products in base `b` lasts for at
least `m` steps if the family contains a bad sequence of `m` words whose `i`-th length, counted from
zero, is at most `b + i`. -/
theorem lasts_of_bad : ∀ (m : ℕ) {b : ℕ} (P : List (Product α)) (v : ℕ → List α), 2 ≤ b →
    (∀ i < m, ∃ p ∈ P, Fits p (v i)) → (∀ i < m, (v i).length ≤ b + i) →
    (∀ i j, i < j → j < m → ¬ (v i).Sublist (v j)) → Lasts b (value b P) (b + m)
  | 0, _, _, _, _, _, _, _ => .now le_rfl
  | m + 1, b, P, v, hb, mem, bound, bad => by
    obtain ⟨p, hp, h0⟩ := mem 0 m.succ_pos
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    obtain ⟨Q, len, small, cover⟩ := exists_residual p (v 0) h0
    have short : (v 0).length < b + 1 := Nat.lt_succ_of_le (bound 0 m.succ_pos)
    refine lasts_descend (grows_value (A ++ p :: B)) hb ?_
      ((lasts_of_bad m (A ++ (Q ++ B)) (fun i => v (i + 1)) (by omega) (fun i hi => ?_)
        (fun i hi => (bound (i + 1) (by omega)).trans (by omega))
        fun i j hij hj => bad _ _ (by omega) (by omega)).mono le_rfl (by omega))
    · have := value_lt_pow (len.trans_lt short) fun q hq => small q hq _ short
      simp only [value_append, value]
      omega
    · obtain ⟨q, hq, fits⟩ := mem (i + 1) (by omega)
      rcases List.mem_append.mp hq with hq | hq
      · exact ⟨q, List.mem_append_left _ hq, fits⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨r, hr, fits⟩ := cover _ fits (bad 0 (i + 1) (by omega) (by omega))
        exact ⟨r, by simp [hr], fits⟩
      · exact ⟨q, by simp [hq], fits⟩

/-- From 32 on, the Goodstein sequence of `n` is longer than every bad sequence of words on `n`
letters in which word `i`, counted from zero, has at most `i + 2` letters. -/
theorem length_lt_of_term_eq_zero {n m s : ℕ} (hn : 32 ≤ n) (v : ℕ → List (Fin n))
    (bound : ∀ i < m, (v i).length ≤ i + 2)
    (bad : ∀ i j, i < j → j < m → ¬ (v i).Sublist (v j)) (zero : Goodstein.term n s = 0) :
    m < s := by
  obtain ⟨k, low, high⟩ : ∃ k, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) :=
    ⟨Nat.log 2 n, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) n⟩
  have hk : 5 ≤ k := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ 5)
    omega
  have strict := rebase_strict (b := 2) (c := 2 + 1) le_rfl (by decide)
  -- After one step the leading exponent is at least 3 ^ 3.
  have lead : k + 22 + 1 ≤ Goodstein.rebase 2 (2 + 1) k le_rfl := by
    have five : Goodstein.rebase 2 (2 + 1) 5 le_rfl = 28 := by decide +kernel
    have := strict.add_le_nat (k - 5) 5
    simp only [Nat.sub_add_cancel hk, five] at this
    omega
  have start : 3 ^ (k + 22 + 1) ≤ Goodstein.rebase 2 (2 + 1) n le_rfl :=
    ((Nat.pow_le_pow_right (by decide) lead).trans_eq (rebase_pow le_rfl k).symm).trans
      (strict.monotone low)
  rw [pow_succ 3 (k + 22)] at start
  have room : n < 3 ^ (k + 22) :=
    high.trans_le ((Nat.pow_le_pow_left (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have keep (b e : ℕ) (hb : 2 ≤ b) : (3 ≤ b ∧ b ^ b ≤ e) →
      3 ≤ b + 1 ∧ (b + 1) ^ (b + 1) ≤ Goodstein.rebase b (b + 1) e hb := by
    rintro ⟨h3, he⟩
    refine ⟨by omega, ?_⟩
    have base : Goodstein.rebase b (b + 1) b hb = b + 1 := by
      simpa [rebase_small hb (by omega : 1 < b)] using rebase_pow (c := b + 1) hb 1
    have := (rebase_strict hb (Nat.le_add_right _ 1)).monotone he
    simp only [rebase_pow] at this
    rwa [base] at this
  -- The value `n` below the leading power raises the base above `n`, and then the power is above
  -- the value of all words on `n` letters.
  have long : Lasts 3 (1 * 3 ^ (k + 22) + n) (3 + n + m) :=
    (lasts_add n (b := 3) (by decide)).above keep (by decide) room.le
      ⟨le_rfl, (by decide : 3 ^ 3 ≤ 27).trans (by omega)⟩ fun b e h3 hB he => by
        refine (lasts_of_bad m (b := b) [[.inl Finset.univ]] v (by omega) (fun i _ => ?_)
          (fun i hi => (bound i hi).trans (by omega)) bad).mono ?_ (by omega)
        · exact ⟨_, List.mem_cons_self, v i, [], (List.append_nil _).symm,
            fun a _ => Finset.mem_univ a, rfl⟩
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
          simp only [value, exponent, Finset.card_univ, Fintype.card_fin, weight, Nat.add_zero,
            Nat.one_mul]
          exact Nat.pow_le_pow_right (by omega)
            ((Nat.pow_le_pow_right (by omega) (by omega)).trans he.2)
  have all : Lasts 2 n (3 + n + m) := .step le_rfl (by omega) (long.mono (by omega) le_rfl)
  have := all.le_zero (t := 0) rfl rfl (Nat.zero_le s) zero
  omega

end Googology.HigmanDescent
