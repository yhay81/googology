import Googology.Notation.LinearArray
import Mathlib.Data.List.Forall2
import Mathlib.Order.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparing linear arrays

Four facts decide comparisons between linear arrays whose base is at least three.

* An array grows strictly with its prime, and weakly with its base and with each control
  (`run_strict`, `run_base_le`, `run_controls_le`, `run_le_run`).
* Raising one control beats every entry on its left, as long as these are at most one hundred
  (`run_hundred_lt`): `{3, 100, 100, …, 100, n, rest}` is below `{3, 3, 1, …, 1, n + 1, rest}`.
* Base ten is worth no more than a fourfold prime at base three (`four_mul_run_ten_le`).
* Lengths matter only through trailing ones, which can be added freely (`run_append_zeros`).

All of them go by induction on the controls. The recursion lowers one control and fills the places
on its left with arbitrary numbers, so the induction may assume a statement for every filling
(`controls_induction`). The controls are stored less one, so that a run of ones is a run of zeros.
-/

namespace Googology.LinearArray.Order

/-- The array `{a, b, c₁ + 1, …, cₖ + 1}` as a function of its prime `b`. -/
noncomputable def run (a : ℕ) (cs : List ℕ) (b : ℕ) : ℕ := value a b (cs.map (· + 1))

theorem value_eq_run (a b : ℕ) (cs : List ℕ) : value a b cs = run a (cs.map (· - 1)) b := by
  unfold run value
  rw [List.map_map, List.map_map]
  rfl

theorem run_append_zeros (a k : ℕ) (cs : List ℕ) : run a (cs ++ List.replicate k 0) = run a cs := by
  funext b
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, List.replicate_succ', ← List.append_assoc]
    unfold run
    rw [List.map_append]
    exact value_append_one a b _

theorem run_zeros (a k b : ℕ) : run a (List.replicate k 0) b = a ^ b := by
  rw [← List.nil_append (List.replicate k 0), run_append_zeros]
  exact value_nil a b

/-- What one more unit of the prime does to `{a, b, 1, …, 1, n + 2, rest}` with `k` ones. -/
noncomputable def step (a : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, n, rest => run a (n :: rest)
  | k + 1, n, rest => fun x => run a (List.replicate k (a - 1) ++ (x - 1) :: n :: rest) a

theorem run_pivot (a k n m : ℕ) (rest : List ℕ) :
    run a (List.replicate k 0 ++ (n + 1) :: rest) (m + 1) = (step a k n rest)^[m] a := by
  cases k with
  | zero => exact value_succ a m n _
  | succ k =>
    unfold run
    simp only [List.map_append, List.map_replicate, List.map_cons, Nat.zero_add]
    rw [value_reset]
    congr 1
    funext x
    rw [value_eq_run]
    simp [step, Function.comp_def]

theorem run_pivot_succ (a k n : ℕ) (rest : List ℕ) {b : ℕ} (hb : 1 ≤ b) :
    run a (List.replicate k 0 ++ (n + 1) :: rest) (b + 1) =
      step a k n rest (run a (List.replicate k 0 ++ (n + 1) :: rest) b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [run_pivot, run_pivot, Function.iterate_succ_apply']

/-- To prove something for all lists of controls, prove it for zeros, and prove it for zeros
followed by `n + 1` from the same statement for any filling followed by `n`. -/
theorem controls_induction {P : List ℕ → Prop} (zeros : ∀ k, P (List.replicate k 0))
    (pivot : ∀ k n rest, (∀ low : List ℕ, low.length = k → P (low ++ n :: rest)) →
      P (List.replicate k 0 ++ (n + 1) :: rest)) (cs : List ℕ) : P cs := by
  suffices fill : ∀ k rest, P (List.replicate k 0 ++ rest) →
      ∀ low : List ℕ, low.length = k → P (low ++ rest) by
    simpa using fill cs.length [] (by simpa using zeros _) cs rfl
  intro k
  induction k with
  | zero =>
    intro rest h low len
    rwa [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    intro rest h low len
    obtain rfl | ⟨low, c, rfl⟩ := low.eq_nil_or_concat
    · simp at len
    rw [List.concat_eq_append, List.length_append, List.length_singleton] at len
    rw [List.concat_eq_append, List.append_assoc]
    induction c generalizing low with
    | zero =>
      refine ih _ ?_ low (by omega)
      rwa [List.replicate_succ', List.append_assoc] at h
    | succ c ihc => exact ih _ (pivot k c rest fun low len => ihc low (by omega)) low (by omega)

theorem run_one (a : ℕ) (cs : List ℕ) : run a cs 1 = a := by
  induction cs using controls_induction with
  | zeros k => rw [run_zeros, pow_one]
  | pivot k n rest _ => rw [← Nat.zero_add 1, run_pivot]; rfl

theorem run_pos {a : ℕ} (ha : 0 < a) (cs : List ℕ) {b : ℕ} (hb : 0 < b) : 0 < run a cs b := by
  induction cs using controls_induction generalizing b with
  | zeros k => rw [run_zeros]; positivity
  | pivot k n rest ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Nat.succ_eq_add_one, run_pivot]
    clear hb
    induction m with
    | zero => exact ha
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      cases k with
      | zero => exact ih [] rfl ihm
      | succ k =>
        have h := ih (List.replicate k (a - 1) ++ [(step a (k + 1) n rest)^[m] a - 1]) (by simp) ha
        rwa [List.append_assoc] at h

/-! ## Controls compared entry by entry -/

theorem controls_le_refl (cs : List ℕ) : List.Forall₂ (· ≤ ·) cs cs := List.forall₂_refl cs

/-- Zeros lie below any list of the same length. -/
theorem zeros_le (cs : List ℕ) : List.Forall₂ (· ≤ ·) (List.replicate cs.length 0) cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (Nat.zero_le c) ih

theorem replicate_le {c d : ℕ} (h : c ≤ d) (k : ℕ) :
    List.Forall₂ (· ≤ ·) (List.replicate k c) (List.replicate k d) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons h ih

private theorem below_zeros {k : ℕ} {ds : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds (List.replicate k 0)) : ds = List.replicate k 0 := by
  induction k generalizing ds with
  | zero => exact List.forall₂_nil_right_iff.mp h
  | succ k ih =>
    obtain ⟨z, tail, hz, htail, rfl⟩ := List.forall₂_cons_right_iff.mp h
    rw [Nat.le_zero.mp hz, ih htail]
    rfl

private theorem below_pivot_form {k n : ℕ} {ds rest : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds (List.replicate k 0 ++ n :: rest)) :
    ∃ c low, ds = List.replicate k 0 ++ c :: low ∧ c ≤ n ∧ List.Forall₂ (· ≤ ·) low rest := by
  induction k generalizing ds with
  | zero =>
    obtain ⟨c, low, hc, hlow, rfl⟩ := List.forall₂_cons_right_iff.mp h
    exact ⟨c, low, rfl, hc, hlow⟩
  | succ k ih =>
    obtain ⟨z, tail, hz, htail, rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨c, low, rfl, hc, hlow⟩ := ih htail
    exact ⟨c, low, by rw [Nat.le_zero.mp hz]; rfl, hc, hlow⟩

private theorem pivot_form_unique {k l n p : ℕ} {rest tail : List ℕ}
    (h : List.replicate k 0 ++ (n + 1) :: rest = List.replicate l 0 ++ (p + 1) :: tail) :
    k = l ∧ n = p ∧ rest = tail := by
  induction k generalizing l with
  | zero => cases l <;> simp_all [List.replicate_succ]
  | succ k ih =>
    cases l with
    | zero => simp [List.replicate_succ] at h
    | succ l =>
      obtain ⟨rfl, rfl, rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl, rfl, rfl⟩

/-! ## Order at one base -/

/-- The facts about one array that the induction carries along. The last one says that raising
the first control above one is worth at least one more unit of the prime. -/
private structure Tame (a : ℕ) (cs : List ℕ) : Prop where
  grow : ∀ b, 1 ≤ b → b + 2 ≤ run a cs b
  strict : ∀ b, 1 ≤ b → run a cs b < run a cs (b + 1)
  below : ∀ ds, List.Forall₂ (· ≤ ·) ds cs → ∀ b, 1 ≤ b → run a ds b ≤ run a cs b
  shift : ∀ k n rest, cs = List.replicate k 0 ++ (n + 1) :: rest → ∀ b, 2 ≤ b →
    run a (List.replicate k 0 ++ n :: rest) (b + 1) ≤ run a cs b

private theorem Tame.mono {a : ℕ} {cs : List ℕ} (h : Tame a cs) {b d : ℕ} (hb : 1 ≤ b)
    (hd : b ≤ d) : run a cs b ≤ run a cs d := by
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih => exact ih.trans (h.strict d (hb.trans hd)).le

private theorem tame_zeros {a : ℕ} (ha : 3 ≤ a) (k : ℕ) : Tame a (List.replicate k 0) where
  grow b hb := by
    rw [run_zeros]
    induction b, hb using Nat.le_induction with
    | base => rw [pow_one]; omega
    | succ b hb ih => rw [pow_succ]; nlinarith
  strict b hb := by
    rw [run_zeros, run_zeros]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  below ds h b hb := by
    rw [below_zeros h]
  shift l n rest h := by
    have : n + 1 ∈ List.replicate k 0 := by rw [h]; simp
    simp at this

section Step

variable {a k n : ℕ} {rest : List ℕ} (ha : 3 ≤ a)
  (tame : ∀ low : List ℕ, low.length = k → Tame a (low ++ n :: rest))

include ha tame in
private theorem step_mono {x y : ℕ} (hx : 1 ≤ x) (hy : x ≤ y) :
    step a k n rest x ≤ step a k n rest y := by
  cases k with
  | zero => exact (tame [] rfl).mono hx hy
  | succ k =>
    have h := tame (List.replicate k (a - 1) ++ [y - 1]) (by simp)
    rw [List.append_assoc] at h
    exact h.below _ (List.rel_append (controls_le_refl _)
      (.cons (by omega) (controls_le_refl _))) a (by omega)

include ha tame in
/-- One step of the recursion is worth at least the array with the pivot lowered. -/
private theorem le_step {x : ℕ} (hx : 3 ≤ x) :
    run a (List.replicate k 0 ++ n :: rest) x ≤ step a k n rest x := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    have tame' (low : List ℕ) (i : ℕ) (len : low.length = k) : Tame a (low ++ i :: n :: rest) := by
      have h := tame (low ++ [i]) (by simp [len])
      rwa [List.append_assoc] at h
    have descend (i : ℕ) : ∀ b, 2 ≤ b → run a (List.replicate k 0 ++ 0 :: n :: rest) (b + i) ≤
        run a (List.replicate k 0 ++ i :: n :: rest) b := by
      induction i with
      | zero => exact fun b _ => le_rfl
      | succ i ih =>
        intro b hb
        rw [show b + (i + 1) = b + 1 + i by ring]
        exact (ih (b + 1) (by omega)).trans
          ((tame' (List.replicate k 0) (i + 1) (by simp)).shift k i _ rfl b hb)
    rw [List.replicate_succ', List.append_assoc]
    calc run a (List.replicate k 0 ++ 0 :: n :: rest) x
        ≤ run a (List.replicate k 0 ++ 0 :: n :: rest) (a + (x - 1)) :=
          (tame' _ 0 (by simp)).mono (by omega) (by omega)
      _ ≤ run a (List.replicate k 0 ++ (x - 1) :: n :: rest) a := descend _ a (by omega)
      _ ≤ step a (k + 1) n rest x :=
        (tame' _ _ (by simp)).below _
          (List.rel_append (replicate_le (Nat.zero_le _) k) (controls_le_refl _)) a (by omega)

include ha tame in
private theorem iterate_step_grow (m : ℕ) : 3 + 2 * m ≤ (step a k n rest)^[m] a := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := le_step ha tame (x := (step a k n rest)^[m] a) (by omega)
    have h2 := (tame (List.replicate k 0) (by simp)).grow ((step a k n rest)^[m] a) (by omega)
    omega

include ha tame in
private theorem tame_pivot : Tame a (List.replicate k 0 ++ (n + 1) :: rest) := by
  have low := tame (List.replicate k 0) (by simp)
  have grow := iterate_step_grow ha tame
  have shift (b : ℕ) (hb : 2 ≤ b) : run a (List.replicate k 0 ++ n :: rest) (b + 1) ≤
      run a (List.replicate k 0 ++ (n + 1) :: rest) b := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [show m + 2 = m + 1 + 1 from rfl, run_pivot, Function.iterate_succ_apply']
    have := grow m
    exact (low.mono (by omega) (by omega)).trans (le_step ha tame (by omega))
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun ds h b hb => ?_, fun k' n' rest' h b hb => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [run_pivot]
    have := grow m
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [run_pivot, run_pivot, Function.iterate_succ_apply']
    have := grow m
    have := le_step ha tame (x := (step a k n rest)^[m] a) (by omega)
    have := low.grow ((step a k n rest)^[m] a) (by omega)
    omega
  · obtain ⟨c, tail, rfl, hc, htail⟩ := below_pivot_form h
    cases c with
    | zero =>
      have first := low.below _ (List.rel_append (controls_le_refl _) (.cons (Nat.zero_le n) htail))
        b hb
      obtain rfl | hb' := hb.eq_or_lt
      · rw [run_one, run_one]
      · exact (first.trans (low.strict b hb).le).trans (shift b hb')
    | succ c =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
      rw [run_pivot, run_pivot]
      clear hb
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have pos := run_pos (by omega : 0 < a) (List.replicate k 0 ++ (c + 1) :: tail)
          (Nat.succ_pos m)
        rw [Nat.succ_eq_add_one, run_pivot] at pos
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine le_trans ?_ (step_mono ha tame pos ih)
        cases k with
        | zero => exact (tame [] rfl).below _ (.cons (by omega) htail) _ pos
        | succ k =>
          have h := tame (List.replicate k (a - 1) ++ [(step a (k + 1) c tail)^[m] a - 1]) (by simp)
          rw [List.append_assoc] at h
          exact h.below _ (List.rel_append (controls_le_refl _)
            (.cons le_rfl (.cons (by omega) htail))) a (by omega)
  · obtain ⟨rfl, rfl, rfl⟩ := pivot_form_unique h
    exact shift b hb

end Step

private theorem tame {a : ℕ} (ha : 3 ≤ a) (cs : List ℕ) : Tame a cs :=
  controls_induction (tame_zeros ha) (fun _ _ _ => tame_pivot ha) cs

/-- A larger prime gives a larger array. -/
theorem run_strict {a b d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (h : b < d) (cs : List ℕ) :
    run a cs b < run a cs d :=
  ((tame ha cs).strict b hb).trans_le ((tame ha cs).mono (by omega) h)

/-- A larger prime and larger controls give at least as large an array. -/
theorem run_controls_le {a b d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (h : b ≤ d) {cs ds : List ℕ}
    (hc : List.Forall₂ (· ≤ ·) cs ds) : run a cs b ≤ run a ds d :=
  ((tame ha ds).below cs hc b hb).trans ((tame ha ds).mono hb h)

/-- A larger base gives at least as large an array. -/
theorem run_base_le {a A b : ℕ} (ha : 3 ≤ a) (hA : a ≤ A) (hb : 1 ≤ b) (cs : List ℕ) :
    run a cs b ≤ run A cs b := by
  induction cs using controls_induction generalizing b with
  | zeros k => rw [run_zeros, run_zeros]; exact Nat.pow_le_pow_left hA b
  | pivot k n rest ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [run_pivot, run_pivot]
    clear hb
    induction m with
    | zero => exact hA
    | succ m ihm =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have pos : 3 + 2 * m ≤ (step a k n rest)^[m] a :=
        iterate_step_grow ha (fun low _ => tame ha _) m
      refine le_trans ?_ (step_mono (ha.trans hA) (fun low _ => tame (ha.trans hA) _)
        (by omega) ihm)
      cases k with
      | zero => exact ih [] rfl (by omega)
      | succ k =>
        have h := ih (List.replicate k (a - 1) ++ [(step a (k + 1) n rest)^[m] a - 1]) (by simp)
          (by omega : 1 ≤ a)
        rw [List.append_assoc] at h
        exact h.trans (run_controls_le (ha.trans hA) (by omega) hA
          (List.rel_append (replicate_le (by omega) k) (controls_le_refl _)))

/-- An array grows with its base, its prime and its controls together. -/
theorem run_le_run {a A b d : ℕ} (ha : 3 ≤ a) (hA : a ≤ A) (hb : 1 ≤ b) (h : b ≤ d)
    {cs ds : List ℕ} (hc : List.Forall₂ (· ≤ ·) cs ds) : run a cs b ≤ run A ds d :=
  (run_base_le ha hA hb cs).trans (run_controls_le (ha.trans hA) hb h hc)

/-- The comparison is strict as soon as the prime grows. -/
theorem run_lt_run {a A b d : ℕ} (ha : 3 ≤ a) (hA : a ≤ A) (hb : 1 ≤ b) (h : b < d)
    {cs ds : List ℕ} (hc : List.Forall₂ (· ≤ ·) cs ds) : run a cs b < run A ds d :=
  (run_le_run ha hA hb le_rfl hc).trans_lt (run_strict (ha.trans hA) hb h ds)

/-! ## A later control outweighs the earlier ones -/

private theorem big_of_pos_control {c : ℕ} (hc : 1 ≤ c) (rest : List ℕ) :
    101 ≤ run 3 (c :: rest) 3 := by
  refine le_trans ?_ (run_controls_le le_rfl (by decide) le_rfl (.cons hc (zeros_le rest)))
  have h := run_pivot 3 0 0 2 (List.replicate rest.length 0)
  have zero : step 3 0 0 (List.replicate rest.length 0) = fun b => 3 ^ b :=
    funext fun b => run_zeros 3 (rest.length + 1) b
  rw [zero] at h
  exact (by norm_num : 101 ≤ 3 ^ 3 ^ 3).trans_eq h.symm

private theorem run_three_pivot (k n : ℕ) (rest : List ℕ) :
    run 3 (List.replicate k 0 ++ (n + 1) :: rest) 3 = step 3 k n rest (step 3 k n rest 3) :=
  run_pivot 3 k n 2 rest

private theorem raise_first {c b : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b) (hb' : b ≤ 100) (rest : List ℕ) :
    run 3 (c :: rest) b < run 3 ((c + 1) :: rest) 3 := by
  have big : 101 ≤ step 3 0 c rest 3 := big_of_pos_control hc rest
  exact (run_strict le_rfl hb (by omega) _).trans_eq (run_three_pivot 0 c rest).symm

private theorem le_raise_later (k n : ℕ) (rest : List ℕ) :
    run 3 (List.replicate k 0 ++ 100 :: n :: rest) 3 ≤
      run 3 (List.replicate (k + 1) 0 ++ (n + 1) :: rest) 3 := by
  have big : 101 ≤ step 3 (k + 1) n rest 3 := by
    cases k
    · exact big_of_pos_control (by decide : 1 ≤ 2) (n :: rest)
    · exact big_of_pos_control (by decide : 1 ≤ 2) _
  rw [run_three_pivot (k + 1)]
  exact run_controls_le le_rfl (by decide) le_rfl
    (List.rel_append (replicate_le (Nat.zero_le _) k) (.cons (by omega) (controls_le_refl _)))

/-- At base three, a control raised by one outweighs a prime and earlier controls of one hundred. -/
theorem run_hundred_lt (k n : ℕ) (rest : List ℕ) :
    run 3 (List.replicate (k + 1) 99 ++ n :: rest) 100 <
      run 3 (List.replicate (k + 1) 0 ++ (n + 1) :: rest) 3 := by
  refine lt_of_lt_of_le ?_ (le_raise_later k n rest)
  rw [List.replicate_succ', List.append_assoc]
  induction k generalizing n rest with
  | zero => exact raise_first (by decide : 1 ≤ 99) (by decide) le_rfl _
  | succ k ih =>
    rw [List.replicate_succ', List.append_assoc]
    exact (ih 99 (n :: rest)).trans_le (le_raise_later k 99 (n :: rest))

/-! ## Base ten against base three -/

private theorem step_ten_le {k n x y : ℕ} {rest : List ℕ}
    (row : ∀ low : List ℕ, low.length = k → ∀ b, 1 ≤ b →
      4 * run 10 (low ++ n :: rest) b ≤ run 3 (low ++ n :: rest) (4 * b))
    (hx : 2 ≤ x) (hy : 4 * x ≤ y) : 4 * step 10 k n rest x ≤ step 3 k n rest y := by
  cases k with
  | zero =>
    exact (row [] rfl x (by omega)).trans
      (run_controls_le le_rfl (by omega) hy (controls_le_refl _))
  | succ k =>
    have h := row (List.replicate k 9 ++ [x - 1]) (by simp) 10 (by decide)
    rw [List.append_assoc] at h
    refine h.trans (le_trans (b := run 3 (List.replicate k 0 ++ (x - 1 + 1) :: n :: rest) 3) ?_ ?_)
    · cases k with
      | zero => exact (raise_first (by omega) (by decide) (by decide) _).le
      | succ k =>
        exact (run_controls_le le_rfl (by decide) (by decide)
          (List.rel_append (replicate_le (by decide) _) (controls_le_refl _))).trans
          (run_hundred_lt k (x - 1) (n :: rest)).le
    · exact run_controls_le le_rfl (by decide) le_rfl
        (List.rel_append (replicate_le (by decide) k) (.cons (by omega) (controls_le_refl _)))

/-- Replacing base ten by base three costs at most a fourfold prime, whatever the controls. -/
theorem four_mul_run_ten_le (cs : List ℕ) {b : ℕ} (hb : 1 ≤ b) :
    4 * run 10 cs b ≤ run 3 cs (4 * b) := by
  induction cs using controls_induction generalizing b with
  | zeros k =>
    rw [run_zeros, run_zeros, pow_mul]
    calc 4 * 10 ^ b ≤ 8 ^ b * 10 ^ b := by
          gcongr
          exact (by decide : 4 ≤ 8 ^ 1).trans (Nat.pow_le_pow_right (by decide) hb)
      _ = 80 ^ b := (mul_pow 8 10 b).symm
      _ ≤ (3 ^ 4) ^ b := Nat.pow_le_pow_left (by decide) b
  | pivot k n rest ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [run_pivot]
    clear hb
    induction m with
    | zero =>
      refine (by decide : 4 * 10 ≤ 3 ^ 4).trans ?_
      rw [← run_zeros 3 (List.replicate k 0 ++ (n + 1) :: rest).length]
      exact run_controls_le le_rfl (by decide) le_rfl (zeros_le _)
    | succ m ihm =>
      have grow : 3 + 2 * m ≤ (step 10 k n rest)^[m] 10 :=
        iterate_step_grow (by decide) (fun low _ => tame (by decide) _) m
      have h := step_ten_le (fun low len b hb => ih low len hb) (by omega) ihm
      rw [← run_pivot_succ 3 k n rest (by omega)] at h
      rw [Function.iterate_succ_apply']
      exact h.trans (run_controls_le le_rfl (by omega) (by omega) (controls_le_refl _))

/-! ## The two comparisons for named arrays -/

private theorem le_hundreds {low : List ℕ} (h : ∀ c ∈ low, c ≤ 99) :
    List.Forall₂ (· ≤ ·) low (List.replicate low.length 99) := by
  induction low with
  | nil => exact .nil
  | cons c low ih =>
    exact .cons (h c List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem c hd))

/-- An array of base and prime ten is decided by the last control that differs, when the earlier
ones are at most one hundred. The larger array can have any base and prime from three on. -/
theorem run_ten_lt {A d n p : ℕ} {low up rest rest' : List ℕ} (hA : 3 ≤ A) (hd : 3 ≤ d)
    (len : low.length = up.length) (pos : 0 < low.length) (small : ∀ c ∈ low, c ≤ 99) (hn : n < p)
    (hr : List.Forall₂ (· ≤ ·) rest rest') :
    run 10 (low ++ n :: rest) 10 < run A (up ++ p :: rest') d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' pos
  have cross := four_mul_run_ten_le (low ++ n :: rest) (by decide : 1 ≤ 10)
  have positive := run_pos (by decide : 0 < 10) (low ++ n :: rest) (by decide : 0 < 10)
  have low_le := le_hundreds small
  have le_up := zeros_le up
  rw [← len, hk] at le_up
  rw [hk] at low_le
  calc run 10 (low ++ n :: rest) 10
      < run 3 (low ++ n :: rest) (4 * 10) := by omega
    _ ≤ run 3 (List.replicate (k + 1) 99 ++ n :: rest) 100 :=
      run_controls_le le_rfl (by decide) (by decide) (List.rel_append low_le (controls_le_refl _))
    _ < run 3 (List.replicate (k + 1) 0 ++ (n + 1) :: rest) 3 := run_hundred_lt k n rest
    _ ≤ run A (up ++ p :: rest') d :=
      run_le_run le_rfl hA (by decide) hd (List.rel_append le_up (.cons hn hr))

/-- An array of base and prime ten with controls up to one hundred is below any longer row that
repeats one number, from three on. -/
theorem run_ten_lt_replicate {A d c l : ℕ} {low : List ℕ} (hA : 3 ≤ A) (hd : 3 ≤ d) (hc : 1 ≤ c)
    (pos : 0 < low.length) (small : ∀ c ∈ low, c ≤ 99) (len : low.length < l) :
    run 10 low 10 < run A (List.replicate l c) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt len
  rw [← run_append_zeros 10 (m + 1) low, add_assoc, List.replicate_add _ _ c]
  exact run_ten_lt hA hd (List.length_replicate ..).symm pos small hc (replicate_le (Nat.zero_le c) m)

/-- Rows that repeat one number grow with the base, the prime, that number and the length. -/
theorem run_replicate_le {a A b d c c' k l : ℕ} (ha : 3 ≤ a) (hA : a ≤ A) (hb : 1 ≤ b)
    (hd : b ≤ d) (hc : c ≤ c') (hl : k ≤ l) :
    run a (List.replicate k c) b ≤ run A (List.replicate l c') d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [← run_append_zeros a m, List.replicate_add]
  exact run_le_run ha hA hb hd
    (List.rel_append (replicate_le hc k) (replicate_le (Nat.zero_le c') m))

end Googology.LinearArray.Order
