import Googology.Catalog.FriedmanBounds

/-!
# A binary witness for Friedman's m(4)

The word at the end of this file has 48 runs and length 5,504,899. We prove that it
works by checking its run lengths in the kernel. Offsets x = i - 1 and y = j - 1
are zero-based, so the two windows occupy [x, 2x + 2) and [y, 2y + 2).

Fix the two starting runs. A constant source window is handled by `const_no`.
Otherwise its first block ends at e and has length e - x. Scan the target runs
for the run where the last letter of this block could be matched. The next
source letter is different, so the rest of the source must embed after the end f
of that target run. The two tails are prefixes of fixed words, of lengths
2x + 2 - e and 2y + 2 - f. By `shrink`, it suffices to test a single pair of offsets for
each such run, as proved in `corner_false`.

Only one direction of correctness is needed. A false result from `fits` rules
out a subsequence embedding. A true result from `allRows` certifies that all
prohibited embeddings are absent. The checker may reject other valid words.
-/

namespace Googology.M4

abbrev Runs := List (Fin 2 × Nat)

def expand : Runs → List (Fin 2)
  | [] => []
  | (a, n) :: r => List.replicate n a ++ expand r

def cut : Runs → Nat → Runs
  | [], _ => []
  | _, 0 => []
  | (a, n) :: r, l + 1 => (a, min n (l + 1)) :: cut r (l + 1 - n)

theorem expand_cut (x : Runs) (l : Nat) :
    expand (cut x l) = (expand x).take l := by
  induction x generalizing l with
  | nil => simp [cut, expand]
  | cons h t ih =>
    rcases h with ⟨a, n⟩
    cases l with
    | zero => simp [cut, expand]
    | succ l => simp [cut, expand, List.take_append, ih, Nat.min_comm]

/-- Exhausted fuel conservatively reports a possible embedding. -/
def fitsAux : Nat → Runs → Runs → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => true
  | f + 1, (_, 0) :: x, y => fitsAux f x y
  | _ + 1, (_, _ + 1) :: _, [] => false
  | f + 1, (a, n + 1) :: x, (_, 0) :: y => fitsAux f ((a, n + 1) :: x) y
  | f + 1, (a, n + 1) :: x, (b, m + 1) :: y =>
      if a = b then
        if n ≤ m then fitsAux f x ((b, m - n) :: y)
        else fitsAux f ((a, n - m) :: x) y
      else fitsAux f ((a, n + 1) :: x) y

private theorem skip_ne {a b : Fin 2} {x y : List (Fin 2)} (hab : a ≠ b)
    (m : Nat) (h : (a :: x).Sublist (List.replicate m b ++ y)) :
    (a :: x).Sublist y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append] at h
    cases h with
    | cons _ h => exact ih h
    | cons_cons _ h => exact (hab rfl).elim

private theorem cancel_left {a : Fin 2} {x y : List (Fin 2)} {n m : Nat}
    (hnm : n ≤ m)
    (h : (List.replicate n a ++ x).Sublist (List.replicate m a ++ y)) :
    x.Sublist (List.replicate (m - n) a ++ y) := by
  have hm : m = n + (m - n) := by omega
  rw [hm, ← List.replicate_append_replicate, List.append_assoc] at h
  exact (List.append_sublist_append_left _).mp h

private theorem cancel_right {a : Fin 2} {x y : List (Fin 2)} {n m : Nat}
    (hmn : m ≤ n)
    (h : (List.replicate n a ++ x).Sublist (List.replicate m a ++ y)) :
    (List.replicate (n - m) a ++ x).Sublist y := by
  have hn : n = m + (n - m) := by omega
  rw [hn, ← List.replicate_append_replicate, List.append_assoc] at h
  exact (List.append_sublist_append_left _).mp h

theorem fitsAux_of_sub {x y : Runs} (f : Nat)
    (h : (expand x).Sublist (expand y)) : fitsAux f x y = true := by
  induction f generalizing x y with
  | zero => rfl
  | succ f ih =>
    cases x with
    | nil => rfl
    | cons ax x =>
      rcases ax with ⟨a, n⟩
      cases n with
      | zero =>
        simp only [expand, List.replicate_zero, List.nil_append] at h
        exact ih h
      | succ n =>
        cases y with
        | nil =>
          simp [expand, List.replicate_succ] at h
        | cons byy y =>
          rcases byy with ⟨b, m⟩
          cases m with
          | zero =>
            simp only [expand, List.replicate_zero, List.nil_append] at h
            exact ih h
          | succ m =>
            by_cases hab : a = b
            · subst b
              by_cases hnm : n ≤ m
              · simp only [fitsAux, ite_eq_left hnm]
                apply ih
                simpa only [expand, Nat.add_sub_add_right] using
                  cancel_left (n := n + 1) (m := m + 1) (by omega) h
              · simp only [fitsAux, ite_eq_right hnm]
                apply ih
                simpa only [expand, Nat.add_sub_add_right] using
                  cancel_right (n := n + 1) (m := m + 1) (by omega) h
            · simp only [fitsAux, ite_eq_right hab]
              apply ih
              exact skip_ne hab (m + 1) h

/-- Compressed greedy subsequence test. The recursive fuel counts runs, not letters. -/
def fits (x y : Runs) (l k : Nat) : Bool :=
  fitsAux (x.length + y.length) (cut x l) (cut y k)

theorem fits_of_sub {x y : Runs} {l k : Nat}
    (h : ((expand x).take l).Sublist ((expand y).take k)) : fits x y l k = true := by
  apply fitsAux_of_sub
  simpa only [expand_cut] using h

/-! ## Matching the first block against a target run -/

theorem split_prefix {a : Fin 2} {n : Nat} {xs ys zs : List (Fin 2)}
    (h : (List.replicate n a ++ xs).Sublist (ys ++ zs)) :
    n ≤ ys.count a ∨ (List.replicate (n - ys.count a) a ++ xs).Sublist zs := by
  induction ys generalizing n with
  | nil => exact Or.inr (by simpa using h)
  | cons b ys ih =>
    cases n with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ n =>
      by_cases eq : b = a
      · subst b
        have h' : (List.replicate n a ++ xs).Sublist (ys ++ zs) :=
          by simpa [List.replicate_succ] using h
        rcases ih h' with hn | hs
        · exact Or.inl (by simpa using Nat.succ_le_succ hn)
        · exact Or.inr (by simpa using hs)
      · have h' : (List.replicate (n + 1) a ++ xs).Sublist (ys ++ zs) := by
          rcases List.sublist_cons_iff.mp h with hs | ⟨ls, he, _⟩
          · exact hs
          · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at he
            exact (eq he.1.symm).elim
        simpa [List.count_cons_of_ne eq] using ih h'

theorem drop_initial {xs ys : List (Fin 2)} {n : Nat} {a : Fin 2}
    (h : (List.replicate n a ++ xs).Sublist ys) : xs.Sublist ys :=
  (List.sublist_append_right _ _).trans h

/-- Either a matching run can consume the whole first block, or the leftover
copies must be matched later. The second letter b cannot match the run in the
first case since it differs from a. -/
theorem split_cut {a b c : Fin 2} {n m k : Nat} {xs ys : List (Fin 2)}
    (ne : b ≠ a) (n_pos : 0 < n)
    (h : (List.replicate n a ++ b :: xs).Sublist
      ((List.replicate m c ++ ys).take k)) :
    (n ≤ (if a = c then m else 0) ∧ (b :: xs).Sublist (ys.take (k - m))) ∨
    ((if a = c then m else 0) < n ∧
      (List.replicate (n - (if a = c then m else 0)) a ++ b :: xs).Sublist
        (ys.take (k - m))) := by
  rw [List.take_append, List.take_replicate, List.length_replicate] at h
  by_cases eq : a = c
  · subst c
    simp only [ite_true]
    by_cases hn : n ≤ m
    · exact Or.inl ⟨hn, skip_ne ne _ (drop_initial h)⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rcases split_prefix h with hle | hs
      · simp only [List.count_replicate, beq_self_eq_true, ite_true] at hle
        omega
      · simp only [List.count_replicate, beq_self_eq_true, ite_true] at hs
        have hrep : (List.replicate (n - m) a).Sublist
            (List.replicate (n - min k m) a) :=
          (List.replicate_sublist_replicate a).mpr (by omega)
        exact (hrep.append_right (b :: xs)).trans hs
  · simp only [eq, ite_false, Nat.sub_zero]
    refine Or.inr ⟨n_pos, ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      simpa only [List.replicate_succ, List.cons_append] using
        (skip_ne eq _ (by simpa only [List.replicate_succ, List.cons_append] using h))

/-- In a subsequence embedding we may discard a suffix of the target
    if we discard at least as many elements of the source. -/
private theorem shrinkAux {α : Type} {xs ys : List α} {i j : Nat}
    (h : xs.Sublist ys) (hij : ys.length + i ≤ j + xs.length) :
    (xs.take i).Sublist (ys.take j) := by
  induction h generalizing i j with
  | slnil => simp
  | @cons xs ys a h ih =>
    cases j with
    | zero =>
      have hlen := h.length_le
      simp only [List.length_cons] at hij
      omega
    | succ j =>
      simp only [List.length_cons] at hij
      rw [List.take_succ_cons]
      exact .cons a (ih (by omega))
  | @cons_cons xs ys a h ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero =>
        have hlen := h.length_le
        simp only [List.length_cons] at hij
        omega
      | succ j =>
        simp only [List.length_cons] at hij
        rw [List.take_succ_cons, List.take_succ_cons]
        exact .cons_cons a (ih (by omega))

theorem shrink {xs ys : List (Fin 2)} {l k l' k' : Nat}
    (hlen : l ≤ xs.length) (h : (xs.take l).Sublist (ys.take k))
    (hl : l' ≤ l) (hk : k + l' ≤ k' + l) :
    (xs.take l').Sublist (ys.take k') := by
  have hs := shrinkAux (i := l') (j := k') h (by
    simp only [List.length_take]
    omega)
  rw [List.take_take, List.take_take] at hs
  have ht := List.take_sublist k (ys.take k')
  rw [List.take_take] at ht
  rw [Nat.min_comm k k'] at ht
  rw [Nat.min_eq_left hl] at hs
  exact hs.trans ht

/-! ## Constant source windows -/

/-- Two enlarged targets suffice for all constant windows in this run.
The first covers starts up to lo + 2. The second keeps the whole suffix. -/
def constOK (a : Fin 2) (xs : Runs) (lo e : Nat) : Bool :=
  if e < 2 * lo + 2 then true
  else
    let src : Runs := [(a, lo + 2)]
    let near : Runs := (a, e - (lo + 1)) :: xs
    let far : Runs := (a, e - (lo + 3)) :: xs
    !(fits src near (lo + 2) (lo + 5)) &&
      !(fitsAux (xs.length + 2) src far)

private theorem drop_within_run {a : Fin 2} {xs : Runs} {lo e p : Nat}
    {w : List (Fin 2)} (hw : w.drop lo = List.replicate (e - lo) a ++ expand xs)
    (hl : lo ≤ p) (hr : p ≤ e) :
    w.drop p = List.replicate (e - p) a ++ expand xs := by
  have hd := congrArg (List.drop (p - lo)) hw
  rw [List.drop_drop, show lo + (p - lo) = p by omega,
    List.drop_append_of_le_length (by simp only [List.length_replicate]; omega),
    List.drop_replicate, show e - lo - (p - lo) = e - p by omega] at hd
  exact hd

private theorem near_const {w : List (Fin 2)} {lo y : Nat}
    (h₁ : lo + 1 ≤ y) (h₂ : y ≤ lo + 2) :
    ((w.drop y).take (y + 2)).Sublist ((w.drop (lo + 1)).take (lo + 5)) := by
  rw [List.take_drop, List.take_drop]
  have ht := List.take_sublist (y + (y + 2)) (w.take (lo + 1 + (lo + 5)))
  rw [List.take_take, Nat.min_eq_left (by omega)] at ht
  have hd := List.drop_sublist (y - (lo + 1)) ((w.take (lo + 1 + (lo + 5))).drop (lo + 1))
  rw [List.drop_drop, show lo + 1 + (y - (lo + 1)) = y by omega] at hd
  exact (ht.drop y).trans hd

theorem const_no {a : Fin 2} {xs : Runs} {lo e x y : Nat} {w : List (Fin 2)}
    (hlo : 3 ≤ lo) (hx : lo ≤ x) (hxy : x < y) (hc : 2 * x + 2 ≤ e)
    (hw : w.drop lo = List.replicate (e - lo) a ++ expand xs)
    (ok : constOK a xs lo e = true)
    (h : ((w.drop x).take (x + 2)).Sublist ((w.drop y).take (y + 2))) : False := by
  rw [drop_within_run hw hx (by omega),
    List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
    List.take_replicate, Nat.min_eq_left (by omega)] at h
  have hs : (List.replicate (lo + 2) a).Sublist ((w.drop y).take (y + 2)) :=
    ((List.replicate_sublist_replicate a).mpr (by omega)).trans h
  simp only [constOK, ite_eq_right (by omega : ¬ e < 2 * lo + 2), Bool.and_eq_true] at ok
  by_cases hy : y ≤ lo + 2
  · have hn := hs.trans (near_const (lo := lo) (by omega) hy)
    rw [drop_within_run hw (by omega : lo ≤ lo + 1) (by omega)] at hn
    have hf : fits [(a, lo + 2)] ((a, e - (lo + 1)) :: xs) (lo + 2) (lo + 5) = true := by
      apply fits_of_sub
      simpa [expand] using hn
    simp [hf] at ok
  · have hd := List.drop_sublist (y - (lo + 3)) (w.drop (lo + 3))
    rw [List.drop_drop, show lo + 3 + (y - (lo + 3)) = y by omega] at hd
    have ht := (hs.trans (List.take_sublist (y + 2) (w.drop y))).trans hd
    rw [drop_within_run hw (by omega : lo ≤ lo + 3) (by omega)] at ht
    have hf : fitsAux (xs.length + 2) [(a, lo + 2)] ((a, e - (lo + 3)) :: xs) = true := by
      apply fitsAux_of_sub
      simpa [expand] using ht
    simp [hf] at ok

/-! ## Nonconstant source windows -/

open List

/-- After the initial block of matching letters, only the least feasible
source offset and the corresponding greatest target offset need a test.
For an actual embedding at (x, y), these offsets satisfy i ≤ x and
y + i ≤ j + x, so the source tail loses at least as many letters as the target.
When `vary` is true the target padding is also added to the source block. -/
def corner (xs ys : Runs) (lo e u v c f : Nat) (vary : Bool) : Bool :=
  let i := max lo (e + (if vary then u else 0) - c)
  let j := if vary then min v (c + i - e) else v
  if e ≤ i ∨ j ≤ i ∨ 2 * j + 2 ≤ f then true
  else !(fits xs ys (2 * i + 2 - e) (2 * j + 2 - f))

theorem corner_false {xs ys : Runs} {lo e u v c f x y : Nat} {vary : Bool}
    (hx : lo ≤ x) (he : x < e) (hlo : e < 2 * lo + 2) (hy : u ≤ y) (hv : y ≤ v)
    (hxy : x < y) (hc : e + (if vary then y else 0) ≤ c + x)
    (hlen : 2 * x + 2 - e ≤ (expand xs).length)
    (h : ((expand xs).take (2 * x + 2 - e)).Sublist ((expand ys).take (2 * y + 2 - f))) :
    corner xs ys lo e u v c f vary = false := by
  let i := max lo (e + (if vary then u else 0) - c)
  let j := if vary then min v (c + i - e) else v
  have hi : lo ≤ i ∧ i ≤ x := by unfold i; cases vary <;> simp at hc ⊢ <;> omega
  have hj : i < j ∧ y + i ≤ j + x := by
    unfold j
    cases vary <;> simp at hc ⊢ <;> omega
  have hk : 2 * y + 2 - f + (2 * i + 2 - e) ≤ 2 * j + 2 - f + (2 * x + 2 - e) := by omega
  have hs := shrink hlen h (l' := 2 * i + 2 - e) (by omega) hk
  have hl := hs.length_le
  simp only [length_take] at hl
  have ok : ¬ (e ≤ i ∨ j ≤ i ∨ 2 * j + 2 ≤ f) := by omega
  change (if e ≤ i ∨ j ≤ i ∨ 2 * j + 2 ≤ f then true else
    !(fits xs ys (2 * i + 2 - e) (2 * j + 2 - f))) = false
  rw [ite_eq_right ok, fits_of_sub hs]
  rfl

/-- Scan the target runs for the run where the source's initial block
could finish matching. f counts positions and c counts copies of a. -/
def scan (a : Fin 2) (xs : Runs) (lo e u v : Nat) (vary : Bool)
    (c f : Nat) : Runs → Bool
  | [] => true
  | (b, m) :: ys =>
    if 2 * v + 2 ≤ f + m then true
    else if a = b then
      corner xs ys lo e u v (c + m) (f + m) vary &&
      scan a xs lo e u v vary (c + m) (f + m) ys
    else scan a xs lo e u v vary c (f + m) ys

theorem scan_false {a b : Fin 2} {xs : Runs} {lo e u v x y : Nat} {vary : Bool}
    {zs : List (Fin 2)}
    (hx : lo ≤ x) (he : x < e) (hlo : e < 2 * lo + 2) (hy : u ≤ y) (hv : y ≤ v)
    (hxy : x < y) (hlen : 2 * x + 2 - e ≤ (expand xs).length)
    (ht : (expand xs).take (2 * x + 2 - e) = b :: zs) (ne : b ≠ a)
    (ys : Runs) (c f : Nat) (hc : c + x < e + (if vary then y else 0))
    (h : (replicate (e + (if vary then y else 0) - (c + x)) a ++ b :: zs).Sublist
            ((expand ys).take (2 * y + 2 - f))) :
    scan a xs lo e u v vary c f ys = false := by
  induction ys generalizing c f with
  | nil => simp [expand] at h
  | cons head ys ih =>
    obtain ⟨d, m⟩ := head
    rw [expand] at h
    have hc' : 0 < e + (if vary then y else 0) - (c + x) := by omega
    have hs := split_cut ne hc' h
    rw [show 2 * y + 2 - f - m = 2 * y + 2 - (f + m) by omega] at hs
    have hf : ¬ 2 * v + 2 ≤ f + m := by
      intro hf
      rw [show 2 * y + 2 - (f + m) = 0 by omega] at hs
      simp at hs
    rw [scan, ite_eq_right hf]
    by_cases hd : a = d
    · rw [ite_eq_left hd]
      rw [ite_eq_left hd] at hs
      rcases hs with ⟨hn, hs⟩ | ⟨hn, hs⟩
      · rw [← ht] at hs
        rw [corner_false (c := c + m) (vary := vary) hx he hlo hy hv hxy (by omega) hlen hs]
        rfl
      · rw [show e + (if vary then y else 0) - (c + x) - m =
                e + (if vary then y else 0) - (c + m + x) by omega] at hs
        rw [ih (c + m) (f + m) (by omega) hs, Bool.and_false]
    · rw [ite_eq_right hd]
      rw [ite_eq_right hd] at hs
      rcases hs with ⟨hn, hs⟩ | ⟨hn, hs⟩
      · omega
      · exact ih c (f + m) hc hs

theorem suffix_eq {w : List (Fin 2)} {u y m : Nat} {t : Fin 2} {ys : Runs}
    (hw : w.drop u = expand ((t, m) :: ys)) (hu : u ≤ y) (hd : y ≤ u + m) :
    w.drop y = replicate (u + m - y) t ++ expand ys := by
  apply drop_within_run _ hu hd
  simpa [expand] using hw

theorem suffix_next {w : List (Fin 2)} {u m : Nat} {t : Fin 2} {ys : Runs}
    (hw : w.drop u = expand ((t, m) :: ys)) :
    w.drop (u + m) = expand ys := by
  simpa using suffix_eq hw (show u ≤ u + m by omega) (Nat.le_refl _)

theorem padded {w : List (Fin 2)} {y d : Nat} {t : Fin 2} {ys : Runs}
    (hw : w.drop y = replicate (d - y) t ++ expand ys) (hd : y ≤ d) :
    replicate y t ++ ((w.drop y).take (y + 2)) =
      (expand ((t, d) :: ys)).take (2 * y + 2) := by
  rw [hw]
  conv =>
    rhs
    rw [expand, show 2 * y + 2 = y + (y + 2) by omega, take_add,
      take_append_of_le_length (by simpa using hd), take_replicate, Nat.min_eq_left hd,
      drop_append_of_le_length (by simpa using hd), drop_replicate]

/-- Check each run in which the target may start. Its initial offset y
is accounted for by padding this run back to position zero. -/
def targets (a : Fin 2) (xs : Runs) (lo e bound u : Nat) : Runs → Bool
  | [] => true
  | (b, m) :: ys =>
    let d := u + m
    let v := min bound (d - 1)
    if bound < u then true
    else (if v ≤ lo then true else
      scan a xs lo e u v (decide (a = b)) 0 0 ((b, d) :: ys)) &&
      targets a xs lo e bound d ys

theorem targets_false {a b : Fin 2} {xs : Runs} {lo e bound x y : Nat}
    {zs w : List (Fin 2)}
    (hx : lo ≤ x) (he : x < e) (hlo : e < 2 * lo + 2) (hxy : x < y)
    (hy : y ≤ bound) (hylen : y < w.length) (hlen : 2 * x + 2 - e ≤ (expand xs).length)
    (ht : (expand xs).take (2 * x + 2 - e) = b :: zs) (ne : b ≠ a)
    (ys : Runs) (u : Nat) (hu : u ≤ y) (hw : w.drop u = expand ys)
    (h : (replicate (e - x) a ++ b :: zs).Sublist ((w.drop y).take (y + 2))) :
    targets a xs lo e bound u ys = false := by
  induction ys generalizing u with
  | nil =>
    have hh := congrArg List.length hw
    simp [expand] at hh
    omega
  | cons head ys ih =>
    obtain ⟨t, m⟩ := head
    rw [targets, ite_eq_right (by omega : ¬ bound < u)]
    by_cases hd : u + m ≤ y
    · rw [ih (u + m) hd (suffix_next hw), Bool.and_false]
    · have hv : y ≤ min bound (u + m - 1) := by omega
      rw [ite_eq_right (by omega : ¬ min bound (u + m - 1) ≤ lo)]
      have hp := padded (suffix_eq hw hu (by omega)) (by omega)
      suffices hh : scan a xs lo e u (min bound (u + m - 1)) (decide (a = t)) 0 0
          ((t, u + m) :: ys) = false by rw [hh]; rfl
      apply scan_false hx he hlo hu hv hxy hlen ht ne
      · omega
      · rw [Nat.sub_zero, ← hp]
        by_cases eq : a = t
        · subst t
          have hs := h.append_left (replicate y a)
          rw [← append_assoc, replicate_append_replicate, show y + (e - x) = e + y - (0 + x) by omega] at hs
          simpa using hs
        · simpa [eq] using h.trans (sublist_append_right (replicate y t) _)

/-! ## Covering all source windows -/

def startsOther (a : Fin 2) : Runs → Bool
  | [] => false
  | (b, m) :: _ => decide (b ≠ a ∧ 0 < m)

/-- For starts in [p, p + n), the first possible offset is max 3 p.
A window crosses the run boundary precisely when x ≥ (p + n)/2 (floor division). -/
def row (bound p : Nat) (a : Fin 2) (n : Nat) (xs : Runs) : Bool :=
  let e := p + n
  let l := max 3 p
  let lo := max l (e/2)
  constOK a xs l e && (if lo ≥ e ∨ bound ≤ lo then true else
    startsOther a xs && targets a xs lo e bound p ((a, n) :: xs))

def allRows (bound p : Nat) : Runs → Bool
  | [] => true
  | (a, n) :: xs => row bound p a n xs && allRows bound (p + n) xs

theorem head_other {a : Fin 2} {xs : Runs} {l : Nat}
    (ho : startsOther a xs = true) (hl : 0 < l) :
    ∃ b zs, (expand xs).take l = b :: zs ∧ b ≠ a := by
  cases xs with
  | nil => simp [startsOther] at ho
  | cons head ys =>
    obtain ⟨b, m⟩ := head
    simp [startsOther] at ho
    cases m with
    | zero => omega
    | succ n =>
      cases l with
      | zero => omega
      | succ k =>
        simp only [expand, replicate_succ, cons_append, take_succ_cons]
        exact ⟨b, _, rfl, ho.1⟩

theorem row_no {w : List (Fin 2)} {x y bound p n : Nat} {a : Fin 2} {xs : Runs}
    (hx : 3 ≤ x) (hxy : x < y) (hy : 2 * y + 2 ≤ w.length) (hb : y ≤ bound)
    (hp : p ≤ x) (he : x < p + n) (hw : w.drop p = expand ((a, n) :: xs))
    (ok : row bound p a n xs = true)
    (h : ((w.drop x).take (x + 2)).Sublist ((w.drop y).take (y + 2))) : False := by
  let e := p + n
  let l := max 3 p
  let lo := max l (e/2)
  have hl : l ≤ x := by unfold l; omega
  rw [row, Bool.and_eq_true] at ok
  by_cases hc : 2 * x + 2 ≤ e
  · exact const_no (by unfold l; omega) hl hxy hc (suffix_eq hw (by unfold l; omega)
      (by unfold e at *; omega)) ok.1 h
  have hlo : lo ≤ x := by unfold lo; omega
  have ht := ok.2
  have he' : x < e := he
  rw [ite_eq_right (by omega : ¬ (lo ≥ e ∨ bound ≤ lo)), Bool.and_eq_true] at ht
  obtain ⟨b, zs, hz, ne⟩ := head_other ht.1 (by omega : 0 < 2 * x + 2 - e)
  have hlen : 2 * x + 2 - e ≤ (expand xs).length := by
    have hh := congrArg List.length (suffix_next hw)
    rw [length_drop] at hh
    unfold e
    omega
  rw [suffix_eq hw hp (by omega), take_append, length_replicate, take_replicate,
    Nat.min_eq_right (by unfold e at *; omega),
    show x + 2 - (p + n - x) = 2 * x + 2 - e by unfold e; omega, hz] at h
  have bad := targets_false hlo he' (by unfold lo; omega) hxy hb (by omega)
    hlen hz ne _ p (by omega) hw h
  exact Bool.noConfusion (ht.2.symm.trans bad)

theorem no_bad_aux {w : List (Fin 2)} {x y bound : Nat}
    (hx : 3 ≤ x) (hxy : x < y) (hy : 2 * y + 2 ≤ w.length) (hb : y ≤ bound)
    (rs : Runs) (p : Nat) (hp : p ≤ x) (hw : w.drop p = expand rs)
    (ok : allRows bound p rs = true) :
    ¬ ((w.drop x).take (x + 2)).Sublist ((w.drop y).take (y + 2)) := by
  induction rs generalizing p with
  | nil =>
    have hh := congrArg List.length hw
    simp [expand] at hh
    omega
  | cons head xs ih =>
    obtain ⟨a, n⟩ := head
    rw [allRows, Bool.and_eq_true] at ok
    by_cases he : x < p + n
    · exact row_no hx hxy hy hb hp he hw ok.1
    · exact ih (p + n) (by omega) (suffix_next hw) ok.2

def sizeRuns : Runs → Nat
  | [] => 0
  | (_, n) :: xs => n + sizeRuns xs

theorem length_expand (xs : Runs) : (expand xs).length = sizeRuns xs := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨a, n⟩ := head
    simp [expand, sizeRuns, ih]

/-! ## The witness -/

def witness : Runs :=
  [(0, 3), (1, 2), (0, 1), (1, 1), (0, 2), (1, 1),
   (0, 4), (1, 1), (0, 1), (1, 4), (0, 12), (1, 9),
   (0, 11), (1, 31), (0, 10), (1, 74), (0, 9), (1, 159),
   (0, 8), (1, 328), (0, 7), (1, 665), (0, 6), (1, 1338),
   (0, 5), (1, 2683), (0, 4), (1, 5372), (0, 3), (1, 10749),
   (0, 2), (1, 21502), (0, 1), (1, 43007), (0, 86010), (1, 3),
   (0, 172025), (1, 1), (0, 1), (1, 1), (0, 344053), (1, 2),
   (0, 688110), (1, 1), (0, 1376224), (1, 2752447), (0, 2), (1, 4)]

theorem witness_length : (expand witness).length = 5504899 := by
  rw [length_expand]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem verified : allRows 2752448 0 witness = true := by decide +kernel

theorem no_bad {x y : Nat} (hx : 3 ≤ x) (hxy : x < y)
    (hy : 2 * y + 2 ≤ (expand witness).length) :
    ¬ (((expand witness).drop x).take (x + 2)).Sublist
      (((expand witness).drop y).take (y + 2)) := by
  apply no_bad_aux hx hxy hy _ witness 0 (Nat.zero_le _) drop_zero verified
  rw [witness_length] at hy
  omega

end Googology.M4

namespace Googology

/-- The explicit binary witness has length 5,504,899. -/
theorem friedmanM_four_witness : 5504899 ≤ friedmanM 4 := by
  change (5504899 : ℕ∞) ≤ supOf _
  apply le_supOf
  refine ⟨M4.expand M4.witness, M4.witness_length, ?_⟩
  intro i j hi hij hj
  have hj' : 2 * j ≤ 5504899 := hj
  have hx : 3 ≤ i - 1 := by omega
  have hxy : i - 1 < j - 1 := by omega
  have hy : 2 * (j - 1) + 2 ≤ (M4.expand M4.witness).length := by
    rw [M4.witness_length]
    omega
  have hbad := M4.no_bad hx hxy hy
  have ei : i - 1 + 2 = i + 1 := by omega
  have ej : j - 1 + 2 = j + 1 := by omega
  simpa only [ei, ej] using hbad

/-- Dougherty's lower bound, recorded in Friedman, *Long Finite Sequences*, §6
immediately before Theorem 6.8. https://doi.org/10.1006/jcta.2000.3154 -/
@[googol_edge]
theorem friedmanM_four_lower : 187205 ≤ friedmanM 4 :=
  le_trans (by decide : (187205 : ℕ∞) ≤ 5504899) friedmanM_four_witness

end Googology
