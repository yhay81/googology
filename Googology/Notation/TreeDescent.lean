import Googology.Notation.BadRun
import Googology.Notation.HereditaryRank
import Googology.Notation.LinearArrayOrder

/-!
# Linear arrays computed by a sequence of trees

A tree may be traded for any tree of smaller rank that fits the size budget, which grows by one at
each step. Look at the branches at the root as a stack of tasks. The top branch a is worked off by
trades, and the number of steps this takes depends on the free budget r, the number of vertices
that could still be added.

* A branch with one vertex is dropped, which frees two units (`Reach.drop_leaf`).
* A pair of vertices becomes as many single vertices as fit, which doubles r (`Reach.double`).
* A cherry becomes as many pairs as fit, which gives more than 2 ^ (r / 2) (`Reach.power`).

This goes on in the same way. The branch `arrayTree cs` has two single vertices below its root, and
for each i a number of stars with i leaves, namely the control number i of the array. When the first
control that is not zero is lowered, `{10, x, …}` becomes x − 1 iterations of the array with lowered
controls, and the tree becomes as many copies of the tree for the lowered controls. The two extra
vertices pay for a cherry before each copy, whose power of two covers all the sizes. So working off
`arrayTree cs` takes a free budget of 2 W x to at least 2 W · `{10, x, cs}`, where W bounds the size
of the tree (`Reach.array`).

A path of four vertices has a larger rank than all the trees `arrayTree cs`. An opening of a few
trees leaves three such paths. The first provides a budget for one hundred tens, the second computes
the goobol from it, and the third trades for the tree of the goobolplex.
-/

namespace Googology.Code

open LinearArray.Order

/-- From the step at which r vertices could be added to the tree with branches g, the sequence can
be continued up to step e by trees of smaller rank. -/
def Reach (g : List Code) (r e : ℕ) : Prop :=
  BadRun size (fun s t => ∃ f, IsHom s t f) (fun t => t.rank e < (ofList g).rank e)
    (r + total g + 1) e

namespace Reach

variable {g : List Code} {a b : Code} {r r' e : ℕ}

/-- There is nothing to do up to a step that has been reached. -/
theorem of_le (h : e ≤ r + total g + 1) : Reach g r e :=
  ⟨fun _ => leaf, fun _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩

/-- With no branch left there is nothing to do. -/
theorem done (r : ℕ) : Reach [] r (r + 1) := of_le le_rfl

/-- A larger free budget means a later step. -/
theorem mono (run : Reach g r e) (h : r ≤ r') : Reach g r' e := by
  obtain ⟨T, member, bad⟩ := run
  exact ⟨T, fun i hi => member i (by omega), fun i j hi => bad i j (by omega)⟩

/-- Go on with any other tree of smaller rank that fits. -/
theorem replace {g' : List Code}
    (drop : (ofList g').size ≤ e → (ofList g').rank e < (ofList g).rank e)
    (fits : total g' ≤ r + total g) (left : r' + total g' ≤ r + total g + 1)
    (run : Reach g' r' e) : Reach g r e := by
  by_cases he : e ≤ r + total g + 1
  · exact of_le he
  have hs : (ofList g').size ≤ r + total g + 1 := by rw [size_ofList]; omega
  have below := drop (by omega)
  refine BadRun.cons (ofList g') hs below (fun T hT => hT.trans below)
    (fun T hT ⟨f, hf⟩ => (hf.rank_le (by omega)).not_gt hT) ?_
  obtain ⟨T, member, bad⟩ := run
  exact ⟨T, fun i hi => member i (by omega), fun i j hi => bad i j (by omega)⟩

/-- Trade the first branch for branches of smaller rank. -/
theorem trade {bs : List Code} (drop : ∀ b ∈ bs, Drop b a) (fits : total bs ≤ r + a.size)
    (left : r' + total bs ≤ r + a.size + 1) (run : Reach (bs ++ g) r' e) : Reach (a :: g) r e :=
  run.replace (Drop.ofList drop g e) (by rw [total_append, total_cons]; omega)
    (by rw [total_append, total_cons]; omega)

theorem drop_leaf (run : Reach g (r + 2) e) : Reach (leaf :: g) r e :=
  run.trade (bs := []) (by simp) (by simp) (by simp [size])

private theorem drop_leaves (n : ℕ) (run : Reach g (r + 2 * n) e) :
    Reach (List.replicate n leaf ++ g) r e := by
  induction n generalizing r with
  | zero => exact run
  | succ n ih => exact drop_leaf (ih (run.mono (by omega)))

end Reach

/-- The star with i leaves, which has rank i. -/
def star (i : ℕ) : Code := ofList (List.replicate i leaf)

theorem size_star (i : ℕ) : (star i).size = i + 1 := by
  simp [star, size_ofList, size]

theorem rank_star (N i : ℕ) : (star i).rank N = i := by
  simp [star, rank_ofList, rank]

theorem drop_star {i j : ℕ} (h : i < j) : Drop (star i) (star j) := fun N _ => by
  rwa [rank_star, rank_star]

namespace Reach

variable {g : List Code} {a b : Code} {r r' e : ℕ}

theorem double (run : Reach g (2 * (r + 2)) e) : Reach (star 1 :: g) r e := by
  refine trade (bs := List.replicate (r + 2) leaf) (r' := 0) (fun b hb => ?_) ?_ ?_
    (drop_leaves _ (run.mono (by omega)))
  · rw [List.eq_of_mem_replicate hb]
    exact drop_star Nat.zero_lt_one
  all_goals simp [size, size_star]

private theorem doubles (n : ℕ) (run : Reach g (2 ^ n * (r + 4) - 4) e) :
    Reach (List.replicate n (star 1) ++ g) r e := by
  induction n generalizing r with
  | zero => exact run.mono (by omega)
  | succ n ih =>
    refine double (ih (run.mono (le_of_eq ?_)))
    rw [pow_succ, mul_assoc, show 2 * (r + 4) = 2 * (r + 2) + 4 by ring]

theorem power (run : Reach g (2 ^ (r / 2 + 2)) e) : Reach (star 2 :: g) r e := by
  refine trade (bs := List.replicate (r / 2 + 1) (star 1)) (r' := 0) (fun b hb => ?_) ?_ ?_
    (doubles _ (run.mono ?_))
  · rw [List.eq_of_mem_replicate hb]
    exact drop_star Nat.one_lt_two
  · simp only [total_replicate, size_star]; omega
  · simp only [total_replicate, size_star]; omega
  · have := Nat.one_le_two_pow (n := r / 2)
    rw [pow_add, pow_add]
    omega

end Reach

/-! ### The tree of a linear array -/

/-- Stars for the controls cs, where the first control counts stars with i leaves. -/
def stars : ℕ → List ℕ → List Code
  | _, [] => []
  | i, c :: cs => List.replicate c (star i) ++ stars (i + 1) cs

theorem stars_append (i : ℕ) (cs ds : List ℕ) :
    stars i (cs ++ ds) = stars i cs ++ stars (i + cs.length) ds := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, stars, ih, List.append_assoc, List.length_cons]
    congr 3
    omega

theorem stars_zeros (i k : ℕ) : stars i (List.replicate k 0) = [] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => exact ih (i + 1)

theorem exists_star_of_mem {b : Code} {i : ℕ} {cs : List ℕ} (h : b ∈ stars i cs) :
    ∃ j < i + cs.length, b = star j := by
  induction cs generalizing i with
  | nil => simp [stars] at h
  | cons c cs ih =>
    obtain h | h := List.mem_append.mp h
    · exact ⟨i, by simp, List.eq_of_mem_replicate h⟩
    · obtain ⟨j, hj, rfl⟩ := ih h
      exact ⟨j, by rw [List.length_cons]; omega, rfl⟩

theorem total_stars_replicate_le (i l c : ℕ) :
    total (stars i (List.replicate l c)) ≤ l * (c * (i + l)) := by
  induction l generalizing i with
  | zero => simp [stars]
  | succ l ih =>
    simp only [List.replicate_succ, stars, total_append, total_replicate, size_star]
    have := ih (i + 1)
    rw [show i + (l + 1) = i + 1 + l by ring, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add this (Nat.mul_le_mul_left c (Nat.le_add_right _ l))

/-- The tree for the array with controls cs, each stored less one. -/
def arrayTree (cs : List ℕ) : Code := ofList (leaf :: leaf :: stars 0 cs)

theorem size_arrayTree (cs : List ℕ) : (arrayTree cs).size = total (stars 0 cs) + 3 := by
  simp only [arrayTree, size_ofList, total_cons, size]; omega

private theorem drop_first (l : List Code) : Drop (ofList l) (ofList (leaf :: l)) :=
  Drop.ofList (bs := []) (by simp) l

/-! ### Working off the tree of an array -/

theorem square_le_power {z : ℕ} (hz : 40 ≤ z) : 21 * z ^ 2 ≤ 2 ^ (z / 2 + 2) := by
  have key : ∀ u, 20 ≤ u → 21 * (2 * u + 1) ^ 2 ≤ 2 ^ (u + 2) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih => rw [show u + 1 + 2 = u + 2 + 1 by ring, pow_succ 2 (u + 2)]; nlinarith
  exact le_trans (by gcongr; omega) (key (z / 2) (by omega))

private theorem le_run (cs : List ℕ) {x : ℕ} (hx : 1 ≤ x) : x ≤ run 10 cs x := by
  induction x, hx using Nat.le_induction with
  | base => rw [run_one]; decide
  | succ x hx ih => exact ih.trans_lt (run_strict (by decide) hx (Nat.lt_succ_self x) cs)

namespace Reach

variable {g : List Code} {a b : Code} {r r' e W : ℕ}

/-- If working off b takes 2 W x to 2 W s(x), then n copies take it to the n-th iterate. -/
private theorem iterate {s : ℕ → ℕ} (grow : ∀ x, 10 ≤ x → 10 ≤ s x)
    (once : ∀ g x, 10 ≤ x → Reach g (2 * W * s x) e → Reach (b :: g) (2 * W * x) e)
    (n : ℕ) {x : ℕ} (hx : 10 ≤ x) (run : Reach g (2 * W * s^[n] x) e) :
    Reach (List.replicate n b ++ g) (2 * W * x) e := by
  induction n generalizing x with
  | zero => exact run
  | succ n ih => exact once _ x hx (ih (grow x hx) run)

/-- Trade a for a cherry and n copies of b. The cherry restores the budget. -/
private theorem iterate_of_drop {s : ℕ → ℕ} (hW : 8 ≤ W) (cherry : Drop (star 2) a)
    (drop : Drop b a) (size_b : b.size < W) (grow : ∀ x, 10 ≤ x → 10 ≤ s x)
    (once : ∀ g x, 10 ≤ x → Reach g (2 * W * s x) e → Reach (b :: g) (2 * W * x) e)
    {n : ℕ} (hn : 10 ≤ n + 1) (run : Reach g (2 * W * s^[n] 10) e) :
    Reach (a :: g) (2 * W * (n + 1)) e := by
  have copies : n * b.size ≤ n * W := Nat.mul_le_mul_left n size_b.le
  have large : 80 ≤ W * (n + 1) := Nat.mul_le_mul hW hn
  have power := square_le_power (z := W * (n + 1)) (by omega)
  have total_eq : total (star 2 :: List.replicate n b) = 3 + n * b.size := by
    simp [size_star]
  refine trade (bs := star 2 :: List.replicate n b) (r' := W * (n + 1)) ?_ ?_ ?_
    (Reach.power ((iterate grow once n le_rfl run).mono ?_))
  · simp only [List.mem_cons]
    rintro _ (rfl | h)
    · exact cherry
    · rwa [List.eq_of_mem_replicate h]
  · rw [total_eq]; nlinarith
  · rw [total_eq]; nlinarith
  · nlinarith

/-- Working off the tree of an array computes the array. -/
theorem array (cs : List ℕ) : ∀ {W x : ℕ} {g : List Code}, (arrayTree cs).size ≤ W → 8 ≤ W →
    10 ≤ x → Reach g (2 * W * run 10 cs x) e → Reach (arrayTree cs :: g) (2 * W * x) e := by
  induction cs using controls_induction with
  | zeros k =>
    intro W x g _ hW hx run
    rw [run_zeros] at run
    rw [arrayTree, stars_zeros]
    refine Reach.power (run.mono ?_)
    obtain ⟨V, rfl⟩ := Nat.exists_eq_add_of_le hW
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
    calc 2 * (8 + V) * 10 ^ (10 + y) ≤ 2 ^ (4 + V) * 2 ^ (4 * (10 + y)) := by
          refine Nat.mul_le_mul ?_ ?_
          · have := Nat.lt_two_pow_self (n := V)
            rw [pow_add]; omega
          · rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (4 + V + 4 * (10 + y)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]; nlinarith)
  | pivot k n rest ih =>
    intro W x g size hW hx run
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ x by omega)
    rw [run_pivot] at run
    cases k with
    | zero =>
      have drop : Drop (arrayTree (n :: rest)) (arrayTree ((n + 1) :: rest)) := drop_first _
      have size' : (arrayTree ((n + 1) :: rest)).size = (arrayTree (n :: rest)).size + 1 := by
        simp only [size_arrayTree, stars, List.replicate_succ, List.cons_append, total_cons,
          size_star]
        omega
      rw [List.replicate_zero, List.nil_append] at size ⊢
      refine iterate_of_drop hW (fun N _ => ?_) drop (by omega)
        (fun x hx => hx.trans (le_run _ (by omega)))
        (fun g x hx => ih [] rfl (by rw [List.nil_append]; omega) hW hx) hx run
      simp only [rank_star, arrayTree, rank_ofList, stars, List.replicate_succ, List.cons_append,
        List.map_cons, List.sum_cons, rank, pow_zero]
      omega
    | succ j =>
      -- One star with j + 1 leaves is traded for stars with fewer leaves.
      let kept := List.replicate n (star (j + 1)) ++ stars (j + 2) rest
      have form : stars 0 (List.replicate (j + 1) 0 ++ (n + 1) :: rest) = star (j + 1) :: kept := by
        rw [stars_append, stars_zeros, List.nil_append, List.length_replicate, Nat.zero_add]
        rfl
      rw [size_arrayTree, form, total_cons, size_star] at size
      rw [arrayTree, form]
      have pow_large {N : ℕ} (hN : 3 ≤ N) : 3 ≤ N ^ (j + 1) :=
        hN.trans (Nat.le_self_pow (by omega) N)
      have cherry : Drop (star 2) (ofList (leaf :: star (j + 1) :: kept)) := fun N hN => by
        have := pow_large hN
        simp only [rank_star, rank_ofList, List.map_cons, List.sum_cons]
        omega
      have grow (y : ℕ) (_ : 10 ≤ y) : 10 ≤ step 10 (j + 1) n rest y := le_run _ (by decide)
      refine iterate_of_drop hW (fun N hN => (cherry N hN).trans_le ?_) (drop_first _) ?_ grow
        (fun g y hy run => ?_) hx run
      · simp [rank_ofList, rank]
      · simp only [size_ofList, total_cons, size_star, Code.size]; omega
      have large : 80 ≤ W * y := Nat.mul_le_mul hW hy
      have le_large : W ≤ (W * y) ^ 2 := by nlinarith
      refine trade (bs := [star 2, ofList (star (j + 1) :: kept)]) (r' := W * y) ?_ ?_ ?_
        (Reach.power (Reach.mono ?_ (square_le_power (by omega))))
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        exacts [cherry, drop_first _]
      · simp only [size_ofList, total_cons, total_nil, size_star, Code.size]; nlinarith
      · simp only [size_ofList, total_cons, total_nil, size_star, Code.size]; nlinarith
      -- The new controls are filled in.
      let low := List.replicate j 9 ++ [y - 1]
      have form' : arrayTree (low ++ n :: rest) =
          ofList ((leaf :: leaf :: stars 0 low) ++ kept) := by
        have len : low.length = j + 1 := by simp [low]
        rw [arrayTree, stars_append, len, Nat.zero_add]
        rfl
      have size' : (arrayTree (low ++ n :: rest)).size ≤ (W * y) ^ 2 := by
        have nines := total_stars_replicate_le 0 j 9
        have last : (y - 1) * (j + 1) ≤ y * W := Nat.mul_le_mul (by omega) (by omega)
        have : j * (9 * (0 + j)) ≤ W * (9 * W) := Nat.mul_le_mul (by omega) (by omega)
        have : W * 10 ≤ W * y := Nat.mul_le_mul_left W hy
        rw [form', size_ofList]
        simp only [low, stars_append, stars, total_append, total_cons, total_replicate, total_nil,
          size_star, Code.size, List.length_replicate, Nat.zero_add]
        nlinarith
      refine trade (bs := [arrayTree (low ++ n :: rest)]) (r' := 2 * (W * y) ^ 2 * 10) ?_ ?_ ?_
        (ih low (by simp [low]) size' (by nlinarith) le_rfl (run.mono ?_))
      · simp only [List.mem_singleton]
        rintro _ rfl
        rw [form']
        refine Drop.ofList (fun b hb => ?_) _
        simp only [List.mem_cons] at hb
        obtain rfl | rfl | hb := hb
        · exact drop_star (Nat.succ_pos j)
        · exact drop_star (Nat.succ_pos j)
        · obtain ⟨i, hi, rfl⟩ := exists_star_of_mem hb
          exact drop_star (by simpa [low] using hi)
      · simp only [total_cons, total_nil]; omega
      · simp only [total_cons, total_nil]; omega
      · simp only [low, step, List.append_assoc, List.singleton_append]
        gcongr

end Reach

/-! ### The opening -/

/-- A path of four vertices with n leaves added at its root. Its rank corresponds to ω ^ ω + n. -/
def limit (n : ℕ) : Code := ofList (List.replicate n leaf ++ [ofList [star 1]])

private theorem size_limit (n : ℕ) : (limit n).size = n + 4 := by
  simp [limit, size_ofList, size_star, size]

private theorem drop_limit (n : ℕ) : Drop (limit n) (limit (n + 1)) := drop_first _

private theorem drop_star_path (i : ℕ) : Drop (star i) (ofList [star 1]) := fun N hN => by
  rw [size_star] at hN
  simpa [rank_star, rank_ofList] using Nat.lt_of_succ_le hN

private theorem drop_star_limit (i n : ℕ) : Drop (star i) (limit n) := fun N hN => by
  rw [size_star] at hN
  simp only [rank_star, limit, rank_ofList, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, pow_one, Nat.add_zero]
  have := Nat.le_self_pow (show N ≠ 0 by omega) N
  omega

private theorem drop_arrayTree (cs : List ℕ) : Drop (arrayTree cs) (limit 0) := by
  have h := Drop.ofList (a := ofList [star 1]) (bs := leaf :: leaf :: stars 0 cs)
    (fun b hb => ?_) []
  · rwa [List.append_nil] at h
  · simp only [List.mem_cons] at hb
    obtain rfl | rfl | hb := hb
    · exact drop_star_path 0
    · exact drop_star_path 0
    · obtain ⟨i, _, rfl⟩ := exists_star_of_mem hb
      exact drop_star_path i

private theorem size_nines (l : ℕ) : (arrayTree (List.replicate l 9)).size ≤ 9 * l ^ 2 + 3 := by
  have := total_stars_replicate_le 0 l 9
  rw [size_arrayTree]
  nlinarith

/-- With one path left and enough room, work off an array of any length l. -/
private theorem last_path {l r : ℕ} (hl : 1 ≤ l) (hr : 21 * (9 * l ^ 2 + 3) ≤ r) :
    Reach [limit 0] r (2 * (9 * l ^ 2 + 3) * run 10 (List.replicate l 9) 10 + 1) := by
  have size := size_nines l
  refine Reach.trade (bs := [arrayTree (List.replicate l 9)])
    (r' := 2 * (9 * l ^ 2 + 3) * 10) ?_ ?_ ?_ (Reach.array _ size (by nlinarith) le_rfl (.done _))
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact drop_arrayTree _
  all_goals simp only [total_cons, total_nil, size_limit]; omega

/-- With two paths left and enough room, the first one computes the length for the second. -/
private theorem two_paths {r : ℕ} (hr : 2100000 ≤ r) :
    let l := run 10 (List.replicate 98 9) 10
    Reach [limit 0, limit 0] r
      (2 * (9 * (l - 2) ^ 2 + 3) * run 10 (List.replicate (l - 2) 9) 10 + 1) := by
  intro l
  have hl : 10 ≤ l := le_run _ (by decide)
  have size : (arrayTree (List.replicate 98 9)).size ≤ 100000 := (size_nines 98).trans (by decide)
  refine Reach.trade (bs := [arrayTree (List.replicate 98 9), star 2]) (r' := 2 * 100000 * 10)
    ?_ ?_ ?_ (Reach.array _ size (by decide) le_rfl
      (Reach.power ((last_path (by omega) le_rfl).mono ?_)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exacts [drop_arrayTree _, drop_star_limit 2 0]
  · simp only [total_cons, total_nil, size_limit, size_star]; omega
  · simp only [total_cons, total_nil, size_limit, size_star]; omega
  · refine le_trans ?_ (square_le_power (z := 2 * 100000 * l) (by omega))
    have : (l - 2) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left (Nat.sub_le l 2) 2
    nlinarith

/-- Starting with eight vertices, unlabelled trees outlast the array of goobol tens. -/
theorem exists_long_run : ∃ e,
    run 10 (List.replicate (run 10 (List.replicate 98 9) 10 - 2) 9) 10 + 11 ≤ e ∧
      BadRun size (fun s t => ∃ f, IsHom s t f) (fun _ => True) 8 e := by
  have paths := two_paths (r := 2 ^ (100 / 2 + 2)) (by decide)
  have large : 10 ≤ run 10 (List.replicate (run 10 (List.replicate 98 9) 10 - 2) 9) 10 :=
    le_run _ (by decide)
  refine ⟨_, ?_, BadRun.mono (fun _ _ => True.intro) (?_ : Reach [limit 3] 0
    (2 * (9 * (run 10 (List.replicate 98 9) 10 - 2) ^ 2 + 3) *
      run 10 (List.replicate (run 10 (List.replicate 98 9) 10 - 2) 9) 10 + 1))⟩
  · nlinarith
  refine Reach.trade (bs := [leaf, limit 2]) (r' := 1) ?_ (by decide) (by decide)
    (Reach.drop_leaf ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exacts [drop_star_limit 0 3, drop_limit 2]
  refine Reach.trade (bs := [star 1, star 1, limit 1]) (r' := 1) ?_ (by decide) (by decide)
    (Reach.double (Reach.double ?_))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    exacts [drop_star_limit 1 2, drop_star_limit 1 2, drop_limit 1]
  refine Reach.trade (bs := [star 2, star 2, limit 0, limit 0, limit 0]) (r' := 4) ?_ (by decide)
    (by decide) (Reach.power (Reach.power ?_))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    exacts [drop_star_limit 2 1, drop_star_limit 2 1, drop_limit 0, drop_limit 0, drop_limit 0]
  refine Reach.trade (bs := [star 2]) (r' := 100) ?_ (by decide) (by decide) (Reach.power paths)
  simp only [List.mem_singleton]
  rintro _ rfl
  exact drop_star_limit 2 0

end Googology.Code
