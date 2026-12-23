import Googology.Notation.Goodstein
import Googology.Notation.TreeDescent
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Goodstein sequences as descents of trees

Write a number in hereditary base b and draw it as a tree: the digit d in front of b ^ k gives d
branches, each of them the tree of k. In this picture a change of base does nothing to the tree. In
any base N that is large enough, the value of the tree of n is the number `rebase b N n`, and this
grows strictly with n (`rebase_strictMono`). So the subtraction of one in each Goodstein step lowers
the rank of the tree.

The next tree must also fit the size budget. For this every branch gets four extra leaves, which
multiplies the rank by N ^ 4. Below that there is room for one more branch, a star with three
leaves, which can be renewed at every step. Working it off turns the budget into a tower of
exponentials (`reach_tower`). The term of the Goodstein sequence of n at base c stays below a tower
of n copies of c (`term_lt_tower`), and the tree of a number m has at most m vertices besides the
root. So the budget is large enough at every step, and the sequence of trees is longer than the
Goodstein sequence.
-/

namespace Googology.Goodstein

open Code

theorem rebase_zero (b c : ℕ) (hb : 2 ≤ b) : rebase b c 0 hb = 0 := by
  rw [rebase]; rfl

/-- The leading digit and its place can be read off. -/
private theorem read_digits {b k d r : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hd' : d < b) (hr : r < b ^ k) :
    d * b ^ k + r ≠ 0 ∧ Nat.log b (d * b ^ k + r) = k ∧ (d * b ^ k + r) / b ^ k = d ∧
      (d * b ^ k + r) % b ^ k = r := by
  have pos : 0 < b ^ k := Nat.pow_pos (by omega)
  have lower : b ^ k ≤ d * b ^ k := Nat.le_mul_of_pos_left _ hd
  refine ⟨by omega, Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_, ?_, ?_⟩
  · calc d * b ^ k + r < (d + 1) * b ^ k := by rw [Nat.succ_mul]; omega
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ hd'
      _ = b ^ (k + 1) := (Nat.pow_succ' ..).symm
  · rw [Nat.mul_comm d, Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- The base change in terms of the leading digit. -/
theorem rebase_digits {b c k d r : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hd' : d < b) (hr : r < b ^ k) :
    rebase b c (d * b ^ k + r) hb = d * c ^ rebase b c k hb + rebase b c r hb := by
  obtain ⟨ne, log, div, mod⟩ := read_digits hb hd hd' hr
  rw [rebase, dite_eq_right ne]
  simp only [log, div, mod]

/-- To prove something for all numbers in base b, prove it for zero and for a leading digit d in
front of b ^ k with a remainder r, assuming it for k and r. -/
theorem digits_induction {b : ℕ} (hb : 2 ≤ b) {P : ℕ → Prop} (zero : P 0)
    (step : ∀ d k r, 1 ≤ d → d < b → r < b ^ k → P k → P r → P (d * b ^ k + r)) (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact zero
    have pos : 0 < b ^ Nat.log b n := Nat.pow_pos (by omega)
    have le := Nat.pow_log_le_self b hn.ne'
    have hr := Nat.mod_lt n pos
    have h := step (n / b ^ Nat.log b n) (Nat.log b n) (n % b ^ Nat.log b n)
      (Nat.div_pos le pos)
      (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact Nat.lt_pow_succ_log_self (by omega) n))
      hr (ih _ (Nat.log_lt_self b hn.ne')) (ih _ (hr.trans_le le))
    rwa [Nat.div_add_mod'] at h

section

variable {b c : ℕ} (hb : 2 ≤ b)

/-- A remainder below b ^ k stays below the new power, if the base change is monotone up to k. -/
private theorem rebase_lt_pow_of (hc : b ≤ c) (m : ℕ) : ∀ k,
    (∀ i j, i < j → j ≤ k → rebase b c i hb < rebase b c j hb) → m < b ^ k →
    rebase b c m hb < c ^ rebase b c k hb := by
  induction m using digits_induction hb with
  | zero => intro k _ _; rw [rebase_zero]; exact Nat.pow_pos (by omega)
  | step d j r hd hd' hr _ ihr =>
    intro k mono hm
    have hjk : j < k := (Nat.pow_lt_pow_iff_right (by omega)).mp
      (((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ r)).trans_lt hm)
    have rest := ihr j (fun i i' hi hi' => mono i i' hi (hi'.trans hjk.le)) hr
    rw [rebase_digits hb hd hd' hr]
    calc _ < (d + 1) * c ^ rebase b c j hb := by rw [Nat.succ_mul]; omega
      _ ≤ c * c ^ rebase b c j hb := Nat.mul_le_mul_right _ (by omega)
      _ = c ^ (rebase b c j hb + 1) := (Nat.pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (mono j k hjk le_rfl)

/-- A change to a larger base preserves the order. -/
theorem rebase_strictMono (hc : b ≤ c) : StrictMono fun n => rebase b c n hb := by
  suffices h : ∀ n, ∀ i j, i < j → j ≤ n → rebase b c i hb < rebase b c j hb from
    fun i j hij => h j i j hij le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hij hjn
    obtain hjn | rfl := hjn.lt_or_eq
    · exact ih j hjn i j hij le_rfl
    revert hij ih
    induction j using digits_induction hb with
    | zero => omega
    | step d k r hd hd' hr _ _ =>
      intro hij ih
      have pos : 0 < c ^ rebase b c k hb := Nat.pow_pos (by omega)
      have lower : b ^ k ≤ d * b ^ k := Nat.le_mul_of_pos_left _ hd
      have mono := ih k ((Nat.lt_pow_self (by omega)).trans_le (lower.trans (Nat.le_add_right _ r)))
      have small {s : ℕ} (hs : s < b ^ k) := rebase_lt_pow_of hb hc s k mono hs
      rw [rebase_digits hb hd hd' hr]
      by_cases hi : i < b ^ k
      · have := small hi
        have := Nat.le_mul_of_pos_left (c ^ rebase b c k hb) hd
        omega
      have he : i / b ^ k ≤ d := by
        have := Nat.div_le_div_right (c := b ^ k) hij.le
        rwa [Nat.mul_comm d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr] at this
      have hs := Nat.mod_lt i (show 0 < b ^ k by omega)
      have split := Nat.div_add_mod' i (b ^ k)
      have he' : 1 ≤ i / b ^ k := Nat.div_pos (by omega) (by omega)
      generalize i / b ^ k = e at he split he'
      generalize i % b ^ k = s at hs split
      subst split
      rw [rebase_digits hb he' (by omega) hs]
      obtain he | rfl := he.lt_or_eq
      · have := small hs
        have := Nat.mul_le_mul_right (c ^ rebase b c k hb) he
        rw [Nat.succ_mul] at this
        omega
      · exact Nat.add_lt_add_left (ih r (by omega) s r (by omega) le_rfl) _

theorem rebase_lt_pow (hc : b ≤ c) {m k : ℕ} (h : m < b ^ k) :
    rebase b c m hb < c ^ rebase b c k hb :=
  rebase_lt_pow_of hb hc m k (fun _ _ hij _ => rebase_strictMono hb hc hij) h

/-- Two changes of base amount to one. -/
theorem rebase_rebase (hc : b ≤ c) (N n : ℕ) :
    rebase c N (rebase b c n hb) (hb.trans hc) = rebase b N n hb := by
  induction n using digits_induction hb with
  | zero => simp only [rebase_zero]
  | step d k r hd hd' hr ihk ihr =>
    rw [rebase_digits hb hd hd' hr, rebase_digits hb hd hd' hr,
      rebase_digits _ hd (hd'.trans_le hc) (rebase_lt_pow hb hc hr), ihk, ihr]

/-! ### Towers bound the terms -/

/-- A tower of n copies of c. -/
def tower (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => c ^ tower c n

theorem rebase_tower (n : ℕ) : rebase b c (tower b n) hb = tower c n := by
  have power (k : ℕ) : rebase b c (b ^ k) hb = c ^ rebase b c k hb := by
    have := rebase_digits (c := c) (k := k) (r := 0) hb le_rfl (by omega) (Nat.pow_pos (by omega))
    simpa [rebase_zero] using this
  induction n with
  | zero => have := power 0; rwa [rebase_zero, pow_zero] at this
  | succ n ih => rw [tower, power, ih, tower]

theorem add_le_tower (hc : 2 ≤ c) (n : ℕ) : c + n ≤ tower c (n + 1) := by
  induction n with
  | zero => simp [tower]
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (Nat.lt_pow_self (by omega)))

theorem term_lt_tower (n t : ℕ) : term n t < tower (t + 2) n := by
  induction t with
  | zero =>
    cases n with
    | zero => decide
    | succ n => have := add_le_tower (c := 2) le_rfl n; change n + 1 < tower 2 (n + 1); omega
  | succ t ih =>
    have := rebase_strictMono (b := t + 2) (c := t + 3) (by omega) (by omega) ih
    dsimp only at this
    rw [rebase_tower] at this
    exact (Nat.sub_le _ _).trans_lt this

/-! ### The tree of a number -/

/-- The branches of the tree of n in hereditary base b. -/
def branches (b n : ℕ) (hb : 2 ≤ b) : List Code :=
  if _hn : n = 0 then [] else
    let k := Nat.log b n
    List.replicate (n / b ^ k) (ofList (branches b k hb)) ++ branches b (n % b ^ k) hb
termination_by n
decreasing_by
  · exact Nat.log_lt_self _ _hn
  · exact (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_log_le_self _ _hn)

theorem branches_zero : branches b 0 hb = [] := by
  rw [branches]; rfl

theorem branches_digits {k d r : ℕ} (hd : 1 ≤ d) (hd' : d < b) (hr : r < b ^ k) :
    branches b (d * b ^ k + r) hb =
      List.replicate d (ofList (branches b k hb)) ++ branches b r hb := by
  obtain ⟨ne, log, div, mod⟩ := read_digits hb hd hd' hr
  rw [branches, dite_eq_right ne]
  simp only [log, div, mod]

/-- In base N the value of the tree of n is n with its base changed to N. -/
theorem rank_branches (N n : ℕ) : (ofList (branches b n hb)).rank N = rebase b N n hb := by
  induction n using digits_induction hb with
  | zero => rw [branches_zero, rebase_zero]; rfl
  | step d k r hd hd' hr ihk ihr =>
    rw [rank_ofList] at ihr ⊢
    rw [branches_digits hb hd hd' hr, rebase_digits hb hd hd' hr, List.map_append, List.sum_append,
      ihr, List.map_replicate, List.sum_replicate, ihk, Nat.nsmul_eq_mul]

/-- The tree of n has at most n vertices besides the root. -/
theorem total_branches_le (n : ℕ) : total (branches b n hb) ≤ n := by
  induction n using digits_induction hb with
  | zero => rw [branches_zero]; exact le_rfl
  | step d k r hd hd' hr ihk ihr =>
    rw [branches_digits hb hd hd' hr, total_append, total_replicate, size_ofList]
    have : total (branches b k hb) + 1 ≤ b ^ k := ihk.trans_lt (Nat.lt_pow_self (by omega))
    exact Nat.add_le_add (Nat.mul_le_mul_left d this) ihr

/-- Four more leaves at the root. -/
def raise (a : Code) : Code := cons leaf (cons leaf (cons leaf (cons leaf a)))

/-- Every branch of the tree of n gets four more leaves. -/
def raised (b n : ℕ) (hb : 2 ≤ b) : List Code := (branches b n hb).map raise

theorem rank_raised (N n : ℕ) :
    (ofList (raised b n hb)).rank N = N ^ 4 * rebase b N n hb := by
  rw [← rank_branches, rank_ofList, rank_ofList, raised, ← List.sum_map_mul_left, List.map_map]
  congr 2
  funext a
  simp only [Function.comp, raise, rank, pow_zero, ← pow_add]
  congr 1
  omega

theorem total_raised (n : ℕ) :
    total (raised b n hb) = total (branches b n hb) + 4 * (branches b n hb).length := by
  rw [raised]
  induction branches b n hb with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, total_cons, ih, List.length_cons, raise, size]; omega

theorem total_raised_le (n : ℕ) : total (raised b n hb) ≤ 5 * n := by
  have := total_branches_le hb n
  have := length_le_total (branches b n hb)
  rw [total_raised]
  omega

/-- In base two the tree of a number with m digits has at most m (m + 4) vertices besides the
root, even with the additional leaves. -/
theorem total_raised_two_le (n : ℕ) : ∀ m, n < 2 ^ m → total (raised 2 n le_rfl) ≤ m * (m + 4) := by
  induction n using digits_induction (b := 2) le_rfl with
  | zero => intro m _; rw [raised, branches_zero]; exact Nat.zero_le _
  | step d k r hd hd' hr _ ihr =>
    intro m hm
    obtain rfl : d = 1 := by omega
    have hkm : k < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have rest := ihr k hr
    have exponent := total_branches_le (b := 2) le_rfl k
    rw [total_raised] at rest ⊢
    rw [branches_digits le_rfl le_rfl hd' hr, total_append, total_replicate, size_ofList,
      List.length_append, List.length_replicate]
    calc _ ≤ k + 5 + k * (k + 4) := by omega
      _ ≤ (k + 1) * (k + 1 + 4) := by nlinarith
      _ ≤ m * (m + 4) := by gcongr <;> omega

end

/-! ### The budget -/

/-- One cherry adds a level to a tower. -/
private theorem reach_towers {c : ℕ} (hc : 2 ≤ c) {g : List Code} {e : ℕ} (m : ℕ) :
    ∀ i, Reach g (4 * c * tower c (i + m)) e →
      Reach (List.replicate m (Code.star 2) ++ g) (4 * c * tower c i) e := by
  induction m with
  | zero => exact fun _ run => run
  | succ m ih =>
    intro i run
    refine Reach.power ((ih (i + 1) (run.mono (by rw [Nat.add_right_comm, Nat.add_assoc]))).mono ?_)
    have pos : 1 ≤ tower c i := by
      cases i
      exacts [le_rfl, Nat.pow_pos (by omega)]
    rw [tower]
    generalize tower c i = x at pos ⊢
    rw [mul_assoc, mul_assoc 4 c x, show 4 * (c * x) / 2 = 2 * (c * x) by omega]
    have h₁ : c * c ^ x ≤ (2 ^ c) ^ (x + 1) := by
      rw [← Nat.pow_succ']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    rw [← pow_mul] at h₁
    have h₂ : 2 ^ (c * (x + 1)) ≤ 2 ^ (2 * (c * x)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    rw [pow_add]
    omega

/-- A star with three leaves turns the budget into a tower. -/
theorem reach_tower {c : ℕ} (hc : 2 ≤ c) {g : List Code} {m r e : ℕ} (hr : 3 * m + 4 * c ≤ r + 4)
    (run : Reach g (4 * c * tower c m) e) : Reach (Code.star 3 :: g) r e := by
  refine Reach.trade (bs := List.replicate m (Code.star 2)) (r' := 4 * c) (fun b hb => ?_) ?_ ?_ ?_
  · rw [List.eq_of_mem_replicate hb]
    exact drop_star (by decide)
  · rw [total_replicate, size_star, size_star]; omega
  · rw [total_replicate, size_star, size_star]; omega
  · have h := reach_towers hc m 0 (by rwa [Nat.zero_add])
    rwa [tower, Nat.mul_one] at h

/-! ### The sequence of trees -/

/-- One Goodstein step lowers the rank, and leaves room for a star with three leaves. -/
private theorem rank_step {n t N : ℕ} (hN : t + 3 ≤ N) (h : term n t ≠ 0) :
    (ofList (Code.star 3 :: raised (t + 3) (term n (t + 1)) (by omega))).rank N <
      (ofList (raised (t + 2) (term n t) (by omega))).rank N := by
  have less : term n (t + 1) < rebase (t + 2) (t + 3) (term n t) (by omega) := by
    have := rebase_strictMono (b := t + 2) (c := t + 3) (by omega) (by omega)
      (Nat.pos_of_ne_zero h)
    exact Nat.sub_lt (Nat.zero_lt_of_lt this) Nat.one_pos
  have less' := rebase_strictMono (b := t + 3) (c := N) (by omega) hN less
  dsimp only at less'
  rw [rebase_rebase _ (by omega)] at less'
  change N ^ (Code.star 3).rank N + (ofList (raised _ _ _)).rank N < _
  rw [rank_star, rank_raised, rank_raised]
  calc _ < N ^ 4 + N ^ 4 * rebase (t + 3) N (term n (t + 1)) (by omega) :=
        Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) (by decide)) _
    _ = N ^ 4 * (rebase (t + 3) N (term n (t + 1)) (by omega) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ less'

/-- As long as the Goodstein sequence is not at zero, every step can be followed by trees. -/
private theorem reach_terms {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : ∀ {t r : ℕ},
    (∀ s, s < t + j → term n s ≠ 0) → 3 * n + 4 * t + 12 ≤ r →
    Reach (Code.star 3 :: raised (t + 2) (term n t) (by omega)) r (3 * n + 4 * (t + j) + 13) := by
  induction j with
  | zero => exact fun _ hr => .of_le (by omega)
  | succ j ih =>
    intro t r nonzero hr
    refine reach_tower (c := t + 3) (m := n) (by omega) (by omega) ?_
    have bound : term n (t + 1) < tower (t + 3) n := term_lt_tower n (t + 1)
    have size := total_raised_le (b := t + 3) (by omega) (term n (t + 1))
    have large : t + 3 + n ≤ tower (t + 3) n + 1 := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      have := add_le_tower (c := t + 3) (by omega) i
      omega
    have twelve : 12 * tower (t + 3) n ≤ 4 * (t + 3) * tower (t + 3) n :=
      Nat.mul_le_mul_right _ (by omega)
    generalize 4 * (t + 3) * tower (t + 3) n = R at twelve ⊢
    generalize tower (t + 3) n = x at *
    have run := ih (t := t + 1) (r := 3 * n + 4 * (t + 1) + 12)
      (fun s hs => nonzero s (by omega)) le_rfl
    rw [show t + 1 + j = t + (j + 1) by omega] at run
    exact run.replace (fun _ => rank_step (by omega) (nonzero t (by omega)))
      (by rw [total_cons, size_star]; omega) (by rw [total_cons, size_star]; omega)

/-- With n + 1 vertices at the start, n at least 256, there is a sequence of trees longer than any
part of the Goodstein sequence of n before zero. -/
theorem exists_run {n T : ℕ} (hn : 256 ≤ n) (nonzero : ∀ s < T, term n s ≠ 0) : ∃ e, T + n + 2 ≤ e ∧
    BadRun size (fun s t => ∃ f, IsHom s t f) (fun _ => True) (n + 1) e := by
  have digits := total_raised_two_le n (Nat.log 2 n + 1) (Nat.lt_pow_succ_log_self (by decide) n)
  have log : 8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have power := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have small : ∀ k, 8 ≤ k → 2 * (7 + (k + 1) * (k + 1 + 4)) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; nlinarith
  have half := (small _ log).trans power
  have total_eq : total (Code.star 2 :: Code.star 3 :: raised 2 n le_rfl) =
      7 + total (raised 2 n le_rfl) := by
    simp only [total_cons, size_star]; omega
  have start : Reach (Code.star 2 :: Code.star 3 :: raised 2 n le_rfl)
      (n - (7 + total (raised 2 n le_rfl))) (3 * n + 4 * (0 + T) + 13) := by
    refine Reach.power ((reach_terms (by omega) T (t := 0) (fun s hs => nonzero s (by omega))
      le_rfl).mono (le_trans ?_ (square_le_power (by omega))))
    have : n ≤ 2 * (n - (7 + total (raised 2 n le_rfl))) := by omega
    nlinarith
  rw [Reach, total_eq, Nat.sub_add_cancel (by omega)] at start
  exact ⟨_, by omega, start.mono fun _ _ => True.intro⟩

end Googology.Goodstein
