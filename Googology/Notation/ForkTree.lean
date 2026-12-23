import Googology.Notation.BadRun
import Googology.Notation.LabelledTree
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Tactic.SplitIfs

/-!
# Trees with two legs

A fork consists of a stem, a branch vertex below it, and two paths, the legs, hanging from the
branch vertex. An embedding of forks takes the branch vertex to the branch vertex, because that is
the only meet of two incomparable vertices. So it can shorten neither the stem nor the longer leg
nor the shorter leg. Consequently a sequence of forks in which (stem, shorter leg, longer leg)
decreases lexicographically has no embedding of an earlier tree in a later one.

Mark Giroux, A Lower Bound for Kruskal's Weak Tree Function, uses this freedom greedily. Whenever
both legs have the same length, shorten one of them and extend the other as far as the size budget
allows, then shorten the extended leg one vertex at a time. Each round about doubles the step number.
https://arxiv.org/abs/2601.19658
-/

namespace Googology
namespace ForkTree

/-- Vertices 0, …, s − 1 form the stem and s is the branch vertex. The left leg is s + 1, …, s + a
and the right leg consists of the b vertices after it. Both legs are numbered downwards. -/
def fork (s a b : ℕ) : LabelledTree 1 where
  size := s + 1 + a + b
  inhabited := by omega
  ancestry :=
    { le := fun x y => x.val ≤ y.val ∧ (x.val ≤ s ∨ y.val ≤ s + a ∨ s + a < x.val)
      lt := fun x y => x.val < y.val ∧ (x.val ≤ s ∨ y.val ≤ s + a ∨ s + a < x.val)
      lt_iff_le_not_ge := fun x y => by omega
      le_refl := fun x => by omega
      le_trans := fun x y z => by omega
      le_antisymm := fun x y => by omega
      inf := fun x y => ⟨if min x.val y.val ≤ s ∨ max x.val y.val ≤ s + a ∨ s + a < min x.val y.val
        then min x.val y.val else s, by have := x.isLt; split_ifs <;> omega⟩
      inf_le_left := fun x y => by dsimp only; split_ifs <;> omega
      inf_le_right := fun x y => by dsimp only; split_ifs <;> omega
      le_inf := fun x y z => by dsimp only; split_ifs <;> omega }
  ancestors_linear := fun x y z hx hy => by
    change x.val ≤ z.val ∧ _ at hx
    change y.val ≤ z.val ∧ _ at hy
    change (x.val ≤ y.val ∧ _) ∨ (y.val ≤ x.val ∧ _)
    omega
  label := fun _ => 0

theorem fork_inf_val (s a b : ℕ) (x y : Fin (fork s a b).size) :
    ((fork s a b).ancestry.inf x y).val =
      if min x.val y.val ≤ s ∨ max x.val y.val ≤ s + a ∨ s + a < min x.val y.val
        then min x.val y.val else s := rfl

/-- A strictly increasing sequence of natural numbers grows by at least one at each step. -/
private theorem grow {f : ℕ → ℕ} {p n : ℕ} (h : ∀ i < n, f (p + i) < f (p + i + 1)) :
    f p + n ≤ f (p + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have : f (p + n) < f (p + (n + 1)) := h n (by omega)
    omega

/-- An embedding of forks increases the stem, the shorter leg and the longer leg weakly. -/
theorem fork_embeds {s a b s' a' b' : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) (hab' : b' ≤ a')
    (h : (fork s a b).Embeds (fork s' a' b')) : s ≤ s' ∧ b ≤ b' ∧ a ≤ a' := by
  obtain ⟨f, _, meets⟩ := h
  let g (i : ℕ) : ℕ := if h : i < s + 1 + a + b then (f ⟨i, h⟩).val else 0
  have meet {i j : ℕ} (hi : i < s + 1 + a + b) (hj : j < s + 1 + a + b) :
      g (if min i j ≤ s ∨ max i j ≤ s + a ∨ s + a < min i j then min i j else s) =
        if min (g i) (g j) ≤ s' ∨ max (g i) (g j) ≤ s' + a' ∨ s' + a' < min (g i) (g j)
          then min (g i) (g j) else s' := by
    have hm := congrArg Fin.val (meets ⟨i, hi⟩ ⟨j, hj⟩)
    rw [fork_inf_val] at hm
    have lt : (if min i j ≤ s ∨ max i j ≤ s + a ∨ s + a < min i j then min i j else s) <
        s + 1 + a + b := by split_ifs <;> omega
    simp only [g, dite_eq_left hi, dite_eq_left hj, dite_eq_left lt]
    exact hm
  have inj {i j : ℕ} (hi : i < s + 1 + a + b) (hj : j < s + 1 + a + b) (hij : i ≠ j) :
      g i ≠ g j := by
    simp only [g, dite_eq_left hi, dite_eq_left hj]
    exact fun he => hij (Fin.mk.inj (f.injective (Fin.ext he)))
  have range {i : ℕ} (hi : i < s + 1 + a + b) : g i < s' + 1 + a' + b' := by
    simp only [g, dite_eq_left hi]
    exact (f ⟨i, hi⟩).isLt
  -- Comparable vertices keep their order, and a pair on one leg ends up on one leg.
  have step {i j : ℕ} (hij : i < j) (hj : j < s + 1 + a + b)
      (leg : i ≤ s ∨ j ≤ s + a ∨ s + a < i) :
      g i < g j ∧ (g i ≤ s' ∨ g j ≤ s' + a' ∨ s' + a' < g i) := by
    have hm := meet (hij.trans hj) hj
    have hne := inj (hij.trans hj) hj hij.ne
    rw [ite_eq_left (by omega), min_eq_left hij.le] at hm
    split_ifs at hm <;> omega
  -- The branch vertex goes to the branch vertex and the two legs to different legs.
  have branch {i j : ℕ} (hi : s < i) (hi' : i ≤ s + a) (hj : s + a < j)
      (hj' : j < s + 1 + a + b) : g s = s' ∧ s' < min (g i) (g j) ∧
        min (g i) (g j) ≤ s' + a' ∧ s' + a' < max (g i) (g j) := by
    have hm := meet (i := i) (j := j) (by omega) hj'
    have hi := inj (i := s) (j := i) (by omega) (by omega) (by omega)
    have hj := inj (i := s) (j := j) (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hm
    split_ifs at hm <;> omega
  have hbr := branch (i := s + 1) (j := s + 1 + a) (by omega) (by omega) (by omega) (by omega)
  have hbr₁ := branch (i := s + a) (j := s + 1 + a) (by omega) (by omega) (by omega) (by omega)
  have hbr₂ := branch (i := s + 1) (j := s + a + b) (by omega) (by omega) (by omega) (by omega)
  have stem := grow (f := g) (p := 0) (n := s) fun i hi =>
    (step (by omega) (by omega) (by omega)).1
  have left := grow (f := g) (p := s + 1) (n := a - 1) fun i hi =>
    (step (by omega) (by omega) (by omega)).1
  have right := grow (f := g) (p := s + 1 + a) (n := b - 1) fun i hi =>
    (step (by omega) (by omega) (by omega)).1
  rw [Nat.zero_add] at stem
  rw [show s + 1 + (a - 1) = s + a by omega] at left
  rw [show s + 1 + a + (b - 1) = s + a + b by omega] at right
  have := range (i := s + a) (by omega)
  have := range (i := s + a + b) (by omega)
  omega

/-- Three vertices none of which is an ancestor of another. -/
def IsWide (T : LabelledTree 1) : Prop :=
  ∃ v : Fin 3 → Fin T.size, ∀ i j, i ≠ j → T.ancestry.inf (v i) (v j) ≠ v i

theorem IsWide.of_embeds {S T : LabelledTree 1} (hS : IsWide S) (h : S.Embeds T) : IsWide T := by
  obtain ⟨v, hv⟩ := hS
  obtain ⟨f, _, meets⟩ := h
  exact ⟨fun i => f (v i), fun i j hij he => hv i j hij (f.injective ((meets _ _).trans he))⟩

/-- Incomparable vertices of a fork lie on different legs. -/
theorem fork_incomparable {s a b : ℕ} {x y : Fin (fork s a b).size}
    (hx : (fork s a b).ancestry.inf x y ≠ x) (hy : (fork s a b).ancestry.inf y x ≠ y) :
    x.val ≤ s + a ↔ s + a < y.val := by
  have hx := mt Fin.ext hx
  have hy := mt Fin.ext hy
  rw [fork_inf_val] at hx hy
  split_ifs at hx hy <;> omega

theorem not_isWide_fork (s a b : ℕ) : ¬ IsWide (fork s a b) := by
  rintro ⟨v, hv⟩
  have legs {i j : Fin 3} (hij : i ≠ j) := fork_incomparable (hv i j hij) (hv j i hij.symm)
  have h₀₁ := legs (show (0 : Fin 3) ≠ 1 by decide)
  have h₀₂ := legs (show (0 : Fin 3) ≠ 2 by decide)
  have h₁₂ := legs (show (1 : Fin 3) ≠ 2 by decide)
  omega

/-- In a path one of any two vertices is their meet. -/
theorem chain_inf (n : ℕ) (x y : Fin (LabelledTree.chain n (0 : Fin 1)).size) :
    (LabelledTree.chain n (0 : Fin 1)).ancestry.inf x y = x ∨
      (LabelledTree.chain n (0 : Fin 1)).ancestry.inf x y = y :=
  min_choice (α := Fin (n + 1)) x y

theorem not_isWide_chain (n : ℕ) : ¬ IsWide (.chain n 0) := by
  rintro ⟨v, hv⟩
  rcases chain_inf n (v 0) (v 1) with h | h
  · exact hv 0 1 (by decide) h
  · exact hv 1 0 (by decide) ((@inf_comm _ (LabelledTree.chain n (0 : Fin 1)).ancestry _ _).trans h)

theorem fork_not_embeds_chain {s a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ¬ (fork s a b).Embeds (.chain n 0) := by
  rintro ⟨f, _, meets⟩
  let u : Fin (fork s a b).size := ⟨s + 1, show _ < s + 1 + a + b by omega⟩
  let v : Fin (fork s a b).size := ⟨s + 1 + a, show _ < s + 1 + a + b by omega⟩
  have val : ((fork s a b).ancestry.inf u v).val = s := by
    rw [fork_inf_val]
    simp only [u, v]
    split_ifs <;> omega
  rcases chain_inf n (f u) (f v) with h | h
  · have := congrArg Fin.val (f.injective ((meets u v).trans h))
    simp only [val, u] at this
    omega
  · have := congrArg Fin.val (f.injective ((meets u v).trans h))
    simp only [val, v] at this
    omega

/-- What may follow a fork with stem s, shorter leg b and longer leg a in the sequence: a path, or a
fork for which (stem, shorter leg, longer leg) is lexicographically smaller. -/
inductive After (s b a : ℕ) : LabelledTree 1 → Prop
  | chain (n : ℕ) : After s b a (.chain n 0)
  | fork {s' b' a' : ℕ} (legs : 1 ≤ b' ∧ b' ≤ a')
      (less : s' < s ∨ s' = s ∧ (b' < b ∨ b' = b ∧ a' < a)) : After s b a (fork s' a' b')

theorem After.not_embeds {s b a : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) {T : LabelledTree 1}
    (h : After s b a T) : ¬ (ForkTree.fork s a b).Embeds T := by
  cases h with
  | chain n => exact fork_not_embeds_chain (by omega) hb n
  | fork legs less =>
    intro emb
    have := fork_embeds hb hab legs.2 emb
    omega

theorem After.not_isWide {s b a : ℕ} {T : LabelledTree 1} (h : After s b a T) : ¬ IsWide T := by
  cases h with
  | chain n => exact not_isWide_chain n
  | fork => exact not_isWide_fork _ _ _

theorem After.mono {s b a s₁ b₁ a₁ : ℕ} (h : s < s₁ ∨ s = s₁ ∧ (b < b₁ ∨ b = b₁ ∧ a ≤ a₁))
    {T : LabelledTree 1} (hT : After s b a T) : After s₁ b₁ a₁ T := by
  cases hT with
  | chain n => exact .chain n
  | fork legs less => exact .fork legs (by omega)

/-- A run of unlabelled trees filling the steps k, …, e − 1. -/
abbrev Run (X : LabelledTree 1 → Prop) (k e : ℕ) : Prop :=
  BadRun LabelledTree.size LabelledTree.Embeds X k e

variable {s a b k e : ℕ}

/-- Put a fork in front of the trees that may follow it. -/
theorem Run.fork (hb : 1 ≤ b) (hab : b ≤ a) (hk : s + 1 + a + b ≤ k)
    (run : Run (After s b a) (k + 1) e) : Run (After s b (a + 1)) k e :=
  run.cons (ForkTree.fork s a b) hk (.fork ⟨hb, hab⟩ (by omega)) (fun _ => After.mono (by omega))
    fun _ => After.not_embeds hb hab

/-- Shorten the longer leg one vertex at a time until both legs have the same length. -/
theorem Run.shorten (hb : 1 ≤ b) (n : ℕ) (hk : s + 1 + (b + n) + b ≤ k)
    (run : Run (After s b (b + 1)) (k + n) e) : Run (After s b (b + n + 1)) k e := by
  induction n generalizing k with
  | zero => exact run
  | succ n ih =>
    exact .fork hb (by omega) hk (ih (by omega) (by rwa [Nat.add_assoc, Nat.add_comm 1]))

/-- From equal legs of length b + 1 at step k, reach equal legs of length b. The step number about
doubles, as the extended leg starts with all the vertices that the size budget allows. -/
theorem Run.round (hb : 1 ≤ b) (hk : s + 1 + 2 * (b + 1) ≤ k)
    (run : Run (After s b (b + 1)) (2 * k + 1 - s - 2 * b) e) :
    Run (After s (b + 1) (b + 2)) k e := by
  refine .fork (by omega) le_rfl (by omega) ?_
  exact (Run.shorten (s := s) hb (k - s - 2 * b) (by omega)
    (by rwa [show k + 1 + (k - s - 2 * b) = 2 * k + 1 - s - 2 * b by omega])).mono
    fun _ => After.mono (by omega)

/-- Start with equal legs of length b + 1 at step d + s + 2(b + 1), where d = 1 means that the whole
size budget is used. The rounds reach legs of length one at step (d + 5) · 2^b + s − 3, because
d + 5 doubles in each round. -/
theorem Run.legs (b d : ℕ) (hd : 1 ≤ d)
    (run : Run (After s 1 2) ((d + 5) * 2 ^ b + s - 3) e) :
    Run (After s (b + 1) (b + 2)) (d + s + 2 * (b + 1)) e := by
  induction b generalizing d with
  | zero =>
    rwa [show (d + 5) * 2 ^ 0 + s - 3 = d + s + 2 * (0 + 1) by omega] at run
  | succ b ih =>
    refine .round (by omega) (by omega) ?_
    rw [show 2 * (d + s + 2 * (b + 1 + 1)) + 1 - s - 2 * (b + 1) = (2 * d + 5) + s + 2 * (b + 1)
      by omega]
    refine ih (2 * d + 5) (by omega) ?_
    rwa [show (2 * d + 5 + 5) * 2 ^ b = (d + 5) * 2 ^ (b + 1) by
      rw [show 2 * d + 5 + 5 = (d + 5) * 2 by omega, Nat.mul_assoc, Nat.pow_succ']]

/-- Paths with n, n − 1, …, 1 vertices. -/
theorem Run.chains (s b a n : ℕ) (hk : n ≤ k) : Run (After s b a) k (k + n) := by
  refine ⟨fun i => .chain (k + n - 1 - i) 0, fun i hi he => ⟨?_, .chain _⟩, fun i j hi hij he => ?_⟩
  · change k + n - 1 - i + 1 ≤ i
    omega
  · rintro ⟨f, _⟩
    have : k + n - 1 - i + 1 ≤ k + n - 1 - j + 1 := Fin.le_of_embedding f
    omega

/-- The root 0 with the three leaves 1, 2 and 3. -/
def tripod : LabelledTree 1 where
  size := 4
  inhabited := by decide
  ancestry :=
    { le := fun x y => x = 0 ∨ x = y
      lt := fun x y => x = 0 ∧ y ≠ 0
      lt_iff_le_not_ge := by decide
      le_refl := by decide
      le_trans := by decide
      le_antisymm := by decide
      inf := fun x y => if x = y then x else 0
      inf_le_left := by decide
      inf_le_right := by decide
      le_inf := by decide }
  ancestors_linear := by
    change ∀ x y z : Fin 4, x = 0 ∨ x = z → y = 0 ∨ y = z → (x = 0 ∨ x = y) ∨ (y = 0 ∨ y = x)
    decide
  label := fun _ => 0

/-- The root 0 has the leaf 1 and the child 2, which has the leaves 3 and 4. -/
def twoBranches : LabelledTree 1 where
  size := 5
  inhabited := by decide
  ancestry :=
    { le := fun x y => x = 0 ∨ x = y ∨ x = 2 ∧ 2 ≤ y
      lt := fun x y => x ≠ y ∧ (x = 0 ∨ x = 2 ∧ 2 ≤ y)
      lt_iff_le_not_ge := by decide
      le_refl := by decide
      le_trans := by decide
      le_antisymm := by decide
      inf := fun x y => if x = y then x else if 2 ≤ x ∧ 2 ≤ y then 2 else 0
      inf_le_left := by decide
      inf_le_right := by decide
      le_inf := by decide }
  ancestors_linear := by
    change ∀ x y z : Fin 5, x = 0 ∨ x = z ∨ x = 2 ∧ 2 ≤ z → y = 0 ∨ y = z ∨ y = 2 ∧ 2 ≤ z →
      (x = 0 ∨ x = y ∨ x = 2 ∧ 2 ≤ y) ∨ (y = 0 ∨ y = x ∨ y = 2 ∧ 2 ≤ x)
    decide
  label := fun _ => 0

theorem isWide_tripod : IsWide tripod :=
  ⟨Fin.succ, by
    change ∀ i j : Fin 3, i ≠ j → (if i.succ = j.succ then i.succ else 0) ≠ i.succ
    decide⟩

theorem isWide_twoBranches : IsWide twoBranches := by
  let v : Fin 3 → Fin 5 := ![1, 3, 4]
  have h : ∀ i j, i ≠ j →
      (if v i = v j then v i else if 2 ≤ v i ∧ 2 ≤ v j then 2 else 0) ≠ v i := by decide
  exact ⟨v, h⟩

/-- No three distinct vertices of the second tree meet pairwise in the same fourth vertex. -/
theorem tripod_not_embeds_twoBranches : ¬ tripod.Embeds twoBranches := by
  rintro ⟨f, _, meets⟩
  have none : ∀ r x y z : Fin 5, r ≠ x → r ≠ y → r ≠ z →
      ¬ (r = twoBranches.ancestry.inf x y ∧ r = twoBranches.ancestry.inf x z ∧
        r = twoBranches.ancestry.inf y z) := by
    change ∀ r x y z : Fin 5, r ≠ x → r ≠ y → r ≠ z →
      ¬ (r = (if x = y then x else if 2 ≤ x ∧ 2 ≤ y then 2 else 0) ∧
        r = (if x = z then x else if 2 ≤ x ∧ 2 ≤ z then 2 else 0) ∧
        r = (if y = z then y else if 2 ≤ y ∧ 2 ≤ z then 2 else 0))
    decide
  have ne : ∀ x : Fin 4, 0 ≠ x → f (0 : Fin 4) ≠ f x := fun x hx => f.injective.ne hx
  exact none (f (0 : Fin 4)) (f (1 : Fin 4)) (f (2 : Fin 4)) (f (3 : Fin 4))
    (ne 1 (by decide)) (ne 2 (by decide)) (ne 3 (by decide))
    ⟨meets (1 : Fin 4) (2 : Fin 4), meets (1 : Fin 4) (3 : Fin 4), meets (2 : Fin 4) (3 : Fin 4)⟩

/-- Giroux's sequence, numbered from 4 as in the paper. The two wide trees are followed by forks
with stems of 3, 2, 1 and 0 vertices. They start at steps 6, 7, 12 and 95 with legs of 1, 2, 5 and
47 vertices. The last fork is at step 6 · 2^46 − 3, and as many paths as that step number plus one
come after it. -/
theorem giroux_run : Run (fun _ => True) 4 844424930131964 := by
  have run : Run (After 0 1 1) 422212465065982 844424930131964 :=
    .chains 0 1 1 422212465065982 le_rfl
  have run : Run (After 0 47 48) 95 844424930131964 :=
    .legs 46 1 le_rfl (.fork le_rfl le_rfl (by decide) run)
  have run : Run (After 1 1 1) 95 844424930131964 := run.mono fun _ => After.mono (by decide)
  have run : Run (After 1 5 6) 12 844424930131964 :=
    .legs 4 1 le_rfl (.fork le_rfl le_rfl (by decide) run)
  have run : Run (After 2 1 1) 12 844424930131964 := run.mono fun _ => After.mono (by decide)
  have run : Run (After 2 2 3) 7 844424930131964 :=
    .legs 1 1 le_rfl (.fork le_rfl le_rfl (by decide) run)
  have run : Run (After 3 1 1) 7 844424930131964 := run.mono fun _ => After.mono (by decide)
  have run : Run (After 3 1 2) 6 844424930131964 := .fork le_rfl le_rfl (by decide) run
  have run : Run (fun T => T = twoBranches ∨ ¬ IsWide T) 5 844424930131964 :=
    run.cons twoBranches le_rfl (.inl rfl) (fun _ hT => .inr hT.not_isWide)
      fun _ hT emb => hT.not_isWide (isWide_twoBranches.of_embeds emb)
  refine run.cons tripod le_rfl trivial (fun _ _ => trivial) ?_
  rintro _ (rfl | hT) emb
  · exact tripod_not_embeds_twoBranches emb
  · exact hT (isWide_tripod.of_embeds emb)

end ForkTree
end Googology
