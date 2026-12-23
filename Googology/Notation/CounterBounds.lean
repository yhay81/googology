import Googology.Notation.CounterRuns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How long a run of counters can last

`CounterRuns` builds long bad sequences of tuples. Here is the bound from the other side.

A class of objects has rank 0 if any two of its members embed into each other. It has rank d + 1
if, once x has been chosen from it, the members that do not contain x are covered by at most
`size x` classes of rank d. The tuples with d free coordinates have rank d: a tuple that does not
lie above x is below x in some free coordinate, which then takes one of finitely many values.

A run that lives in a list of classes replaces, at each step, one class by classes of the next
lower rank, not more of them than the time says. Such a run lasts longest if it always works in the
class of the lowest rank, and then the rank d + 1 iterates the rank d once for every unit of time.
-/

namespace Googology.CounterBounds

open CounterRuns

/-! ## The time at which the last class is used up -/

/-- The latest end of a run that starts at time t in one class of rank d. -/
def finish : ℕ → ℕ → ℕ
  | 0, t => t + 1
  | d + 1, t => (finish d)^[t] (t + 1)

/-- The latest end of a run that starts at time t with `c i` classes of each rank i < d. -/
def total (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | d + 1, t => (finish d)^[c d] (total c d t)

theorem add_le_iterate {f : ℕ → ℕ} (hf : ∀ t, t < f t) (t : ℕ) : ∀ n, t + n ≤ f^[n] t
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have := add_le_iterate hf t n
    have := hf (f^[n] t)
    omega

theorem lt_finish : ∀ d t, t < finish d t
  | 0, t => t.lt_succ_self
  | d + 1, t => by
    have := add_le_iterate (lt_finish d) (t + 1) t
    rw [finish]
    omega

theorem iterate_le_iterate {f : ℕ → ℕ} (mono : Monotone f) (hf : ∀ t, t < f t) {n n' t t' : ℕ}
    (hn : n ≤ n') (ht : t ≤ t') : f^[n] t ≤ f^[n'] t' :=
  (mono.iterate n ht).trans (Function.monotone_iterate_of_id_le (fun t => (hf t).le) hn t')

theorem finish_mono : ∀ d, Monotone (finish d)
  | 0 => fun _ _ h => Nat.succ_le_succ h
  | d + 1 => fun _ _ h => iterate_le_iterate (finish_mono d) (lt_finish d) h (Nat.succ_le_succ h)

theorem finish_le_succ (d t : ℕ) : finish d t ≤ finish (d + 1) t := by
  cases t with
  | zero =>
    have zero : ∀ d, finish d 0 = 1 := fun d => by cases d <;> rfl
    rw [zero, zero]
  | succ t =>
    exact iterate_le_iterate (finish_mono d) (lt_finish d) (Nat.succ_le_succ t.zero_le)
      (t + 1).le_succ

theorem le_total (c : ℕ → ℕ) (t : ℕ) : ∀ d, t ≤ total c d t
  | 0 => le_rfl
  | d + 1 => ((le_total c t d).trans (Nat.le_add_right _ _)).trans
      (add_le_iterate (lt_finish d) _ (c d))

theorem total_mono {c c' : ℕ → ℕ} {t t' : ℕ} (ht : t ≤ t') :
    ∀ {d}, (∀ i < d, c i ≤ c' i) → total c d t ≤ total c' d t'
  | 0, _ => ht
  | d + 1, h => iterate_le_iterate (finish_mono d) (lt_finish d) (h d d.lt_succ_self)
      (total_mono ht fun i hi => h i (by omega))

/-- To start one step later is worth no more than some steps of the rank above, and not more of
them than the classes take time. -/
theorem total_succ_le (c : ℕ → ℕ) (t : ℕ) : ∀ d, ∃ n, t + n ≤ total c d t ∧
    total c d (t + 1) ≤ (finish d)^[n] (t + 1)
  | 0 => ⟨0, le_rfl, le_rfl⟩
  | d + 1 => by
    obtain ⟨n, hn, le⟩ := total_succ_le c t d
    refine ⟨c d + n, ?_, ?_⟩
    · have := add_le_iterate (lt_finish d) (total c d t) (c d)
      rw [total]
      omega
    · rw [total]
      refine ((finish_mono d).iterate (c d) le).trans ?_
      rw [← Function.iterate_add_apply]
      exact (finish_mono d).iterate_le_of_le (finish_le_succ d) _ _

/-- A step that uses up a class of rank d and leaves at most t new classes of the rank below does
not move the end. -/
theorem total_step {c c' : ℕ → ℕ} {t d D : ℕ} (hd : d < D) (used : c' d + 1 ≤ c d)
    (new : ∀ i, i + 1 = d → c' i ≤ c i + t) (others : ∀ i, i ≠ d → i + 1 ≠ d → c' i ≤ c i) :
    total c' D (t + 1) ≤ total c D t := by
  induction D, hd using Nat.le_induction with
  | succ D hD ih =>
    exact iterate_le_iterate (finish_mono D) (lt_finish D) (others D (by omega) (by omega)) ih
  | base =>
    have last {x y : ℕ} (h : x ≤ finish d y) : (finish d)^[c' d] x ≤ (finish d)^[c d] y :=
      (iterate_le_iterate (finish_mono d) (lt_finish d) le_rfl h).trans <| by
        rw [← Function.iterate_succ_apply]
        exact iterate_le_iterate (finish_mono d) (lt_finish d) used le_rfl
    rw [total, total]
    apply last
    cases d with
    | zero => exact le_rfl
    | succ e =>
      obtain ⟨n, hn, le⟩ := total_succ_le c t e
      have lower : total c' e (t + 1) ≤ total c e (t + 1) :=
        total_mono le_rfl fun i hi => others i (by omega) (by omega)
      have enough := add_le_iterate (lt_finish e) (total c e t) (c e)
      rw [total, total, finish]
      refine ((finish_mono e).iterate (c' e) (lower.trans le)).trans ?_
      rw [← Function.iterate_add_apply]
      have := new e rfl
      exact iterate_le_iterate (finish_mono e) (lt_finish e) (by omega) (by omega)

/-! ## Runs in classes of finite rank -/

section Rank

variable {X : Type*} {size : X → ℕ} {embeds : X → X → Prop}

/-- Choosing x leaves at most `size x` classes of the next lower rank. -/
def Rank (size : X → ℕ) (embeds : X → X → Prop) : ℕ → Set X → Prop
  | 0, S => ∀ x ∈ S, ∀ y ∈ S, embeds x y
  | d + 1, S => ∀ x ∈ S, ∃ L : List (Set X), L.length ≤ size x ∧ (∀ T ∈ L, Rank size embeds d T) ∧
      ∀ y ∈ S, ¬ embeds x y → ∃ T ∈ L, y ∈ T

/-- A run in finitely many classes, listed by their ranks, ends in time. -/
theorem end_le_total {D m : ℕ} : ∀ (k n : ℕ) (S : X → Prop) (A : ℕ → List (Set X)), m - n = k →
    (∀ d, ∀ T ∈ A d, d < D ∧ Rank size embeds d T) → (∀ x, S x → ∃ d, ∃ T ∈ A d, x ∈ T) →
    Run size embeds 0 S n m → m ≤ total (fun d => (A d).length) D n := by
  classical
  intro k
  induction k with
  | zero => exact fun n S A hk _ _ _ => (Nat.le_of_sub_eq_zero hk).trans (le_total _ _ _)
  | succ k ih =>
    rintro n S A hk ranks cover ⟨x, hx, bad⟩
    obtain ⟨member, small⟩ := hx n le_rfl (by omega)
    have rest : Run size embeds 0 (fun y => S y ∧ ¬ embeds (x n) y) (n + 1) m :=
      ⟨x, fun t h1 h2 => ⟨⟨(hx t (by omega) h2).1, bad n t le_rfl h1 h2⟩, (hx t (by omega) h2).2⟩,
        fun s t h1 h2 h3 => bad s t (by omega) h2 h3⟩
    obtain ⟨d, T, hT, hxT⟩ := cover _ member
    obtain ⟨hd, rank⟩ := ranks d T hT
    have used : ((A d).erase T).length + 1 ≤ (A d).length := by
      have := List.length_pos_of_mem hT
      rw [List.length_erase_of_mem hT]
      omega
    cases d with
    | zero =>
      refine (ih (n + 1) _ (Function.update A 0 ((A 0).erase T)) (by omega) ?_ ?_ rest).trans
        (total_step hd (by simpa using used) (fun i hi => by omega) fun i hi _ => ?_)
      · intro i U hU
        rcases eq_or_ne i 0 with rfl | hi
        · rw [Function.update_self] at hU
          exact ranks 0 U (List.mem_of_mem_erase hU)
        · rw [Function.update_of_ne hi] at hU
          exact ranks i U hU
      · rintro y ⟨hy, no⟩
        obtain ⟨i, U, hU, hyU⟩ := cover y hy
        refine ⟨i, U, ?_, hyU⟩
        rcases eq_or_ne i 0 with rfl | hi
        · rw [Function.update_self]
          refine (List.mem_erase_of_ne ?_).mpr hU
          rintro rfl
          exact no (rank _ hxT _ hyU)
        · rwa [Function.update_of_ne hi]
      · rw [Function.update_of_ne hi]
    | succ e =>
      obtain ⟨L, hL, lower, below⟩ := rank _ hxT
      have ne : e ≠ e + 1 := by omega
      let B := Function.update (Function.update A (e + 1) ((A (e + 1)).erase T)) e (L ++ A e)
      have B_self : B e = L ++ A e := Function.update_self ..
      have B_succ : B (e + 1) = (A (e + 1)).erase T := by
        simp only [B, Function.update_of_ne ne.symm, Function.update_self]
      have B_other {i : ℕ} (h : i ≠ e) (h' : i ≠ e + 1) : B i = A i := by
        simp only [B, Function.update_of_ne h, Function.update_of_ne h']
      refine (ih (n + 1) _ B (by omega) ?_ ?_ rest).trans (total_step hd ?_ ?_ ?_)
      · intro i U hU
        rcases eq_or_ne i e with rfl | hi
        · rw [B_self, List.mem_append] at hU
          exact hU.elim (fun h => ⟨by omega, lower U h⟩) (ranks i U)
        rcases eq_or_ne i (e + 1) with rfl | hi'
        · rw [B_succ] at hU
          exact ranks _ U (List.mem_of_mem_erase hU)
        · rw [B_other hi hi'] at hU
          exact ranks i U hU
      · rintro y ⟨hy, no⟩
        obtain ⟨i, U, hU, hyU⟩ := cover y hy
        rcases eq_or_ne U T with rfl | hUT
        · obtain ⟨V, hV, hyV⟩ := below y hyU no
          exact ⟨e, V, by rw [B_self]; exact List.mem_append_left _ hV, hyV⟩
        refine ⟨i, U, ?_, hyU⟩
        rcases eq_or_ne i e with rfl | hi
        · rw [B_self]
          exact List.mem_append_right _ hU
        rcases eq_or_ne i (e + 1) with rfl | hi'
        · rw [B_succ]
          exact (List.mem_erase_of_ne hUT).mpr hU
        · rwa [B_other hi hi']
      · rwa [B_succ]
      · intro i hi
        obtain rfl : i = e := by omega
        rw [B_self, List.length_append]
        omega
      · intro i hi hi'
        rw [B_other (by omega) hi]

/-- A run that starts at time n in a class of rank d ends by `finish d n`. -/
theorem end_le_finish {d n m : ℕ} {S : X → Prop} (rank : Rank size embeds d {x | S x})
    (run : Run size embeds 0 S n m) : m ≤ finish d n := by
  have h := end_le_total (D := d + 1) _ n S (fun i => if i = d then [{x | S x}] else []) rfl
    (fun i T hT => ?_) (fun x hx => ⟨d, {x | S x}, by simp, hx⟩) run
  · have empty : ∀ e ≤ d,
        total (fun i => (if i = d then [{x | S x}] else [] : List (Set X)).length) e n = n := by
      intro e he
      induction e with
      | zero => rfl
      | succ e ih =>
        rw [total, ih (by omega), ite_eq_right (by omega)]
        rfl
    rwa [total, empty d le_rfl, ite_eq_left rfl] at h
  · split_ifs at hT with hi
    · obtain rfl := List.mem_singleton.mp hT
      exact ⟨by omega, hi ▸ rank⟩
    · simp at hT

end Rank

/-! ## Tuples -/

/-- The tuples that agree with a outside of the coordinates in J. -/
theorem rank_tuples {k : ℕ} : ∀ (d : ℕ) (J : Finset (Fin k)) (a : Fin k → ℕ), J.card = d →
    Rank (fun u : Fin k → ℕ => ∑ j, u j) (fun u v => ∀ j, u j ≤ v j) d {u | ∀ j ∉ J, u j = a j}
  | 0, J, a, hJ => by
    obtain rfl := Finset.card_eq_zero.mp hJ
    exact fun x hx y hy j => ((hx j (Finset.notMem_empty j)).trans
      (hy j (Finset.notMem_empty j)).symm).le
  | d + 1, J, a, hJ => by
    intro x hx
    refine ⟨J.toList.flatMap fun j => (List.range (x j)).map fun v =>
      {u | ∀ i ∉ J.erase j, u i = Function.update a j v i}, ?_, ?_, ?_⟩
    · simp only [List.length_flatMap, List.length_map, List.length_range, Finset.sum_map_toList]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
    · intro T hT
      obtain ⟨j, hj, hT⟩ := List.mem_flatMap.mp hT
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hT
      refine rank_tuples d _ _ ?_
      rw [Finset.card_erase_of_mem (Finset.mem_toList.mp hj), hJ, Nat.add_sub_cancel]
    · intro y hy no
      push Not at no
      obtain ⟨j, hj⟩ := no
      have mem : j ∈ J := by
        by_contra h
        rw [hx j h, hy j h] at hj
        exact hj.false
      refine ⟨_, List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr mem,
        List.mem_map.mpr ⟨y j, List.mem_range.mpr hj, rfl⟩⟩, fun i hi => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact hy i fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)

/-- The first tuple has a sum of at most one, so it leaves at most one class with one coordinate
less, and that run starts at time two. -/
theorem length_lt_finish {k m : ℕ} (u : Fin m → Fin (k + 1) → ℕ)
    (bound : ∀ i, ∑ j, u i j ≤ i.val + 1) (bad : ∀ i j, i < j → ¬ (∀ s, u i s ≤ u j s)) :
    m < finish k 2 := by
  have run : Run (fun u : Fin (k + 1) → ℕ => ∑ j, u j) (fun u v => ∀ j, u j ≤ v j) 0
      (fun u => ∀ j ∉ Finset.univ, u j = 0) 1 (m + 1) := by
    refine ⟨fun t => if h : t - 1 < m then u ⟨t - 1, h⟩ else 0, fun t h1 h2 => ?_,
      fun s t h1 h2 h3 => ?_⟩
    · refine ⟨fun j hj => absurd (Finset.mem_univ j) hj, ?_⟩
      dsimp only
      rw [dite_eq_left (by omega)]
      exact (bound _).trans (by dsimp only; omega)
    · dsimp only
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact bad _ _ (Fin.mk_lt_mk.mpr (by omega))
  have h : m + 1 ≤ finish (k + 1) 1 :=
    end_le_finish (rank_tuples (k + 1) Finset.univ 0 (Finset.card_fin _)) run
  exact h

/-! ## The bound in arrows -/

theorem arrow_succ_three (r : ℕ) : arrow 2 (r + 1) 3 = arrow 2 r 4 := by
  rw [arrow_succ_succ 2 r 2, ArrowBases.arrow_two_two]

theorem add_eight_le_arrow_four : ∀ r, 2 * r + 8 ≤ arrow 2 r 4
  | 0 => by rw [arrow]
  | r + 1 => by
    have ih := add_eight_le_arrow_four r
    have : arrow 2 0 (arrow 2 r 4) ≤ arrow 2 r (arrow 2 r 4) :=
      binaryArrow_rank_mono _ (Nat.zero_le r)
    rw [show arrow 2 0 (arrow 2 r 4) = 2 * arrow 2 r 4 by rw [arrow]] at this
    rw [arrow_succ_succ 2 r 3, arrow_succ_three]
    omega

/-- Rank d + 1 stays below d arrows with base two. The factor two absorbs the unit that each new
rank adds at the start. -/
theorem two_mul_finish_le : ∀ d x, 2 * finish (d + 1) x + 2 ≤ arrow 2 d (2 * x + 2)
  | 0, x => by
    have h (n : ℕ) : (finish 0)^[n] (x + 1) = x + 1 + n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [finish, h, arrow]
    omega
  | d + 1, x => by
    have iterate (n : ℕ) : 2 * (finish (d + 1))^[n] (x + 1) + 2 ≤ arrow 2 (d + 1) (x + 2 + n) := by
      induction n with
      | zero =>
        have : arrow 2 0 (x + 2) ≤ arrow 2 (d + 1) (x + 2) :=
          binaryArrow_rank_mono (x + 2) (Nat.zero_le (d + 1))
        rw [show arrow 2 0 (x + 2) = 2 * (x + 2) by rw [arrow]] at this
        rw [Function.iterate_zero, id, Nat.add_zero]
        omega
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← Nat.add_assoc, arrow_succ_succ]
        exact (two_mul_finish_le d _).trans ((binaryArrow_strict d).monotone ih)
    have := iterate x
    rwa [show x + 2 + x = 2 * x + 2 by ring] at this

/-- Rank three needs two arrows, and five for the right argument, because the first two steps are
two steps of the rank below from three. -/
theorem two_mul_finish_two_le (r : ℕ) :
    2 * finish (r + 3) 2 + 2 ≤ arrow 2 (r + 2) 5 := by
  have mono := (binaryArrow_strict (r + 1)).monotone
  rw [arrow_succ_succ 2 (r + 1) 4, arrow_succ_succ 2 (r + 1) 3, arrow_succ_three]
  exact (two_mul_finish_le (r + 1) (finish (r + 2) 3)).trans
    (mono ((two_mul_finish_le (r + 1) 3).trans (mono (by
      have := add_eight_le_arrow_four (r + 1)
      omega))))

end Googology.CounterBounds
