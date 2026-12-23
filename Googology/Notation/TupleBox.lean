import Googology.Notation.ResidualBox
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Bad sequences of tuples are shorter than the Ackermann diagonal

The tuples of `k` natural numbers are a box of dimension `k`. If `y` is not above `x`, some
coordinate of `y` is one of the `x s` numbers below `x s`, and fixing it leaves one free coordinate
less. There are `∑ s, x s` choices.

In Friedman's problem the first tuple has sum at most 1 and the second at most 2. So the first
residual is one box of dimension `k - 1`, the next one is two boxes of dimension `k - 2`, and the
clock then stands at 3. That leaves two iterations of level `k - 2` at 4, while `A(k, k)` iterates
row `k - 1` of the Ackermann function `k + 1` times.
-/

namespace Googology.TupleBox

open DiagonalScale ResidualBox

variable {k : ℕ}

/-- The tuples with prescribed values outside a set of `d` coordinates are a box of dimension `d`.
-/
theorem box_free (d : ℕ) : ∀ (F : Finset (Fin k)) (a : Fin k → ℕ), F.card = d →
    Box (· ≤ ·) (fun u : Fin k → ℕ => ∑ s, u s) d {y | ∀ s ∉ F, y s = a s} := by
  induction d with
  | zero =>
    intro F a hF x hx y hy s
    rw [Finset.card_eq_zero] at hF
    subst hF
    exact ((hx s (by simp)).trans (hy s (by simp)).symm).le
  | succ d ih =>
    intro F a hF x hx
    refine ⟨((F.sigma fun s => Finset.range (x s)).toList.map fun p =>
      {y | ∀ s ∉ F.erase p.1, y s = Function.update a p.1 p.2 s}), ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, Finset.card_sigma]
      simp only [Finset.card_range]
      exact Finset.sum_le_sum_of_subset F.subset_univ
    · intro Z hZ
      obtain ⟨⟨s, n⟩, hp, rfl⟩ := List.mem_map.mp hZ
      simp only [Finset.mem_toList, Finset.mem_sigma] at hp
      exact ih _ _ (by rw [Finset.card_erase_of_mem hp.1, hF, Nat.add_sub_cancel])
    · intro y hy h
      obtain ⟨s, hs⟩ := not_forall.mp h
      have free : s ∈ F := by
        by_contra out
        exact hs ((hx s out).trans (hy s out).symm).le
      refine ⟨_, List.mem_map_of_mem (a := ⟨s, y s⟩) (by simpa [free] using hs), fun q hq => ?_⟩
      rcases eq_or_ne q s with rfl | hqs
      · simp
      · rw [Function.update_of_ne hqs]
        exact hy q fun h => hq (Finset.mem_erase.mpr ⟨hqs, h⟩)

/-- Row `r + 1` of the Ackermann function is above level `r` of the Löb–Wainer hierarchy. The factor
two on both sides pays for the different starting points of the iterations. -/
theorem two_mul_rise_le_ack : ∀ r n, 2 * Wainer.rise Nat.succ (r + 1) n ≤ ack (r + 2) (2 * n)
  | 0, n => by
    rw [ArrowBases.rise_one, ack_two]
    omega
  | r + 1, n => by
    have iter (m : ℕ) : 2 * (Wainer.rise Nat.succ (r + 1))^[m] n ≤ ack (r + 3) (n + m) := by
      induction m with
      | zero =>
        have := add_lt_ack (r + 3) n
        have := ack_mono_left n (by omega : 2 ≤ r + 3)
        simp only [ack_two] at this
        change 2 * n ≤ ack (r + 3) n
        omega
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← Nat.add_assoc, ack_succ_succ]
        exact (two_mul_rise_le_ack r _).trans (ack_mono_right _ ih)
    rw [Nat.two_mul n]
    exact iter n

/-- What two boxes of dimension `d` and the clock at 3 cost is below the Ackermann diagonal. -/
theorem iterate_two_le_ack (d : ℕ) :
    (Wainer.rise Nat.succ d)^[2] 4 ≤ ack (d + 2) (d + 2) + 2 := by
  match d with
  | 0 => rw [ack_two]; decide
  | 1 => rw [ack_three]; decide
  | d + 2 =>
    have h1 := two_mul_rise_le_ack (d + 1) 4
    have h2 := two_mul_rise_le_ack (d + 1) (Wainer.rise Nat.succ (d + 2) 4)
    have h3 : 13 ≤ ack (d + 3 + 1) (d + 2) :=
      calc 13 = ack 4 0 := by rw [ack_succ_zero, ack_three]; rfl
        _ ≤ ack (d + 3 + 1) (d + 2) := ack_le_ack (by omega) (by omega)
    have h4 : ack (d + 3) (ack (d + 3) (2 * 4)) ≤ ack (d + 4) (d + 4) := by
      rw [ack_succ_succ (d + 3) (d + 3), ack_succ_succ (d + 3) (d + 2)]
      exact ack_mono_right _ (ack_mono_right _ (by omega))
    have h5 : ack (d + 3) (2 * Wainer.rise Nat.succ (d + 2) 4) ≤
        ack (d + 3) (ack (d + 3) (2 * 4)) := ack_mono_right _ h1
    change Wainer.rise Nat.succ (d + 2) (Wainer.rise Nat.succ (d + 2) 4) ≤
      ack (d + 4) (d + 4) + 2
    change 2 * Wainer.rise Nat.succ (d + 2) (Wainer.rise Nat.succ (d + 2) 4) ≤ ack (d + 3) _ at h2
    omega

/-- A bad sequence of `k`-tuples whose `i`-th sum is at most `i`, counted from one, has at most
`A(k, k)` terms. -/
theorem length_le_ack {m : ℕ} (u : ℕ → Fin k → ℕ) (bound : ∀ i < m, ∑ s, u i s ≤ i + 1)
    (bad : ∀ i j, i < j → j < m → ¬ u i ≤ u j) : m ≤ ack k k := by
  match k with
  | 0 =>
    by_contra! h
    rw [ack_zero] at h
    exact bad 0 1 (by omega) (by omega) fun s => s.elim0
  | 1 =>
    by_contra! h
    rw [ack_one] at h
    have b0 := bound 0 (by omega)
    have b1 := bad 0 1 (by omega) (by omega)
    have b2 := bad 1 2 (by omega) (by omega)
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Pi.le_def,
      Fin.forall_fin_one] at b0 b1 b2
    omega
  | d + 2 =>
    rcases Nat.lt_or_ge m 2 with small | large
    · have := add_lt_ack (d + 2) (d + 2)
      omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' large
    -- Everything after the first tuple lies in one box, after the second one in two.
    obtain ⟨L, hL, boxL, cover⟩ := box_free (d + 2) Finset.univ (0 : Fin (d + 2) → ℕ) (by simp)
      (u 0) (by simp)
    have cover {i : ℕ} (hi : i + 1 < n + 2) : ∃ Z ∈ L, u (i + 1) ∈ Z :=
      cover _ (by simp) (bad 0 (i + 1) (by omega) hi)
    obtain ⟨Z, hZ, h1⟩ := cover (i := 0) (by omega)
    have only : ∀ Z' ∈ L, Z' = Z := by
      have := hL.trans (bound 0 (by omega))
      match L, this with
      | [Y], _ => simp_all
    obtain ⟨L', hL', boxL', cover'⟩ := boxL Z hZ _ h1
    have count (j : ℕ) (hj : j ≤ d) :
        boxes (L'.map (Prod.mk d)) j ≤ (if j = d then 2 else 0) := by
      simp only [boxes, List.map_map, Function.comp_def, List.map_const', List.count_replicate,
        beq_iff_eq, eq_comm (a := d)]
      split_ifs
      · exact hL'.trans (bound 1 (by omega))
      · exact le_rfl
    have clock := clock_lt_finish (inflating_block 0) (D := d) n (L'.map (Prod.mk d))
      (fun i => i + 3) (fun i => u (i + 2)) (r := (· ≤ ·)) (size := fun u => ∑ s, u s)
      (fun p hp => by
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hp
        exact ⟨le_rfl, boxL' Y hY⟩)
      (fun i hi => by
        obtain ⟨Z', hZ', h⟩ := cover (i := i + 1) (by omega)
        rw [only Z' hZ'] at h
        obtain ⟨Y, hY, h⟩ := cover' _ h (bad 1 (i + 2) (by omega) (by omega))
        exact ⟨_, List.mem_map_of_mem hY, h⟩)
      (fun i hi => bound (i + 2) (by omega)) (fun i _ => le_rfl)
      (fun i j hij hj => bad _ _ (by omega) (by omega))
    have value : finish Nat.succ (fun j => if j = d then 2 else 0) 3 d =
        (Wainer.rise Nat.succ d)^[2] 4 := by
      have low (j : ℕ) (hj : j < d) :
          finish Nat.succ (fun j => if j = d then 2 else 0) 3 j = 4 := by
        induction j with
        | zero => simp [finish, hj.ne]
        | succ j ih => simp [finish, hj.ne, ih (by omega)]
      cases d with
      | zero => rfl
      | succ d => simp only [finish, ite_true, low d (Nat.lt_succ_self d)]
    have := (clock.trans (finish_mono (inflating_block 0) le_rfl count)).trans_eq value
    have := iterate_two_le_ack d
    omega

end Googology.TupleBox
