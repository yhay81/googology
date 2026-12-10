import Googology.Graph.Attr
import Googology.Notation.Goodstein
import Googology.Notation.GoodsteinLength
import Googology.Notation.FirstWitness
import Mathlib.Tactic.IntervalCases

/-!
# Goodstein sequences and Löb–Wainer levels

Count the steps in a hereditary base-change process and compare them with the fast-growing hierarchy.
-/

namespace Googology

/-- The number of base-change-and-subtract steps from n to zero, starting in hereditary base
two. At each step increase the base by one everywhere, including in exponents, then subtract one.
For example 3, 3, 3, 2, 1, 0 takes five steps. Goodstein proved termination in 1944.
Caicedo numbers the initial term 1, so his G(n) is one greater than this count. In his
calculation the start 4 takes 3 · 2^402653211 − 3 steps under our convention. -/
@[googol_node "Goodstein G({})"]
noncomputable def goodstein : Fn := fun n => firstWitness fun t => Goodstein.term n t = 0

@[googol_edge] theorem goodstein_zero : goodstein 0 = 0 :=
  firstWitness_eq rfl (by omega)

@[googol_edge] theorem goodstein_one : goodstein 1 = 1 := by
  apply firstWitness_eq (n := 1)
  · decide +kernel
  · intro k hk
    interval_cases k
    decide

@[googol_edge] theorem goodstein_two : goodstein 2 = 3 := by
  apply firstWitness_eq (n := 3)
  · decide +kernel
  · intro k hk
    interval_cases k <;> decide +kernel

@[googol_edge] theorem goodstein_three : goodstein 3 = 5 := by
  apply firstWitness_eq (n := 5)
  · decide +kernel
  · intro k hk
    interval_cases k <;> decide +kernel

/-- The first limit level of the Löb–Wainer hierarchy in Caicedo’s convention.
Start with successor. At a successor level iterate the preceding function n times from n.
At ω use the nth finite level at n. -/
@[googol_node "Löb–Wainer f_{ω}({})"]
def wainerOmega : Fn := fun n => (Wainer.block 1 n : ℕ)

/-- The level immediately after ω. Iterate f_ω exactly n times from n
(Caicedo, Definition 1.7). -/
@[googol_node "Löb–Wainer f_{ω+1}({})"]
def wainerOmegaSucc : Fn := fun n => (Wainer.rise (Wainer.block 1) 1 n : ℕ)

/-- At ω² the nth fundamental-sequence term is ω·n. Evaluate that level at n.
Each limit ω·(q+1) first descends to ω·q+n at argument n (Caicedo, Definition 1.7). -/
@[googol_node "Löb–Wainer f_{ω²}({})"]
def wainerOmegaSquared : Fn := fun n => (Wainer.block n n : ℕ)

private theorem wainer_at (n : ℕ) : wainerOmega n = ((Wainer.block 1 n : ℕ) : ℕ∞) := rfl

private theorem lt_wainer_of_hit {n : ℕ} (hz : Goodstein.term 4 n = 0)
    (hlt : ((n : ℕ) : ℕ∞) < wainerOmega 3) : goodstein 4 < wainerOmega 3 := by
  have hle : goodstein 4 ≤ ((n : ℕ) : ℕ∞) :=
    firstWitness_le (P := fun t => Goodstein.term 4 t = 0) hz
  exact hle.trans_lt hlt

/-- The Goodstein sequence starting at 4 reaches zero strictly before the Löb–Wainer value f_ω(3). -/
@[googol_edge]
theorem goodstein_four_lt_wainer : goodstein 4 < wainerOmega 3 := by
  have hz : Goodstein.term 4 (Wainer.block 1 3 - 3) = 0 := Goodstein.term_four_before_wainer
  have h3 : 3 ≤ Wainer.block 1 3 :=
    le_of_le_of_eq (le_trans (by decide : (3 : ℕ) ≤ 4) Wainer.four_le_f2_cube) Wainer.block_one_three
  have hlt : ((Wainer.block 1 3 - 3 : ℕ) : ℕ∞) < ((Wainer.block 1 3 : ℕ) : ℕ∞) :=
    Nat.cast_lt.mpr (Nat.sub_lt_of_pos_le (by decide) h3)
  have hw : ((Wainer.block 1 3 : ℕ) : ℕ∞) = wainerOmega 3 := (wainer_at 3).symm
  exact lt_wainer_of_hit hz (lt_of_lt_of_eq hlt hw)

@[googol_edge] theorem wainerOmega_le_succ : Fn.LeFrom 1 wainerOmega wainerOmegaSucc :=
  fun n hn => Nat.cast_le.mpr (Wainer.le_first_successor n hn)

@[googol_edge] theorem wainerOmega_finite : Fn.AllFinite wainerOmega := fun _ => ENat.natCast_ne_top _
@[googol_edge] theorem wainerOmegaSucc_finite : Fn.AllFinite wainerOmegaSucc := fun _ => ENat.natCast_ne_top _
@[googol_edge] theorem wainerOmegaSquared_finite : Fn.AllFinite wainerOmegaSquared := fun _ => ENat.natCast_ne_top _

end Googology
