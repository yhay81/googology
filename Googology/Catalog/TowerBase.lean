import Googology.Catalog.Bowers
import Googology.Catalog.CubeRamsey

/-!
# A tower of tens against a tower of twos

Lowering the base from ten to two costs only a constant factor in the height of the tower:
`10↑↑n ≤ 2↑↑(2n + 3)`. One extra level of the decimal tower is paid for by one extra level of the
binary tower, so a binary tower with a huge height dominates every decimal tower of a modest
height. This settles the comparison of the giggol with the Lavrov–Lee–Mackey bound.
-/

namespace Googology

/-- Four times `m` is at most `2 ^ m` from `m = 4` on. -/
theorem four_mul_le_two_pow (m : ℕ) (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h4 : 4 ≤ 2 ^ m := hm.trans (Nat.lt_two_pow_self (n := m)).le
    calc 4 * (m + 1) = 4 * m + 4 := by ring
      _ ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- `10 ^ m ≤ 2 ^ (4 * m)`, because `10 ≤ 2 ^ 4`. -/
theorem ten_pow_le_two_pow_four_mul (m : ℕ) : 10 ^ m ≤ 2 ^ (4 * m) := by
  calc 10 ^ m ≤ (2 ^ 4) ^ m := Nat.pow_le_pow_left (by norm_num) m
    _ = 2 ^ (4 * m) := by rw [pow_mul]

/-- `2↑↑(n + 1) = 2 ^ (2↑↑n)`. -/
theorem arrow_two_two_succ (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by
  rw [arrow_succ_succ, arrow_one]

/-- So the value grows with the height of the tower. -/
theorem arrow_two_two_strictMono : StrictMono fun n => arrow 2 2 n := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [arrow_two_two_succ]
  exact Nat.lt_two_pow_self

/-- Two more levels of the binary tower are two more exponentials, with the height as a variable. -/
theorem arrow_two_two_add_two (m : ℕ) : arrow 2 2 (m + 2) = 2 ^ (2 ^ arrow 2 2 m) := by
  rw [show m + 2 = m + 1 + 1 from rfl, arrow_succ_succ, arrow_one, arrow_succ_succ, arrow_one]

/-- Every number is at most the binary tower of its own height. -/
theorem le_arrow_two_two (n : ℕ) : n ≤ arrow 2 2 n := by
  induction n with
  | zero => simp [arrow]
  | succ n ih =>
    rw [arrow_two_two_succ]
    have hlt : arrow 2 2 n < 2 ^ arrow 2 2 n := Nat.lt_two_pow_self
    omega

/-- A tower of `n` tens is below a tower of `2n + 3` twos. -/
theorem arrow_ten_two_le_arrow_two_two (n : ℕ) :
    arrow 10 2 n ≤ arrow 2 2 (2 * n + 3) := by
  induction n with
  | zero => simp [arrow]
  | succ n ih =>
    rw [arrow_ten_two_succ]
    have hbig : 4 ≤ arrow 2 2 (2 * n + 3) := by
      rw [show 2 * n + 3 = (2 * n + 2) + 1 from rfl, arrow_two_two_succ]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ arrow 2 2 (2 * n + 2) :=
            Nat.pow_le_pow_right (by norm_num) ((by omega : 2 ≤ 2 * n + 2).trans (le_arrow_two_two _))
    calc 10 ^ arrow 10 2 n ≤ 10 ^ arrow 2 2 (2 * n + 3) :=
          Nat.pow_le_pow_right (by norm_num) ih
      _ ≤ 2 ^ (4 * arrow 2 2 (2 * n + 3)) := ten_pow_le_two_pow_four_mul _
      _ ≤ 2 ^ (2 ^ arrow 2 2 (2 * n + 3)) :=
          Nat.pow_le_pow_right (by norm_num) (four_mul_le_two_pow _ hbig)
      _ = arrow 2 2 (2 * n + 3 + 2) := (arrow_two_two_add_two (2 * n + 3)).symm
      _ = arrow 2 2 (2 * (n + 1) + 3) := by congr 1

/-- The giggol, `10↑↑100`, is below the Lavrov–Lee–Mackey bound `2↑↑(2↑↑(2↑↑9))`: a tower of 203
twos already contains the giggol, and the bound's height is far larger than 203. -/
@[googol_edge]
theorem giggol_lt_lavrovBound : giggol < lavrovBound := by
  have h1 : arrow 10 2 100 ≤ arrow 2 2 (2 * 100 + 3) := arrow_ten_two_le_arrow_two_two 100
  have hBig : (203 : ℕ) < arrow 2 2 9 := by
    calc 203 < 2 ^ 8 := by norm_num
      _ ≤ 2 ^ arrow 2 2 8 := Nat.pow_le_pow_right (by norm_num) (le_arrow_two_two 8)
      _ = arrow 2 2 9 := (arrow_two_two_succ 8).symm
  have h2 : arrow 2 2 (2 * 100 + 3) < arrow 2 2 (arrow 2 2 (arrow 2 2 9)) := by
    apply arrow_two_two_strictMono
    calc 2 * 100 + 3 = 203 := by norm_num
      _ ≤ arrow 2 2 203 := le_arrow_two_two 203
      _ < arrow 2 2 (arrow 2 2 9) := arrow_two_two_strictMono hBig
  exact Nat.cast_lt.mpr (h1.trans_lt h2)

end Googology