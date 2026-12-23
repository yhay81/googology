import Googology.Notation.DiagonalScale
import Googology.Catalog.Ackermann
import Googology.Catalog.CubeRamsey
import Googology.Catalog.Goodstein
import Googology.Catalog.Graham

/-!
# One scale for the functions

Tetration and pentation, the Ackermann diagonals, Graham's sequence and the Löb–Wainer levels form
one chain. Each of these edges joins neighbours in the order of growth and holds from the least
possible threshold on.
-/

namespace Googology

open DiagonalScale

/-- Two more steps pay for base three, and 2↑↑↑ takes far more than two. At three,
3↑↑3 = 7625597484987 is still above 2↑↑↑3 = 65536. -/
@[googol_edge] theorem tetr3_le_binaryPentation : Fn.LeFrom 4 tetr3 binaryPentation :=
  fun _ hn => Nat.cast_le.mpr (tetration_le_binaryPentation hn)

/-- The same three arrows with a larger base. -/
@[googol_edge] theorem binaryPentation_le_pent3 : Fn.LeFrom 0 binaryPentation pent3 :=
  fun n _ => Nat.cast_le.mpr (ArrowBases.arrow_base_mono le_rfl (by decide) 3 n)

/-- A(n, n) is 2 ↑ⁿ⁻² (n + 3) − 3, which has three arrows from n = 5 on. At four it has two, and
A(4, 4) = 2↑↑7 − 3 is below 3↑↑↑4. -/
@[googol_edge] theorem pent3_le_ackermann : Fn.LeFrom 5 pent3 ackermann :=
  fun _ hn => Nat.cast_le.mpr (pentation_le_ack hn)

/-- Level ω at n iterates the finite level n − 1, which is at least 2 ↑ⁿ⁻², and two iterations
already pass A(n, n). At one, A(1, 1) = 3 is above f_ω(1) = 2. -/
@[googol_edge] theorem ackermann_le_wainerOmega : Fn.LeFrom 2 ackermann wainerOmega :=
  fun _ hn => Nat.cast_le.mpr (ack_le_block hn)

/-- Level ω at n is at most half of 3 ↑ⁿ⁻¹ 2n, and n ↑ⁿ n is n ↑ⁿ⁻¹ of a much larger argument.
At two, f_ω(2) = 8 is above 2 ↑↑ 2 = 4. -/
@[googol_edge] theorem wainerOmega_le_ackermannNumber :
    Fn.LeFrom 3 wainerOmega ackermannNumber :=
  fun _ hn => Nat.cast_le.mpr (block_le_diagonal hn)

/-- Changing the base from n to three costs n steps of the right argument, so n ↑ⁿ n is at most
3 ↑ⁿ⁺¹ 3. Graham's sequence uses at least n + 3 arrows at n. -/
@[googol_edge] theorem ackermannNumber_le_grahamG : Fn.LeFrom 0 ackermannNumber grahamG :=
  fun n _ => Nat.cast_le.mpr (diagonal_le_grahamSeq n)

/-- Both sides iterate a diagonal n times. Graham's sequence starts at four and level ω + 1 at n,
so five is the first argument at which the second one has the lead, and it keeps the lead. At
n ≤ 4 the order is the opposite one, because f_ω(x) ≤ 3 ↑ˣ 3. -/
@[googol_edge] theorem grahamG_le_wainerOmegaSucc : Fn.LeFrom 5 grahamG wainerOmegaSucc :=
  fun n hn => Nat.cast_le.mpr (grahamSeq_lt_iterate_block hn n).le

/-- Level ω² at n is level ω·n at n, and higher levels give larger values. -/
@[googol_edge] theorem wainerOmegaSucc_le_omegaSquared :
    Fn.LeFrom 0 wainerOmegaSucc wainerOmegaSquared :=
  fun n _ => Nat.cast_le.mpr (rise_block_le_diagonal n)

/-! ## Growth -/

/-- The base, the arrow count and the right argument all grow. -/
@[googol_edge] theorem ackermannNumber_strictMono : StrictMono ackermannNumber :=
  fun _ _ h => Nat.cast_lt.mpr (diagonal_strict h)

/-- Raising the number of iterations and the starting point both raise the value. -/
@[googol_edge] theorem wainerOmega_strictMono : StrictMono wainerOmega :=
  fun _ _ h => Nat.cast_lt.mpr ((inflating_block 1).strict h)

@[googol_edge] theorem wainerOmegaSucc_strictMono : StrictMono wainerOmegaSucc :=
  fun _ _ h => Nat.cast_lt.mpr (((inflating_block 1).rise 1).strict h)

@[googol_edge] theorem wainerOmegaSquared_strictMono : StrictMono wainerOmegaSquared :=
  fun _ _ h => Nat.cast_lt.mpr (block_diagonal_strict h)

end Googology
