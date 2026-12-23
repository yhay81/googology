import Googology.Catalog.BowersArrays
import Googology.Catalog.Fish
import Googology.Catalog.TreeIterations
import Googology.Notation.ColouredOpening
import Googology.Notation.FishDescent

/-!
# Tree numbers above Bowers's named arrays and Fish's third number

Unlabelled trees stand for the ordinals below ε₀, and a sequence of trees can follow any descent of
ordinals that fits the size budget. Linear arrays need only ordinals up to about ω ^ ω ^ ω. Hence
Kruskal's weak tree function passes the goobolplex already at budget seven. Fish's third number
needs ordinals up to about ω ^ (ω ^ (ω + 1) · 64), and the same budget suffices. Three colours reach
that budget after seven small trees.
-/

namespace Googology

open LinearArray LinearArray.Order

private theorem goobolplex_eq : goobolplex =
    (run 10 (List.replicate (run 10 (List.replicate 98 9) 10 - 2) 9) 10 : ℕ) := by
  have h : goobol.toNat = run 10 (List.replicate 98 9) 10 := by
    change value 10 10 (List.replicate 98 10) = _
    rw [value_eq_run, List.map_replicate]
  rw [goobolplex, h, value_eq_run, List.map_replicate]

/-- A sequence of unlabelled trees that starts with eight vertices is one for budget seven. -/
private theorem lt_weakTree_seven {n : ℕ} (h : ∃ e, n + 11 ≤ e ∧
    BadRun Code.size (fun s t => ∃ f, Code.IsHom s t f) (fun _ => True) 8 e) :
    (n : Num) < weakTree 7 := by
  obtain ⟨e, he, run⟩ := h
  rw [show e = 8 + (e - 8) by omega] at run
  obtain ⟨T, size, bad⟩ := run.toFin
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_supOf (m := e - 8)
    ⟨fun i => (T i).toTree 0, size, fun i j hij emb => bad i j hij (Code.exists_isHom emb)⟩)

/-- Seven small trees with a red or a blue vertex come before such a sequence. -/
private theorem lt_tree_three {n : ℕ} (h : ∃ e, n + 11 ≤ e ∧
    BadRun Code.size (fun s t => ∃ f, Code.IsHom s t f) (fun _ => True) 8 e) :
    (n : Num) < tree 3 := by
  obtain ⟨e, he, T, member, bad⟩ := h
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_supOf (m := e - 1)
    (ColouredOpening.admissible (fun i hi he => (member i hi he).1) bad))

/-- After seven small trees with a red or a blue vertex use green trees only. Read a green tree as
an ordinal below ε₀, where a root with branches a, b, … stands for ω ^ a + ω ^ b + …. An embedding
never lowers this value, so the sequence may follow any decreasing sequence of ordinals that fits
the size budget. When an exponent is lowered, the budget decides how many copies of the smaller
term replace the old one. This repeats the recursion of linear arrays, with one power of ω for each
further entry. Three branches that are paths of four vertices, each worth ω ^ ω ^ ω, are enough for
a first budget, for the goobol, and for an array with that many tens. -/
@[googol_edge]
theorem goobolplex_lt_tree_three : goobolplex < tree 3 := by
  rw [goobolplex_eq]
  exact lt_tree_three Code.exists_long_run

/-- Fish's transformations act on functions, and each of them adds one branch to the exponent of ω
that stands for a function. The first row adds a single vertex, which stands for 1. A star iterates
as often as the argument says, so it raises the exponent of the added branch by one, and row n adds
ω ^ n. The transformation ss(1) takes the row from the argument and adds ω ^ ω, and its star ss(2)
adds ω ^ (ω + 1). Hence 63 applications of ss(2) and the final iteration fit into a branch with 256
vertices. The green trees start with a single branch for ω ^ (ω ^ (ω · 2) + 1), which has only seven
vertices, and a few trades make room for the branch with 256. -/
@[googol_edge]
theorem fishThree_lt_tree_three : fishThree < tree 3 :=
  lt_tree_three Code.exists_run_fish

/-! ## The iterated bounds -/

/-- Iterating a function that sends every number from `low` on to at least `high` ends at `high` or
above, unless there is nothing to iterate. -/
private theorem le_iterateLength {f : Fn} {low : ℕ} {high start times : Num}
    (hf : ∀ n, low ≤ n → high ≤ f n) (hl : (low : Num) ≤ high) (hs : (low : Num) ≤ start)
    (ht : times ≠ 0) : high ≤ iterateLength f times start := by
  cases times using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => ht (congrArg Nat.cast h))
    let step : Num → Num := ENat.recTopCoe (C := fun _ => Num) ⊤ f
    have once {x : Num} (hx : (low : Num) ≤ x) : high ≤ step x := by
      cases x using ENat.recTopCoe with
      | top => exact le_top
      | coe n => exact hf n (Nat.cast_le.mp hx)
    have stay (n : ℕ) : (low : Num) ≤ step^[n] start := by
      induction n with
      | zero => exact hs
      | succ n ih => rw [Function.iterate_succ_apply']; exact hl.trans (once ih)
    change high ≤ step^[k + 1] start
    rw [Function.iterate_succ_apply']
    exact once (stay k)

/-- Each of the five outer steps applies the weak tree function at least once to a number from seven
on. -/
private theorem weakTree_seven_le_goucherTreeBound : weakTree 7 ≤ goucherTreeBound := by
  have seven : ((7 : ℕ) : Num) ≤ weakTree 7 :=
    (by decide : (7 : ℕ∞) ≤ 844424930131960).trans
      (weakTree_three_lower.trans (weakTree_mono (by decide)))
  have step {x : Num} (hx : x ≠ 0) : weakTree 7 ≤ iterateLength weakTree x 7 :=
    le_iterateLength (low := 7) (fun _ hn => weakTree_mono hn) seven le_rfl hx
  have nonzero (n : ℕ) : (fun x => iterateLength weakTree x 7)^[n] 8 ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (((by decide : (0 : Num) < (7 : ℕ)).trans_le seven).trans_le (step ih)).ne'
  rw [goucherTreeBound, Function.iterate_succ_apply']
  exact step (nonzero 4)

/-- The value tree(7) is already above the goobolplex, by the same sequence of green trees that
`goobolplex_lt_tree_three` uses after its first seven trees. Goucher's bound applies the weak tree
function to numbers from seven on. -/
@[googol_edge]
theorem goobolplex_lt_goucherTreeBound : goobolplex < goucherTreeBound := by
  rw [goobolplex_eq]
  exact (lt_weakTree_seven Code.exists_long_run).trans_le weakTree_seven_le_goucherTreeBound

/-- The green trees that `fishThree_lt_tree_three` uses after its first seven trees fit budget seven
of the weak tree function, and Goucher's bound applies that function to numbers from seven on. -/
@[googol_edge]
theorem fishThree_lt_goucherTreeBound : fishThree < goucherTreeBound :=
  (lt_weakTree_seven Code.exists_run_fish).trans_le weakTree_seven_le_goucherTreeBound

end Googology
