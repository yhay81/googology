import Googology.Catalog.BowersArrays
import Googology.Catalog.TreeIterations
import Googology.Notation.ColouredOpening

/-!
# Tree numbers above Bowers's named arrays

Unlabelled trees stand for the ordinals below ε₀, and a sequence of trees can follow any descent of
ordinals that fits the size budget. Linear arrays need only ordinals up to about ω ^ ω ^ ω. Hence
Kruskal's weak tree function passes the goobolplex already at budget seven. Three colours reach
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

private theorem goobolplex_lt_weakTree_seven : goobolplex < weakTree 7 := by
  obtain ⟨e, he, run⟩ := Code.exists_long_run
  rw [show e = 8 + (e - 8) by omega] at run
  obtain ⟨T, size, bad⟩ := run.toFin
  rw [goobolplex_eq]
  refine lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_supOf (m := e - 8)
    ⟨fun i => (T i).toTree 0, size, fun i j hij emb => bad i j hij (Code.exists_isHom emb)⟩)

/-- After seven small trees with a red or a blue vertex use green trees only. Read a green tree as
an ordinal below ε₀, where a root with branches a, b, … stands for ω ^ a + ω ^ b + …. An embedding
never lowers this value, so the sequence may follow any decreasing sequence of ordinals that fits
the size budget. When an exponent is lowered, the budget decides how many copies of the smaller
term replace the old one. This repeats the recursion of linear arrays, with one power of ω for each
further entry. Three branches that are paths of four vertices, each worth ω ^ ω ^ ω, are enough for
a first budget, for the goobol, and for an array with that many tens. -/
@[googol_edge]
theorem goobolplex_lt_tree_three : goobolplex < tree 3 := by
  obtain ⟨e, he, T, member, bad⟩ := Code.exists_long_run
  rw [goobolplex_eq]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (le_supOf (m := e - 1)
    (ColouredOpening.admissible (fun i hi he => (member i hi he).1) bad))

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
on. The value tree(7) is already above the goobolplex, by the same sequence of green trees that
`goobolplex_lt_tree_three` uses after its first seven trees. -/
@[googol_edge]
theorem goobolplex_lt_goucherTreeBound : goobolplex < goucherTreeBound := by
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
      exact ((zero_le.trans_lt goobolplex_lt_weakTree_seven).trans_le (step ih)).ne'
  refine goobolplex_lt_weakTree_seven.trans_le ?_
  rw [goucherTreeBound, Function.iterate_succ_apply']
  exact step (nonzero 4)

end Googology
