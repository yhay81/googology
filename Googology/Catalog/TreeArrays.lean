import Googology.Catalog.BowersArrays
import Googology.Catalog.Trees
import Googology.Notation.ColouredOpening

/-!
# Tree numbers above Bowers's named arrays

Unlabelled trees stand for the ordinals below ε₀, and a sequence of trees can follow any descent of
ordinals that fits the size budget. Linear arrays need only ordinals up to about ω ^ ω ^ ω. Three
colours leave enough room for this after seven small trees.
-/

namespace Googology

open LinearArray LinearArray.Order

private theorem goobolplex_eq : goobolplex =
    (run 10 (List.replicate (run 10 (List.replicate 98 9) 10 - 2) 9) 10 : ℕ) := by
  have h : goobol.toNat = run 10 (List.replicate 98 9) 10 := by
    change value 10 10 (List.replicate 98 10) = _
    rw [value_eq_run, List.map_replicate]
  rw [goobolplex, h, value_eq_run, List.map_replicate]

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

end Googology
