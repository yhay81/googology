import Googology.Catalog.WeakTree

/-!
# The weak tree function grows past two at three vertices of slack

`weakTree 1` is 2, witnessed by a two-vertex chain followed by a singleton. With three
vertices of slack, a three-term sequence of descending chains of sizes 4, 3 and 1 is
admissible, so `weakTree 3 ≥ 3` and therefore `weakTree 1 < weakTree 3`.
-/

namespace Googology

@[googol_edge]
theorem weakTree_one_lt_three : weakTree 1 < weakTree 3 := by
  have hthree : ((3 : ℕ) : ℕ∞) ≤ weakTree 3 := by
    apply le_supOf
    let T : Fin 3 → LabelledTree 1 := ![.chain 3 0, .chain 2 0, .singleton 0]
    refine ⟨T, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j hij
      rintro ⟨f, _⟩
      have hs := Fin.le_of_embedding f
      fin_cases i <;> fin_cases j <;> simp_all [T, LabelledTree.chain]
  rw [weakTree_one]
  exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hthree

end Googology
