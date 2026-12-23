import Googology.Notation.CombTree
import Googology.Notation.TreeDescent
import Mathlib.Tactic.FinCases

/-!
# From one colour to three

A tree with a vertex that is not green embeds in no green tree. With three colours, seven small
trees of this kind fill the first seven positions of a sequence: a red vertex, a blue pair, a blue
vertex with two green children, and four green stars, in which the blue leaves or the vertices
become fewer. From position eight on all trees are green, so the sequence goes on like one for
Kruskal's weak tree function with a starting budget of eight vertices.
-/

namespace Googology.ColouredOpening

open CombTree

private theorem spider_not_embeds_green {n x : ℕ} {label : ℕ → Fin 3} (hx : x < n + 1)
    (hl : label x ≠ 0) (t : Code) : ¬ (spider n label).Embeds (t.toTree 0) := by
  rintro ⟨f, colors, _⟩
  have key := colors ((Finset.range (n + 1)).equivFin ⟨x, Finset.mem_range.mpr hx⟩)
  change 0 = label ((Finset.range (n + 1)).equivFin.symm ((Finset.range (n + 1)).equivFin _)) at key
  rw [Equiv.symm_apply_apply] at key
  exact hl key.symm

/-- The first seven trees. -/
noncomputable def opening : Fin 7 → LabelledTree 3 :=
  ![spider 0 fun _ => 2, spider 1 fun _ => 1, spider 2 rootLabel, spider 3 (starLabel 3),
    spider 4 (starLabel 2), spider 3 (starLabel 2), spider 6 (starLabel 1)]

private theorem size_opening (i : Fin 7) : (opening i).size ≤ i.val + 1 := by
  fin_cases i <;> exact (Finset.card_range _).trans_le (by decide)

private theorem opening_not_embeds_green (i : Fin 7) (t : Code) :
    ¬ (opening i).Embeds (t.toTree 0) := by
  fin_cases i
  · exact spider_not_embeds_green (x := 0) (label := fun _ => 2) (by decide) (by decide) t
  · exact spider_not_embeds_green (n := 1) (x := 0) (label := fun _ => 1) (by decide) (by decide) t
  · exact spider_not_embeds_green (n := 2) (x := 0) (label := rootLabel) (by decide) (by decide) t
  all_goals exact spider_not_embeds_green (x := 1) (by decide) (by decide) t

private theorem opening_bad {i j : Fin 7} (hij : i < j) : ¬ (opening i).Embeds (opening j) := by
  have red {n : ℕ} {label : ℕ → Fin 3} (h : ∀ x, label x ≠ 2) :
      ¬ (spider 0 fun _ => 2).Embeds (spider n label) := not_red_embeds fun _ => h _
  have star (b x : ℕ) : starLabel b x ≠ 2 := by unfold starLabel; split_ifs <;> decide
  have blue {n n' b b' : ℕ} (hb : b ≤ n) (h : b' < b) :
      ¬ (spider n (starLabel b)).Embeds (spider n' (starLabel b')) := fun emb =>
    (blue_le_of_star_embeds hb emb).not_gt h
  have shrink : ¬ (spider 4 (starLabel 2)).Embeds (spider 3 (starLabel 2)) := fun emb => by
    have : (Finset.range 5).card ≤ (Finset.range 4).card := size_le_of_embeds emb
    simp at this
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact red (n := 1) (label := fun _ => 1) (fun _ => by decide)
    | exact red (fun x => by unfold rootLabel; split_ifs <;> decide)
    | exact red (star _)
    | exact not_pair_embeds_root
    | exact not_pair_embeds_star (by decide)
    | exact not_root_embeds_star
    | exact blue (by decide) (by decide)
    | exact shrink

/-- A sequence of unlabelled trees that starts with eight vertices can be put behind the opening. -/
theorem admissible {T : ℕ → Code} {e : ℕ} (size : ∀ i, 8 ≤ i → i < e → (T i).size ≤ i)
    (bad : ∀ i j, 8 ≤ i → i < j → j < e → ¬ ∃ f, (T i).IsHom (T j) f) :
    LabelledTree.Admissible 3 (e - 1) := by
  refine ⟨fun i => if h : i.val < 7 then opening ⟨i, h⟩ else (T (i.val + 1)).toTree 0,
    fun i => ?_, fun i j hij => ?_⟩
  · have := i.isLt
    dsimp only
    split_ifs with h
    · exact size_opening _
    · exact size _ (by omega) (by omega)
  · have := j.isLt
    have hij : i.val < j.val := hij
    dsimp only
    split_ifs with h h' h'
    · exact opening_bad hij
    · exact opening_not_embeds_green _ _
    · omega
    · exact fun emb => bad _ _ (by omega) (by omega) (by omega) (Code.exists_isHom emb)

end Googology.ColouredOpening
