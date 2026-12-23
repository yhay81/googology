import Googology.Notation.LabelledTree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# Unlabelled trees avoiding a tree with three vertices

There are two rooted trees with three vertices, the path and the cherry, which is a root with two
leaves. A tree avoiding the path has all its vertices directly under the root. A tree avoiding the
cherry is itself a path. Within either family, a tree embeds into every tree that is at least as
large. So once a tree with three vertices has appeared in a bad sequence, sizes strictly decrease.

The order-theoretic facts are stated for arbitrary finite meet-semilattices, which keeps the
ancestry order apart from the usual order on vertex numbers.
-/

namespace Googology
namespace SmallTree

/-- An injection preserving binary meets. -/
def MeetEmbeds (α β : Type*) [SemilatticeInf α] [SemilatticeInf β] : Prop :=
  ∃ f : α ↪ β, ∀ x y, f (x ⊓ y) = f x ⊓ f y

/-- Every two elements are comparable. -/
def IsPath (α : Type*) [SemilatticeInf α] : Prop := ∀ x y : α, x ≤ y ∨ y ≤ x

/-- Every two distinct elements meet in the same element, the root. -/
def IsStar (α : Type*) [SemilatticeInf α] : Prop := ∃ r : α, ∀ x y, x ≠ y → x ⊓ y = r

section Order

variable {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]

/-- The increasing enumeration of a finite path. -/
theorem IsPath.enumerate [Fintype α] (h : IsPath α) {n : ℕ} (hn : Fintype.card α = n) :
    Nonempty (Fin n ≃o α) := by
  classical
  let : LinearOrder α :=
    { (inferInstance : PartialOrder α) with
      le_total := fun x y => h x y
      toDecidableLE := Classical.decRel _
      min_def := fun x y => by
        split_ifs with hxy
        · exact inf_eq_left.mpr hxy
        · exact inf_eq_right.mpr ((h x y).resolve_left hxy) }
  exact ⟨Fintype.orderIsoFinOfCardEq α hn⟩

/-- A path embeds along any strictly increasing sequence of the same length. -/
theorem IsPath.meetEmbeds [Fintype α] (h : IsPath α) {n : ℕ} (hn : Fintype.card α = n)
    (g : Fin n → β) (hg : StrictMono g) : MeetEmbeds α β := by
  obtain ⟨e⟩ := h.enumerate hn
  have mono : Monotone fun x => g (e.symm x) := hg.monotone.comp e.symm.monotone
  refine ⟨⟨fun x => g (e.symm x), hg.injective.comp e.symm.injective⟩, fun x y => ?_⟩
  change g (e.symm (x ⊓ y)) = g (e.symm x) ⊓ g (e.symm y)
  rcases h x y with hxy | hxy
  · rw [inf_eq_left.mpr hxy, inf_eq_left.mpr (mono hxy)]
  · rw [inf_eq_right.mpr hxy, inf_eq_right.mpr (mono hxy)]

/-- A path with three elements embeds along any strictly increasing triple. -/
theorem IsPath.meetEmbeds_triple [Fintype α] (h : IsPath α) (hα : Fintype.card α = 3)
    {x y z : β} (hxy : x < y) (hyz : y < z) : MeetEmbeds α β := by
  refine h.meetEmbeds hα ![x, y, z] (Fin.strictMono_iff_lt_succ.mpr fun i => ?_)
  fin_cases i
  · exact hxy
  · exact hyz

theorem IsPath.meetEmbeds_of_card_le [Fintype α] [Fintype β] (hα : IsPath α) (hβ : IsPath β)
    (h : Fintype.card α ≤ Fintype.card β) : MeetEmbeds α β := by
  obtain ⟨e⟩ := hβ.enumerate rfl
  exact hα.meetEmbeds rfl (fun i => e (i.castLE h))
    (e.strictMono.comp (Fin.strictMono_castLE h))

theorem IsStar.meetEmbeds_of_card_le [Fintype α] [Fintype β] (hα : IsStar α) (hβ : IsStar β)
    (h : Fintype.card α ≤ Fintype.card β) : MeetEmbeds α β := by
  classical
  obtain ⟨r, hr⟩ := hα
  obtain ⟨s, hs⟩ := hβ
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  let f : α ↪ β := g.trans (Equiv.swap (g r) s).toEmbedding
  have root : f r = s := Equiv.swap_apply_left _ _
  refine ⟨f, fun x y => ?_⟩
  by_cases hxy : x = y
  · rw [hxy, inf_idem, inf_idem]
  · rw [hr x y hxy, hs _ _ (f.injective.ne hxy), root]

/-- Without a strictly increasing triple, everything lies directly over the root. -/
theorem isStar_of_no_triple [Fintype α] [Nonempty α] (h : ∀ x y z : α, x < y → ¬ y < z) :
    IsStar α := by
  let r : α := Finset.univ.inf' Finset.univ_nonempty id
  have least (x : α) : r ≤ x := Finset.inf'_le id (Finset.mem_univ x)
  refine ⟨r, fun x y hxy => ?_⟩
  by_contra hne
  have low : r < x ⊓ y := (least _).lt_of_ne' hne
  by_cases hx : x ⊓ y = x
  · exact h _ _ _ low (inf_le_right.lt_of_ne fun hy => hxy (hx.symm.trans hy))
  · exact h _ _ _ low (inf_le_left.lt_of_ne hx)

/-- A cherry embeds wherever there are two incomparable elements. -/
theorem meetEmbeds_of_incomparable [Fintype α] (hα : Fintype.card α = 3) (h : ¬ IsPath α)
    (h' : ¬ IsPath β) : MeetEmbeds α β := by
  classical
  simp only [IsPath, not_forall, not_or] at h h'
  obtain ⟨x, y, hxy, hyx⟩ := h
  obtain ⟨u, v, huv, hvu⟩ := h'
  have nxy : x ≠ y := fun e => hxy e.le
  have nx : x ⊓ y ≠ x := fun e => hxy (inf_eq_left.mp e)
  have ny : x ⊓ y ≠ y := fun e => hyx (inf_eq_right.mp e)
  have nuv : u ≠ v := fun e => huv e.le
  have nu : u ⊓ v ≠ u := fun e => huv (inf_eq_left.mp e)
  have nv : u ⊓ v ≠ v := fun e => hvu (inf_eq_right.mp e)
  have cases₃ (z : α) : z = x ⊓ y ∨ z = x ∨ z = y := by
    have all : ({x ⊓ y, x, y} : Finset α) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hα]; exact Finset.card_eq_three.mpr ⟨_, _, _, nx, ny, nxy, rfl⟩)
    have mem := Finset.mem_univ z
    simpa [← all] using mem
  let f (z : α) : β := if z = x then u else if z = y then v else u ⊓ v
  have fx : f x = u := ite_eq_left rfl
  have fy : f y = v := by simp [f, nxy.symm]
  have fm : f (x ⊓ y) = u ⊓ v := by simp [f, nx, ny]
  refine ⟨⟨f, fun a b hab => ?_⟩, fun a b => ?_⟩
  · rcases cases₃ a with rfl | rfl | rfl <;> rcases cases₃ b with rfl | rfl | rfl <;>
      simp_all [eq_comm]
  · change f (a ⊓ b) = f a ⊓ f b
    rcases cases₃ a with ha | ha | ha <;> rcases cases₃ b with hb | hb | hb <;> rw [ha, hb] <;>
      simp only [fx, fy, fm, inf_idem, inf_left_idem, inf_comm, inf_left_comm]

end Order

/-- With one possible label, preserving labels is automatic. -/
theorem embeds_of_meetEmbeds {S T : LabelledTree 1}
    (h : @MeetEmbeds (Fin S.size) (Fin T.size) S.ancestry T.ancestry) : S.Embeds T := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun _ => Subsingleton.elim _ _, hf⟩

/-- Two trees that both avoid a given tree with three vertices are comparable by size. -/
theorem embeds_of_avoid {R S T : LabelledTree 1} (hR : R.size = 3)
    (hS : ¬ R.Embeds S) (hT : ¬ R.Embeds T) (h : S.size ≤ T.size) : S.Embeds T := by
  let := R.ancestry
  have card (U : LabelledTree 1) : Fintype.card (Fin U.size) = U.size := Fintype.card_fin _
  have cardLe : Fintype.card (Fin S.size) ≤ Fintype.card (Fin T.size) := by rwa [card, card]
  apply embeds_of_meetEmbeds
  by_cases path : @IsPath (Fin R.size) R.ancestry
  · have star (U : LabelledTree 1) (hU : ¬ R.Embeds U) : @IsStar (Fin U.size) U.ancestry := by
      let := U.ancestry
      have : Nonempty (Fin U.size) := ⟨⟨0, U.inhabited⟩⟩
      apply isStar_of_no_triple
      exact fun x y z hxy hyz =>
        hU (embeds_of_meetEmbeds (path.meetEmbeds_triple ((card R).trans hR) hxy hyz))
    exact @IsStar.meetEmbeds_of_card_le _ _ S.ancestry T.ancestry _ _ (star S hS) (star T hT) cardLe
  · have linear (U : LabelledTree 1) (hU : ¬ R.Embeds U) : @IsPath (Fin U.size) U.ancestry := by
      by_contra hp
      exact hU (embeds_of_meetEmbeds
        (@meetEmbeds_of_incomparable _ _ R.ancestry U.ancestry _ ((card R).trans hR) path hp))
    exact @IsPath.meetEmbeds_of_card_le _ _ S.ancestry T.ancestry _ _ (linear S hS) (linear T hT)
      cardLe

/-- The root 0 with the two leaves 1 and 2. -/
def cherry : LabelledTree 1 where
  size := 3
  inhabited := by decide
  ancestry :=
    { le := fun x y => x = 0 ∨ x = y
      lt := fun x y => x = 0 ∧ y ≠ 0
      lt_iff_le_not_ge := by decide
      le_refl := by decide
      le_trans := by decide
      le_antisymm := by decide
      inf := fun x y => if x = y then x else 0
      inf_le_left := by decide
      inf_le_right := by decide
      le_inf := by decide }
  ancestors_linear := by
    change ∀ x y z : Fin 3, x = 0 ∨ x = z → y = 0 ∨ y = z → (x = 0 ∨ x = y) ∨ (y = 0 ∨ y = x)
    decide
  label := fun _ => 0

/-- The two leaves of a cherry are incomparable, so it is not part of a path. -/
theorem cherry_not_embeds_chain (n : ℕ) : ¬ cherry.Embeds (.chain n 0) := by
  rintro ⟨f, _, meets⟩
  have meet : f (0 : Fin 3) = f (1 : Fin 3) ⊓ f (2 : Fin 3) := meets (1 : Fin 3) (2 : Fin 3)
  rcases min_choice (f (1 : Fin 3)) (f (2 : Fin 3)) with h | h
  · exact absurd (f.injective (meet.trans h)) (by decide : (0 : Fin 3) ≠ 1)
  · exact absurd (f.injective (meet.trans h)) (by decide : (0 : Fin 3) ≠ 2)

end SmallTree
end Googology
