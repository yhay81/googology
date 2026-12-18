import Googology.Notation.GoucherTree

/-!
# The four opening chains for Goucher's bound

With 2 red, 0 blue and 1 green, the chains in root-to-leaf order are
R, BB, BGG and GGGB. Every later slot avoids all four.
-/

namespace Googology.Goucher

private def paint (i r : ℕ) : Fin 3 :=
  if i = 0 then 2 else if i = 1 ∨ i = 2 ∧ r = 0 ∨ i = 3 ∧ r = 3 then 0 else 1

private def opening (i : Fin 4) : LabelledTree 3 :=
  { LabelledTree.chain i.val (0 : Fin 3) with label := fun r => paint i.val r.val }

/-- An embedding of a chain sends the indices to strict ancestors in order. -/
private theorem track {i : Fin 4} {Y : LabelledTree 3} (e : (opening i).Embeds Y) :
    ∃ f : Fin (i.val + 1) → Fin Y.size,
      (∀ r, Y.label (f r) = paint i.val r.val) ∧
      ∀ r s, r < s → Y.ancestry.le (f r) (f s) ∧ f r ≠ f s := by
  obtain ⟨f, lab, inf⟩ := e
  refine ⟨f, lab, fun r s h => ⟨?_, f.injective.ne h.ne⟩⟩
  have step : (opening i).ancestry.inf r s = r :=
    (@inf_eq_left _ (opening i).ancestry r s).mpr h.le
  apply (@inf_eq_left _ Y.ancestry (f r) (f s)).mp
  exact (inf r s).symm.trans (congrArg f step)

private theorem opening_bad (i j : Fin 4) (h : i < j) :
    ¬ (opening i).Embeds (opening j) := by
  intro e
  obtain ⟨f, lab, order⟩ := track e
  change ∀ r, paint j.val (f r).val = paint i.val r.val at lab
  let r : Fin (i.val + 1) := ⟨0, by omega⟩
  by_cases hi : i = 0
  · have noRed : ∀ k : Fin 4, 0 < k → ∀ x : Fin (k.val + 1), paint k.val x.val ≠ 2 :=
      by decide
    subst i
    exact noRed j h (f r) (lab r)
  let s : Fin (i.val + 1) := ⟨1, by omega⟩
  obtain ⟨le, ne⟩ := order r s (show 0 < (1 : ℕ) by decide)
  have lt : f r < f s := lt_of_le_of_ne le ne
  have clash : ∀ k l : Fin 4, k ≠ 0 → k < l →
      ∀ x y : Fin (l.val + 1), x < y →
        paint l.val x.val = paint k.val 0 → paint l.val y.val ≠ paint k.val 1 := by decide
  exact clash i j hi h (f r) (f s) lt (lab r) (lab s)

section
variable {d a b : ℕ} {X : LabelledTree 1}

/-- Every strict ancestor of a blue vertex is a spine vertex. -/
private theorem above_blue {u v : V d a b X.size} (blue : color v = 0)
    (lt : ancestor X u v ∧ u ≠ v) : ∃ k, u = V.spine k := by
  cases v <;> simp [color] at blue
  cases u <;> simp_all [ancestor]

/-- A strict descendant of a blue vertex is a terminal tip. -/
private theorem below_blue {u v z : V d a b X.size} (blue : color u = 0)
    (uv : ancestor X u v ∧ u ≠ v) (vz : ancestor X v z ∧ v ≠ z) : False := by
  cases u <;> simp [color] at blue
  cases v <;> simp [ancestor] at uv
  cases z <;> simp [ancestor] at vz

private theorem opening_slot (i : Fin 4) (hd : d ≤ 1) :
    ¬ (opening i).Embeds (slot d a b X) := by
  intro e
  obtain ⟨f, lab, order⟩ := track e
  let g := (vertex d a b X) ∘ f
  have label (r) : color (g r) = paint i.val r.val := lab r
  have path (r s) (h : r < s) : ancestor X (g r) (g s) ∧ g r ≠ g s :=
    ⟨(order r s h).1, (vertex d a b X).injective.ne (order r s h).2⟩
  let w : Fin (i.val + 1) := ⟨0, by omega⟩
  by_cases h0 : i.val = 0
  · have red : color (g w) = 2 := by simp [label, w, paint, h0]
    cases hg : g w <;> simp [hg, color] at red
  let x : Fin (i.val + 1) := ⟨1, by omega⟩
  have wx := path w x (show (0 : ℕ) < 1 by decide)
  by_cases h1 : i.val = 1
  · have blue : color (g x) = 0 := by simp [label, x, paint, h1]
    obtain ⟨k, hk⟩ := above_blue blue wx
    have first : color (g w) = 0 := by simp [label, w, paint, h1]
    rw [hk] at first
    simp [color] at first
  let y : Fin (i.val + 1) := ⟨2, by omega⟩
  have xy := path x y (show (1 : ℕ) < 2 by decide)
  by_cases h2 : i.val = 2
  · have blue : color (g w) = 0 := by simp [label, w, paint, h2]
    exact below_blue blue wx xy
  have h3 : i.val = 3 := by omega
  let z : Fin (i.val + 1) := ⟨3, by omega⟩
  have blue : color (g z) = 0 := by simp [label, z, paint, h3]
  obtain ⟨k, hk⟩ := above_blue blue (path w z (show (0 : ℕ) < 3 by decide))
  obtain ⟨l, hl⟩ := above_blue blue (path x z (show (1 : ℕ) < 3 by decide))
  obtain ⟨m, hm⟩ := above_blue blue (path y z (show (2 : ℕ) < 3 by decide))
  rw [hk, hl] at wx
  rw [hl, hm] at xy
  simp only [ancestor, ne_eq, V.spine.injEq] at wx xy
  omega

end

theorem «prefix» : ∃ T : Fin 4 → LabelledTree 3,
    (∀ i, (T i).size ≤ i.val + 1) ∧
    (∀ i j, i < j → ¬ (T i).Embeds (T j)) ∧
    (∀ i (d a b : ℕ) (X : LabelledTree 1), d ≤ 1 → ¬ (T i).Embeds (slot d a b X)) :=
  ⟨opening, fun _ => le_rfl, opening_bad, fun i _ _ _ _ hd => opening_slot i hd⟩

end Googology.Goucher
