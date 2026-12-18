import Googology.Notation.GoucherTree
import Mathlib.Data.Fin.Pigeonhole

/-!
# Comparing the trees in a Goucher stage

A blue vertex must enter another blue vertex. A green vertex below a
blue one must enter a tip, and a green ancestor of a blue vertex must
enter the spine. When the three counts agree, these injections exhaust
all the vertices outside the payload.
-/

namespace Googology.Goucher

private theorem restrict {α β : Type} {m n : ℕ} (f : α ↪ β)
    (s : Fin m → α) (t : Fin n → β) (inj : Function.Injective s)
    (images : ∀ i, ∃ j, f (s i) = t j) :
    ∃ g : Fin m ↪ Fin n, ∀ i, f (s i) = t (g i) := by
  let g (i) := (images i).choose
  have hg (i) : f (s i) = t (g i) := (images i).choose_spec
  refine ⟨⟨g, ?_⟩, hg⟩
  intro i j h
  exact inj (f.injective ((hg i).trans ((congrArg t h).trans (hg j).symm)))

private theorem occupied {α β : Type} {m n : ℕ} {f : α ↪ β}
    {s : Fin m → α} {t : Fin n → β} {g : Fin m ↪ Fin n}
    (images : ∀ i, f (s i) = t (g i)) (eq : m = n)
    (x : α) (outside : ∀ i, x ≠ s i) (j : Fin n) : f x ≠ t j := by
  intro hx
  have miss : j ∉ Set.range g := by
    rintro ⟨i,rfl⟩
    exact outside i (f.injective (hx.trans (images i).symm))
  exact (Fin.lt_of_injective_of_notMem g g.injective miss).ne eq

private theorem vertex_order {d e a b c h : ℕ} {X Y : LabelledTree 1} (pos : 0 < a+b)
    (f : V d a b X.size ↪ V e c h Y.size)
    (lab : ∀ u, color (f u) = color u)
    (inf : ∀ u v, f (meet X u v) = meet Y (f u) (f v)) :
    d ≤ e ∧ a ≤ c ∧ a+b ≤ c+h ∧ (d=e → a=c → b=h → X.Embeds Y) := by
  have blue (i) : ∃ j, f (.blue i) = .blue j := by
    have col := lab (.blue i)
    cases hi : f (.blue i) <;> simp [hi,color] at col ⊢
  obtain ⟨bs,hb⟩ := restrict f V.blue V.blue (fun _ _ => V.blue.inj) blue
  have tips (i : Fin a) : ∃ j, f (.tip i) = .tip j := by
    let k : Fin (a+b) := ⟨i.val, by omega⟩
    have col := lab (.tip i)
    have anc := inf (.blue k) (.tip i)
    rw [show meet X (V.blue k) (V.tip i) = V.blue k by simp [meet,k], hb] at anc
    cases hi : f (.tip i) <;> simp [hi,color,meet] at col anc ⊢
  obtain ⟨ts,ht⟩ := restrict f V.tip V.tip (fun _ _ => V.tip.inj) tips
  have spine (i) : ∃ j, f (.spine i) = .spine j := by
    let k : Fin (a+b) := ⟨0,pos⟩
    have col := lab (.spine i)
    have anc := inf (.spine i) (.blue k)
    rw [show meet X (V.spine i) (V.blue k) = V.spine i by rfl,hb] at anc
    cases hi : f (.spine i) <;> simp [hi,color,meet] at col anc ⊢
    split at anc <;> contradiction
  obtain ⟨ss,hs⟩ := restrict f V.spine V.spine (fun _ _ => V.spine.inj) spine
  refine ⟨Nat.le_of_succ_le_succ (Fin.le_of_embedding ss), Fin.le_of_embedding ts,
    Fin.le_of_embedding bs, ?_⟩
  intro de ac bh
  have pay (i) : ∃ j, f (.pay i) = .pay j := by
    cases hi : f (.pay i) with
    | spine j => exact (occupied hs (by omega) (.pay i) (by simp) j hi).elim
    | tip j => exact (occupied ht ac (.pay i) (by simp) j hi).elim
    | blue j => exact (occupied hb (by omega) (.pay i) (by simp) j hi).elim
    | pay j => exact ⟨j,rfl⟩
  obtain ⟨ps,hp⟩ := restrict f V.pay V.pay (fun _ _ => V.pay.inj) pay
  refine ⟨ps, fun _ => Subsingleton.elim _ _, ?_⟩
  intro i j
  have h := inf (.pay i) (.pay j)
  simp only [meet,hp,V.pay.injEq] at h
  exact h

/-- An embedding cannot decrease the spine length, the number of long
blue branches, or the total number of blue branches. If they all agree,
the green payload embeds into the other green payload. -/
theorem slot_order {d e a b c h : ℕ} {X Y : LabelledTree 1}
    (pos : 0 < a+b)
    (emb : (slot d a b X).Embeds (slot e c h Y)) :
    d ≤ e ∧ a ≤ c ∧ a+b ≤ c+h ∧ (d=e → a=c → b=h → X.Embeds Y) := by
  obtain ⟨f,lab,inf⟩ := emb
  let s := vertex d a b X
  let t := vertex e c h Y
  let g : V d a b X.size ↪ V e c h Y.size :=
    ⟨fun u => t (f (s.symm u)), t.injective.comp (f.injective.comp s.symm.injective)⟩
  apply vertex_order pos g
  · intro u
    have col := lab (s.symm u)
    rw [slot_color, slot_color] at col
    exact col.trans (congrArg color (s.apply_symm_apply u))
  · intro u v
    have back : s.symm (meet X u v) = (slot d a b X).ancestry.inf (s.symm u) (s.symm v) := by
      apply s.injective
      rw [s.apply_symm_apply]
      have hs := slot_meet (s.symm u) (s.symm v)
      simpa only [s,Equiv.apply_symm_apply] using hs.symm
    change t (f (s.symm (meet X u v))) = meet Y (t (f (s.symm u))) (t (f (s.symm v)))
    rw [back,inf]
    exact slot_meet _ _

end Googology.Goucher
