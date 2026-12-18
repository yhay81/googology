import Googology.Notation.GoucherVertex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A tree with two kinds of blue arms and one green subtree

The order records ancestry on the spine, on each blue arm and inside the
green subtree. Its transport to a finite ordinal gives a labelled tree
in the same model as the definition of TREE.
-/
namespace Googology.Goucher

def ancestor {d a b : ℕ} (X : LabelledTree 1) :
    V d a b X.size → V d a b X.size → Prop
  | .spine i, .spine j => i.val ≤ j.val
  | .spine _, _ => True
  | .blue i, .blue j => i = j
  | .blue i, .tip j => i.val = j.val
  | .tip i, .tip j => i = j
  | .pay i, .pay j => X.ancestry.le i j
  | _, _ => False

section
variable {d a b : ℕ} {X : LabelledTree 1}

theorem ancestor_refl (x : V d a b X.size) : ancestor X x x := by
  cases x <;> simp [ancestor]
  exact X.ancestry.le_refl _

theorem ancestor_trans (x y z : V d a b X.size) :
    ancestor X x y → ancestor X y z → ancestor X x z := by
  cases x <;> cases y <;> cases z <;> simp [ancestor] <;>
    first | exact X.ancestry.le_trans _ _ _ | omega

theorem ancestor_antisymm (x y : V d a b X.size) :
    ancestor X x y → ancestor X y x → x = y := by
  cases x <;> cases y <;> simp [ancestor] <;>
    first | exact X.ancestry.le_antisymm _ _ | omega

theorem ancestor_linear (x y z : V d a b X.size) :
    ancestor X x z → ancestor X y z → ancestor X x y ∨ ancestor X y x := by
  cases x <;> cases y <;> cases z <;> simp [ancestor] <;>
    first | exact X.ancestors_linear _ _ _ | omega

theorem meet_le_left (x y : V d a b X.size) : ancestor X (meet X x y) x := by
  cases x <;> cases y <;>
    simp only [meet] <;> (try split_ifs) <;> simp_all [ancestor]
  exact X.ancestry.inf_le_left _ _

theorem meet_le_right (x y : V d a b X.size) : ancestor X (meet X x y) y := by
  cases x <;> cases y <;>
    simp only [meet] <;> (try split_ifs) <;> simp_all [ancestor]
  exact X.ancestry.inf_le_right _ _

theorem le_meet (x y z : V d a b X.size) :
    ancestor X x y → ancestor X x z → ancestor X x (meet X y z) := by
  cases x <;> cases y <;> cases z <;>
    simp only [meet] <;> (try split_ifs) <;> simp_all [ancestor] <;>
    first | exact X.ancestry.le_inf _ _ _ | omega

end

def view (d a b n : ℕ) : (Fin (d+1) ⊕ Fin (a+b) ⊕ Fin a ⊕ Fin n) ≃ V d a b n where
  toFun
    | .inl i => .spine i
    | .inr (.inl i) => .blue i
    | .inr (.inr (.inl i)) => .tip i
    | .inr (.inr (.inr i)) => .pay i
  invFun
    | .spine i => .inl i
    | .blue i => .inr (.inl i)
    | .tip i => .inr (.inr (.inl i))
    | .pay i => .inr (.inr (.inr i))
  left_inv x := by rcases x with _ | _ | _ | _ <;> rfl
  right_inv x := by cases x <;> rfl

def coordinates (d a b n : ℕ) : Fin (d+1+((a+b)+(a+n))) ≃ V d a b n :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))).trans (view d a b n)

@[instance_reducible] def order (d a b : ℕ) (X : LabelledTree 1) :
    SemilatticeInf (Fin (d+1+((a+b)+(a+X.size)))) :=
  let e := coordinates d a b X.size
  { le := fun i j => ancestor X (e i) (e j)
    lt := fun i j => ancestor X (e i) (e j) ∧ ¬ancestor X (e j) (e i)
    le_refl := fun i => ancestor_refl (X:=X) (e i)
    le_trans := fun i j k => ancestor_trans (X:=X) (e i) (e j) (e k)
    le_antisymm := fun i j h g => e.injective (ancestor_antisymm (X:=X) (e i) (e j) h g)
    inf := fun i j => e.symm (meet X (e i) (e j))
    inf_le_left := by
      intro i j
      rw [e.apply_symm_apply]
      exact meet_le_left _ _
    inf_le_right := by
      intro i j
      rw [e.apply_symm_apply]
      exact meet_le_right _ _
    le_inf := by
      intro i j k h g
      rw [e.apply_symm_apply]
      exact le_meet _ _ _ h g }

noncomputable def slot (d a b : ℕ) (X : LabelledTree 1) : LabelledTree 3 where
  size := d+1+((a+b)+(a+X.size))
  inhabited := by omega
  ancestry := order d a b X
  ancestors_linear := fun _ _ _ => ancestor_linear (X:=X) _ _ _
  label := fun i => color (coordinates d a b X.size i)

theorem slot_size (d a b : ℕ) (X : LabelledTree 1) :
    (slot d a b X).size = d+1+2*a+b+X.size := by
  change d+1+((a+b)+(a+X.size)) = _
  omega

noncomputable def vertex (d a b : ℕ) (X : LabelledTree 1) :
    Fin (slot d a b X).size ≃ V d a b X.size :=
  coordinates d a b X.size

theorem slot_color {d a b : ℕ} {X : LabelledTree 1} (u : Fin (slot d a b X).size) :
    (slot d a b X).label u = color (vertex d a b X u) := rfl

theorem slot_meet {d a b : ℕ} {X : LabelledTree 1} (u v : Fin (slot d a b X).size) :
    vertex d a b X ((slot d a b X).ancestry.inf u v) =
      meet X (vertex d a b X u) (vertex d a b X v) :=
  (coordinates d a b X.size).apply_symm_apply _

end Googology.Goucher
