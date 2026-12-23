import Googology.Notation.LabelledTree
import Mathlib.Data.Fin.Pigeonhole

/-!
# Unlabelled trees after a few coloured ones

Unlabelled trees are trees in which every vertex has the colour 0. The sequences for TREE allow
only i vertices at position i, and the weak tree problem allows n + i. So the first unlabelled tree
has to wait until position n + 1. With n ≥ 3 colours the waiting time can be filled with paths
whose root alone has a colour different from 0. Single vertices with the colours n - 1, …, 2 come
first. After them come the paths with a root of colour 1, from n - 1 vertices down to one.
-/

namespace Googology.RootColor

open LabelledTree

variable {k : ℕ}

/-- A path with m + 1 vertices whose root has colour c. All other vertices have colour 0. -/
def path (c : Fin (k + 1)) (m : ℕ) : LabelledTree (k + 1) :=
  { chain m (0 : Fin (k + 1)) with label := fun x => if x.val = 0 then c else 0 }

/-- An unlabelled tree as a tree with more colours, of which it uses only 0. -/
def plain (T : LabelledTree 1) : LabelledTree (k + 1) := { T with label := fun _ => 0 }

theorem plain_embeds {S T : LabelledTree 1}
    (h : (plain S : LabelledTree (k + 1)).Embeds (plain T)) :
    S.Embeds T :=
  h.imp fun _ hf => ⟨fun _ => Subsingleton.elim _ _, hf.2⟩

/-- The colour of the root has to occur in the target. -/
theorem path_not_embeds {c : Fin (k + 1)} {m : ℕ} {T : LabelledTree (k + 1)}
    (h : ∀ x, T.label x ≠ c) : ¬ (path c m).Embeds T := by
  rintro ⟨f, colors, _⟩
  exact h _ (colors (0 : Fin (m + 1)))

theorem label_path_ne {c d : Fin (k + 1)} (hc : c ≠ 0) (hd : d ≠ c) (m : ℕ) (x) :
    (path d m).label x ≠ c := by
  simp only [path]
  split_ifs
  exacts [hd, hc.symm]

/-- The sequence for TREE that waits with coloured paths and then follows the unlabelled trees. -/
def wait {m : ℕ} (T : Fin m → LabelledTree 1) (t : Fin (2 * k + 3 + m)) :
    LabelledTree (k + 2 + 1) :=
  if t.val < k + 1 then path (Fin.ofNat _ (k + 2 - t)) 0
  else if ht : t.val < 2 * k + 3 then path 1 (2 * k + 2 - t)
  else plain (T ⟨t - (2 * k + 3), by omega⟩)

theorem admissible_of_weak {m : ℕ} (T : Fin m → LabelledTree 1)
    (bound : ∀ i, (T i).size ≤ i.val + 1 + (k + 3))
    (bad : ∀ i j, i < j → ¬ (T i).Embeds (T j)) : Admissible (k + 3) (2 * k + 3 + m) := by
  have color {t : ℕ} (h : t < k + 1) :
      (Fin.ofNat (k + 2 + 1) (k + 2 - t)).val = k + 2 - t := Nat.mod_eq_of_lt (by omega)
  have one : (1 : Fin (k + 2 + 1)).val = 1 := rfl
  have pos {t : ℕ} (h : t < k + 1) : Fin.ofNat (k + 2 + 1) (k + 2 - t) ≠ 0 := fun e => by
    have := congrArg Fin.val e
    rw [color h, Fin.val_zero] at this
    omega
  refine ⟨wait T, fun t => ?_, fun s t hst h => ?_⟩
  · unfold wait
    split_ifs with h1 h2
    · exact (by omega : 1 ≤ t.val + 1)
    · exact (by omega : 2 * k + 2 - t.val + 1 ≤ t.val + 1)
    · refine (bound _).trans ?_
      dsimp only
      omega
  · have hst : s.val < t.val := hst
    unfold wait at h
    by_cases s1 : s.val < k + 1
    · rw [ite_eq_left s1] at h
      split_ifs at h with t1 t2
      · refine path_not_embeds (label_path_ne (pos s1) (fun e => ?_) _) h
        have := congrArg Fin.val e
        rw [color s1, color t1] at this
        omega
      · refine path_not_embeds (label_path_ne (pos s1) (fun e => ?_) _) h
        have := congrArg Fin.val e
        rw [color s1, one] at this
        omega
      · exact path_not_embeds (fun _ => (pos s1).symm) h
    rw [ite_eq_right s1, ite_eq_right (by omega : ¬ t.val < k + 1)] at h
    split_ifs at h with s2 t2 t2
    · obtain ⟨f, -⟩ := h
      have : 2 * k + 2 - s.val + 1 ≤ 2 * k + 2 - t.val + 1 := Fin.le_of_embedding f
      omega
    · exact path_not_embeds (fun _ => zero_ne_one) h
    · omega
    · exact bad _ _ (show s.val - (2 * k + 3) < t.val - (2 * k + 3) by omega) (plain_embeds h)

end Googology.RootColor
