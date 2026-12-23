import Googology.Notation.LabelledTree
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Ring

/-!
# Trees as numbers in hereditary base N

Read a rooted tree as a number: a single vertex is 0, and a root with children t₁, …, tₖ is
N ^ t₁ + … + N ^ tₖ, where each exponent is read in the same way. This is hereditary base N
notation, familiar from Goodstein sequences. With ω in place of N it is Cantor normal form, and
the trees stand for the ordinals below ε₀. A finite sequence of trees needs no ordinals, because
one base larger than every tree in it will do.

The rank never drops along an embedding (`IsHom.rank_le`). If the root goes to the root, then
different children go into different branches, and one compares the summands. Otherwise the whole
tree goes into one branch, whose rank is smaller. So a sequence of trees of strictly decreasing
rank has no embedding of an earlier tree in a later one.

In a tree with at most N vertices one child can be traded for any number of children of smaller
rank, and the rank still drops (`Drop.ofList`). This is the descent of ordinals below ε₀.
-/

namespace Googology

/-- An unlabelled rooted tree. The tree cons a b is b with one more branch a at its root. -/
inductive Code where
  | leaf : Code
  | cons (a b : Code) : Code

namespace Code

/-- The number of vertices. -/
def size : Code → ℕ
  | leaf => 1
  | cons a b => b.size + a.size

/-- The value in hereditary base N. -/
def rank (N : ℕ) : Code → ℕ
  | leaf => 0
  | cons a b => N ^ a.rank N + b.rank N

theorem size_pos (t : Code) : 0 < t.size := by
  induction t with
  | leaf => exact Nat.one_pos
  | cons a b _ ih => exact Nat.add_pos_left ih _

/-! ### The vertices and their meets -/

/-- The vertices of cons a b are those of b and those of the new branch a. -/
def Vertex : Code → Type
  | leaf => Unit
  | cons a b => Vertex b ⊕ Vertex a

def root : (t : Code) → Vertex t
  | leaf => ()
  | cons _ b => .inl (root b)

/-- The lowest common ancestor. A vertex of the new branch meets the others in the root. -/
def meet : (t : Code) → Vertex t → Vertex t → Vertex t
  | leaf, _, _ => ()
  | cons _ b, .inl x, .inl y => .inl (meet b x y)
  | cons a _, .inr x, .inr y => .inr (meet a x y)
  | cons _ b, .inl _, .inr _ => .inl (root b)
  | cons _ b, .inr _, .inl _ => .inl (root b)

theorem root_meet : ∀ (t : Code) (x : Vertex t), t.meet t.root x = t.root
  | leaf, _ => rfl
  | cons _ b, .inl x => congrArg Sum.inl (root_meet b x)
  | cons _ _, .inr _ => rfl

theorem meet_comm : ∀ (t : Code) (x y : Vertex t), t.meet x y = t.meet y x
  | leaf, _, _ => rfl
  | cons _ b, .inl x, .inl y => congrArg Sum.inl (meet_comm b x y)
  | cons a _, .inr x, .inr y => congrArg Sum.inr (meet_comm a x y)
  | cons _ _, .inl _, .inr _ => rfl
  | cons _ _, .inr _, .inl _ => rfl

theorem meet_root (t : Code) (x : Vertex t) : t.meet x t.root = t.root := by
  rw [meet_comm, root_meet]

theorem meet_self : ∀ (t : Code) (x : Vertex t), t.meet x x = x
  | leaf, _ => rfl
  | cons _ b, .inl x => congrArg Sum.inl (meet_self b x)
  | cons a _, .inr x => congrArg Sum.inr (meet_self a x)

theorem meet_assoc : ∀ (t : Code) (x y z : Vertex t),
    t.meet (t.meet x y) z = t.meet x (t.meet y z)
  | leaf, _, _, _ => rfl
  | cons _ b, .inl x, .inl y, .inl z => congrArg Sum.inl (meet_assoc b x y z)
  | cons a _, .inr x, .inr y, .inr z => congrArg Sum.inr (meet_assoc a x y z)
  | cons _ b, .inl x, .inl _, .inr _ => congrArg Sum.inl (meet_root b x).symm
  | cons _ _, .inl _, .inr _, .inl _ =>
    congrArg Sum.inl ((root_meet _ _).trans (meet_root _ _).symm)
  | cons _ _, .inl _, .inr _, .inr _ => rfl
  | cons _ b, .inr _, .inl _, .inl z => congrArg Sum.inl (root_meet b z)
  | cons _ _, .inr _, .inl _, .inr _ => rfl
  | cons _ _, .inr _, .inr _, .inl _ => rfl

theorem meet_linear : ∀ (t : Code) (x y z : Vertex t), t.meet z x = x → t.meet z y = y →
    t.meet y x = x ∨ t.meet x y = y
  | leaf, _, _, _, _, _ => .inl rfl
  | cons _ b, .inl x, .inl y, .inl z, h, h' =>
    (meet_linear b x y z (Sum.inl_injective h) (Sum.inl_injective h')).imp
      (congrArg Sum.inl) (congrArg Sum.inl)
  | cons a _, .inr x, .inr y, .inr z, h, h' =>
    (meet_linear a x y z (Sum.inr_injective h) (Sum.inr_injective h')).imp
      (congrArg Sum.inr) (congrArg Sum.inr)
  | cons _ b, .inl x, .inl y, .inr _, h, h' => .inl <| by
    rw [← h, ← h']; exact congrArg Sum.inl (meet_self b _)
  | cons _ b, .inl x, .inr y, .inr _, h, _ => .inl h
  | cons _ b, .inr x, .inl y, .inr _, _, h => .inr h
  | cons _ _, .inr _, _, .inl _, h, _ => absurd h Sum.inl_ne_inr
  | cons _ _, .inl _, .inr _, .inl _, _, h => absurd h Sum.inl_ne_inr

/-! ### The labelled tree -/

/-- Number the vertices. -/
def vertexEquiv : (t : Code) → Vertex t ≃ Fin t.size
  | leaf => finOneEquiv.symm
  | cons a b => (Equiv.sumCongr (vertexEquiv b) (vertexEquiv a)).trans finSumFinEquiv

/-- The tree with every vertex of colour c. -/
def toTree {k : ℕ} (c : Fin k) (t : Code) : LabelledTree k where
  size := t.size
  inhabited := t.size_pos
  ancestry :=
    letI : Min (Vertex t) := ⟨t.meet⟩
    letI := SemilatticeInf.mk' (α := Vertex t) t.meet_comm t.meet_assoc t.meet_self
    t.vertexEquiv.symm.semilatticeInf
  ancestors_linear := fun x y z h h' =>
    t.meet_linear (t.vertexEquiv.symm x) (t.vertexEquiv.symm y) (t.vertexEquiv.symm z) h h'
  label := fun _ => c

/-- An injection between vertices that preserves meets. -/
def IsHom (s t : Code) (f : Vertex s → Vertex t) : Prop :=
  Function.Injective f ∧ ∀ x y, f (s.meet x y) = t.meet (f x) (f y)

theorem exists_isHom {k : ℕ} {c : Fin k} {s t : Code} (h : (toTree c s).Embeds (toTree c t)) :
    ∃ f, IsHom s t f := by
  obtain ⟨f, _, meets⟩ := h
  refine ⟨fun x => t.vertexEquiv.symm (f (s.vertexEquiv x)), fun x y h => ?_, fun x y => ?_⟩
  · exact s.vertexEquiv.injective (f.injective (t.vertexEquiv.symm.injective h))
  · have key := congrArg t.vertexEquiv.symm (meets (s.vertexEquiv x) (s.vertexEquiv y))
    change t.vertexEquiv.symm (f (s.vertexEquiv
        (s.meet (s.vertexEquiv.symm (s.vertexEquiv x)) (s.vertexEquiv.symm (s.vertexEquiv y))))) =
      t.vertexEquiv.symm (t.vertexEquiv (t.meet _ _)) at key
    simpa only [Equiv.symm_apply_apply] using key

theorem IsHom.comp {s t u : Code} {g : Vertex t → Vertex u} {f : Vertex s → Vertex t}
    (hg : IsHom t u g) (hf : IsHom s t f) : IsHom s u (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x y => (congrArg g (hf.2 x y)).trans (hg.2 _ _)⟩

/-- A map into cons c d whose image lies in the new branch is a map into c. -/
theorem IsHom.right {s c d : Code} {f : Vertex s → Vertex (cons c d)} (hf : IsHom s (cons c d) f)
    (h : ∀ x, ∃ y, f x = .inr y) : ∃ g, IsHom s c g := by
  choose g hg using h
  refine ⟨g, fun x y hxy => hf.1 (by rw [hg, hg, hxy]), fun x y => ?_⟩
  have := hf.2 x y
  rw [hg, hg, hg] at this
  exact Sum.inr_injective this

/-- A map into cons c d whose image avoids the new branch is a map into d. -/
theorem IsHom.left {s c d : Code} {f : Vertex s → Vertex (cons c d)} (hf : IsHom s (cons c d) f)
    (h : ∀ x, ∃ y, f x = .inl y) : ∃ g, IsHom s d g := by
  choose g hg using h
  refine ⟨g, fun x y hxy => hf.1 (by rw [hg, hg, hxy]), fun x y => ?_⟩
  have := hf.2 x y
  rw [hg, hg, hg] at this
  exact Sum.inl_injective this

/-- Cut off the branch a that contains a given vertex v, and call the rest r. -/
theorem exists_branch : ∀ (s : Code) (v : Vertex s), v ≠ s.root →
    ∃ (a r : Code) (i : Vertex a → Vertex s) (j : Vertex r → Vertex s),
      IsHom a s i ∧ IsHom r s j ∧ j r.root = s.root ∧
      (∀ x, s.meet (i x) v ≠ s.root) ∧ (∀ x, s.meet (j x) v = s.root) ∧
      ∀ N, s.rank N = N ^ a.rank N + r.rank N
  | leaf, _, h => absurd rfl h
  | cons a b, .inr v, _ =>
    ⟨a, b, Sum.inr, Sum.inl, ⟨Sum.inr_injective, fun _ _ => rfl⟩,
      ⟨Sum.inl_injective, fun _ _ => rfl⟩, rfl, fun _ => Sum.inr_ne_inl, fun _ => rfl, fun _ => rfl⟩
  | cons c b, .inl v, h => by
    obtain ⟨a, r, i, j, hi, hj, hroot, ha, hr, hrank⟩ :=
      exists_branch b v fun e => h (congrArg Sum.inl e)
    refine ⟨a, cons c r, Sum.inl ∘ i, Sum.map j id,
      ⟨Sum.inl_injective.comp hi.1, fun x y => congrArg Sum.inl (hi.2 x y)⟩,
      ⟨hj.1.sumMap Function.injective_id, ?_⟩, congrArg Sum.inl hroot,
      fun x e => ha x (Sum.inl_injective e), ?_, fun N => ?_⟩
    · rintro (x | x) (y | y)
      · exact congrArg Sum.inl (hj.2 x y)
      · exact congrArg Sum.inl hroot
      · exact congrArg Sum.inl hroot
      · rfl
    · rintro (x | x)
      · exact congrArg Sum.inl (hr x)
      · rfl
    · simp only [rank, hrank N]
      ring

/-- The rank does not drop along an injection that preserves meets. -/
theorem IsHom.rank_le {N : ℕ} (hN : 2 ≤ N) : ∀ {t s : Code} {f : Vertex s → Vertex t},
    IsHom s t f → s.rank N ≤ t.rank N
  | leaf, leaf, _, _ => le_rfl
  | leaf, cons _ _, f, hf => by
    have : (Sum.inl (root _) : Vertex (cons _ _)) = Sum.inr (root _) := hf.1 rfl
    cases this
  | cons c d, s, f, hf => by
    cases hroot : f s.root with
    | inr w =>
      obtain ⟨g, hg⟩ := hf.right fun x => by
        have := hf.2 s.root x
        rw [root_meet, hroot] at this
        cases hx : f x with
        | inr y => exact ⟨y, rfl⟩
        | inl y => rw [hx] at this; cases this
      exact (rank_le hN hg).trans ((Nat.lt_pow_self hN).le.trans (Nat.le_add_right _ _))
    | inl w =>
      by_cases inside : ∀ x, ∃ y, f x = .inl y
      · obtain ⟨g, hg⟩ := hf.left inside
        exact (rank_le hN hg).trans (Nat.le_add_left _ _)
      · push Not at inside
        obtain ⟨v, hv⟩ := inside
        obtain ⟨y, hy⟩ : ∃ y, f v = .inr y := by
          cases h : f v with
          | inl y => exact absurd h (hv y)
          | inr y => exact ⟨y, rfl⟩
        obtain ⟨a, r, i, j, hi, hj, _, ha, hr, hrank⟩ :=
          exists_branch s v fun e => by rw [e, hroot] at hy; cases hy
        have base : f s.root = .inl d.root := by
          have := hf.2 s.root v
          rw [root_meet, hy] at this
          rw [this, hroot]
          rfl
        obtain ⟨g, hg⟩ := (hf.comp hi).right fun x => by
          cases hx : f (i x) with
          | inr z => exact ⟨z, hx⟩
          | inl z =>
            refine absurd (hf.1 ?_) (ha x)
            rw [hf.2, hx, hy, base]
            rfl
        obtain ⟨g', hg'⟩ := (hf.comp hj).left fun x => by
          cases hx : f (j x) with
          | inl z => exact ⟨z, hx⟩
          | inr z =>
            have := hf.2 (j x) v
            rw [hr, hx, hy, base] at this
            cases this
        rw [hrank N]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (rank_le hN hg)) (rank_le hN hg')

/-! ### Trees from lists of branches -/

/-- The tree whose root has the given branches. -/
def ofList (l : List Code) : Code := l.foldr cons leaf

/-- The total number of vertices of a list of branches. -/
def total (l : List Code) : ℕ := (l.map size).sum

theorem size_ofList (l : List Code) : (ofList l).size = total l + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (ofList l).size + a.size = _
    rw [ih, total, total, List.map_cons, List.sum_cons]
    ring

theorem rank_ofList (N : ℕ) (l : List Code) :
    (ofList l).rank N = (l.map fun a => N ^ a.rank N).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (a : Code) (l : List Code) : total (a :: l) = a.size + total l := by
  simp [total]

@[simp] theorem total_append (l m : List Code) : total (l ++ m) = total l + total m := by
  simp [total]

@[simp] theorem total_replicate (n : ℕ) (a : Code) : total (List.replicate n a) = n * a.size := by
  simp [total]

theorem length_le_total (l : List Code) : l.length ≤ total l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => have := a.size_pos; simp only [List.length_cons, total_cons]; omega

theorem size_le_total {a : Code} {l : List Code} (h : a ∈ l) : a.size ≤ total l :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

/-- In every base that is at least the size of s, the rank of s is below the rank of t. -/
def Drop (s t : Code) : Prop := ∀ N, s.size ≤ N → s.rank N < t.rank N

/-- Trading one branch for any number of branches of smaller rank lowers the rank. -/
theorem Drop.ofList {a : Code} {bs : List Code} (h : ∀ b ∈ bs, Drop b a) (l : List Code) :
    Drop (ofList (bs ++ l)) (ofList (a :: l)) := by
  intro N hN
  rw [size_ofList, total_append] at hN
  simp only [rank_ofList, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  refine Nat.add_lt_add_right ?_ _
  have len := length_le_total bs
  have each : ∀ x ∈ bs.map (fun b => N ^ b.rank N), x ≤ N ^ (a.rank N - 1) := by
    simp only [List.mem_map]
    rintro _ ⟨b, hb, rfl⟩
    have := h b hb N (by have := size_le_total hb; omega)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have sum := List.sum_le_length_nsmul _ _ each
  rw [List.length_map, Nat.nsmul_eq_mul] at sum
  refine sum.trans_lt ?_
  cases bs with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.pow_pos (by omega)
  | cons b bs =>
    have mem : b ∈ b :: bs := List.mem_cons_self
    have := h b mem N (by have := size_le_total mem; omega)
    calc (b :: bs).length * N ^ (a.rank N - 1) < N * N ^ (a.rank N - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = N ^ a.rank N := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]

end Code
end Googology
