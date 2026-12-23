import Googology.Notation.CubeDirections
import Googology.Notation.TicTacToeBound
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Sym.Sym2

/-!
# Monochromatic planar cliques in the binary cube

Color the edges of the (N + 1)-cube with two colors. We look for a two-dimensional subcube whose
six edges have the same color. The first steps are due to Lavrov, Lee and Mackey,
https://arxiv.org/abs/1304.6910, and Lipka, https://arxiv.org/abs/1905.05617.

* The middle edges, which join the two halves of the cube, are words on four letters. The cube
  lemma gives a smaller cube, with a copy in each half, such that the color of a middle edge
  depends only on its end in the lower half. This gives a coloring m of the vertices.
* Divide the coordinates into two groups. Of the three vertices obtained from one vertex by
  changing nothing, all of the first group, or all of the second group, two have the same color μ
  under m. If the edge between these two has color μ in both halves, then the four vertices form
  a monochromatic clique with the middle edges. Otherwise it has the other color in one half.
* There are only twelve possibilities for the pair, for μ, and for the half. Hence the same one
  occurs on a product of two four-dimensional parameter spaces. In these there is a
  five-dimensional cube on which m is μ and whose main diagonals all have the other color in the
  same half.
* In this cube, call a direction good if all edges with this direction have the color other than μ
  in that half. If a direction is not good, then all of its edges have the color other than μ in the
  opposite half, or there is a clique with middle edges. So by the lemma about directions there is a
  clique inside one half.
-/

namespace Googology
namespace SignedWord

open Combinatorics ShelahCube CubeDirections

/-- The word that a word of symbols denotes. -/
def eval {a d n : ℕ} (w : Fin n → Symb a d) (x : Fin d → Fin a) : Fin n → Fin a :=
  fun i => value (w i) x

/-- Reverse a symbol. -/
def revSymb {a d : ℕ} : Symb a d → Symb a d
  | .inl c => .inl c.rev
  | .inr (j, r) => .inr (j, !r)

theorem value_revSymb {a d : ℕ} (s : Symb a d) (x : Fin d → Fin a) :
    value (revSymb s) x = (value s x).rev := by
  rcases s with c | ⟨j, r⟩
  · rfl
  · cases r <;> simp [revSymb, value]

/-- Substitute symbols for the variables. -/
def subst {a l d : ℕ} (w : Fin l → Symb a d) : Symb a l → Symb a d
  | .inl c => .inl c
  | .inr (j, r) => if r then revSymb (w j) else w j

theorem value_subst {a l d : ℕ} (w : Fin l → Symb a d) (s : Symb a l) (x : Fin d → Fin a) :
    value (subst w s) x = value s (eval w x) := by
  rcases s with c | ⟨j, r⟩
  · rfl
  · cases r
    · rfl
    · exact value_revSymb _ _

theorem Proper.subst {a l d n : ℕ} {v : Fin n → Symb a l} {w : Fin l → Symb a d} (hv : Proper v)
    (hw : Proper w) : Proper fun i => subst w (v i) := by
  intro j
  obtain ⟨k, r, hk⟩ := hw j
  obtain ⟨i, s, hi⟩ := hv k
  cases s
  · exact ⟨i, r, by simp [SignedWord.subst, hi, hk]⟩
  · exact ⟨i, !r, by simp [SignedWord.subst, hi, hk, revSymb]⟩

/-- A two-dimensional subcube, all of whose edges have the same color. -/
def HasClique {n : ℕ} (color : Sym2 (Fin n → Fin 2) → Bool) : Prop :=
  ∃ (space : Subspace (Fin 2) (Fin 2) (Fin n)) (flip : Fin n → Bool) (c : Bool),
    ∀ x y, x ≠ y → color (Sym2.mk (point space flip x) (point space flip y)) = c

theorem hasClique_of_word {n : ℕ} {color : Sym2 (Fin n → Fin 2) → Bool} {w : Fin n → Symb 2 2}
    (hw : Proper w) {c : Bool} (same : ∀ x y, x ≠ y → color s(eval w x, eval w y) = c) :
    HasClique color := by
  obtain ⟨space, flip, h⟩ := exists_space hw
  refine ⟨space, flip, c, fun x y ne => ?_⟩
  rw [show point space flip x = eval w x from funext (h x),
    show point space flip y = eval w y from funext (h y)]
  exact same x y ne

/-! ## A cube with a copy in each half -/

/-- The coordinate of a copy that belongs to a coordinate of a four-letter space: a letter
contributes its first bit to the lower copy and its second bit to the upper one. -/
def half {n : ℕ} (b : Fin 2) : Fin 4 ⊕ Fin n → Symb 2 n
  | .inl c => .inl (if b = 0 then fstBit c else sndBit c)
  | .inr k => .inr (k, false)

/-- The copy of the n-cube in the lower or upper half of the (N + 1)-cube. -/
def copy {n N : ℕ} (space : Subspace (Fin n) (Fin 4) (Fin N)) (b : Fin 2) :
    Fin (N + 1) → Symb 2 n :=
  Fin.cons (.inl b) fun i => half b (space.idxFun i)

theorem copy_letter {n N : ℕ} {space : Subspace (Fin n) (Fin 4) (Fin N)} {i : Fin N} {c : Fin 4}
    (h : space.idxFun i = .inl c) (b : Fin 2) (p : Fin n → Fin 2) :
    eval (copy space b) p i.succ = if b = 0 then fstBit c else sndBit c := by
  simp [eval, copy, half, h, value]

theorem copy_var {n N : ℕ} {space : Subspace (Fin n) (Fin 4) (Fin N)} {i : Fin N} {k : Fin n}
    (h : space.idxFun i = .inr k) (b : Fin 2) (p : Fin n → Fin 2) :
    eval (copy space b) p i.succ = p k := by
  simp [eval, copy, half, h, value]

/-- By the cube lemma, the middle edges between two copies can be assumed to have a color that
depends only on the lower end. -/
theorem exists_copies {n N : ℕ} (hN : size (size n 2) 2 = N)
    (color : Sym2 (Fin (N + 1) → Fin 2) → Bool) :
    ∃ (space : Subspace (Fin n) (Fin 4) (Fin N)) (m : (Fin n → Fin 2) → Bool),
      ∀ p q, color s(eval (copy space 0) p, eval (copy space 1) q) = m p := by
  subst hN
  obtain ⟨space, clamped⟩ := exists_clamped fun w : Fin (size (size n 2) 2) → Fin 4 =>
    color s(Fin.cons 0 (fstBit ∘ w), Fin.cons 1 (sndBit ∘ w))
  have word (p q : Fin n → Fin 2) :
      s(eval (copy space 0) p, eval (copy space 1) q) =
        s(Fin.cons 0 (fstBit ∘ space fun k => pair (p k) (q k)),
          Fin.cons 1 (sndBit ∘ space fun k => pair (p k) (q k))) := by
    congr 2 <;> funext i <;> refine Fin.cases rfl (fun i => ?_) i <;>
      cases h : space.idxFun i <;>
      simp [eval, copy, half, value, Subspace.coe_apply, h, fstBit_pair, sndBit_pair]
  refine ⟨space, fun p => color s(eval (copy space 0) p, eval (copy space 1) 0), fun p q => ?_⟩
  have lower : ∀ a b, clamp (pair a b) = clamp (pair a 0) := by decide
  beta_reduce
  have same : clamp ∘ (fun k => pair (p k) (q k)) =
      clamp ∘ fun k => pair (p k) ((0 : Fin n → Fin 2) k) := funext fun k => lower _ _
  rw [word, word, ← clamped, same, clamped]

section Copies

variable {n N : ℕ} {color : Sym2 (Fin (N + 1) → Fin 2) → Bool}
  {space : Subspace (Fin n) (Fin 4) (Fin N)} {m : (Fin n → Fin 2) → Bool}

/-- A clique formed by parallel edges in the two halves and the middle edges between them. -/
theorem hasClique_of_parallel
    (middle : ∀ p q, color s(eval (copy space 0) p, eval (copy space 1) q) = m p)
    {p p' q q' : Fin n → Fin 2} {μ : Bool} (ne : p ≠ p')
    (parallel : ∀ k, (p k = p' k ∧ q k = q' k) ∨ (p k = q k ∧ p' k = q' k))
    (hp : m p = μ) (hp' : m p' = μ)
    (lower : color s(eval (copy space 0) p, eval (copy space 0) p') = μ)
    (upper : color s(eval (copy space 1) q, eval (copy space 1) q') = μ) : HasClique color := by
  -- The first variable chooses the half, the second one the end of the edge.
  let w : Fin (N + 1) → Symb 2 2 := Fin.cons (.inr (0, false)) fun i =>
    match space.idxFun i with
    | .inl c => between 0 (fstBit c) (sndBit c)
    | .inr k => if p k = p' k then between 0 (p k) (q k) else between 1 (p k) (p' k)
  have eval_w (x : Fin 2 → Fin 2) : eval w x =
      if x 0 = 0 then eval (copy space 0) (if x 1 = 0 then p else p')
      else eval (copy space 1) (if x 1 = 0 then q else q') := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have zero (b p) : eval (copy space b) p 0 = b := rfl
      have first : eval w x 0 = x 0 := rfl
      rw [first]
      split_ifs <;> rw [zero] <;> omega
    · rcases h : space.idxFun i with c | k
      · have here : eval w x i.succ = if x 0 = 0 then fstBit c else sndBit c := by
          simp only [eval, w, Fin.cons_succ, h, value_between]
        rw [here]
        split_ifs <;> simp [copy_letter h]
      · have here : eval w x i.succ = value
            (if p k = p' k then between 0 (p k) (q k) else between 1 (p k) (p' k)) x := by
          simp only [eval, w, Fin.cons_succ, h]
        rw [here]
        split_ifs <;> simp only [value_between, copy_var h, *] <;> grind
  have proper : Proper w := by
    refine Fin.forall_fin_two.mpr ⟨⟨0, false, rfl⟩, ?_⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
    obtain ⟨i, hi⟩ := space.proper k
    exact ⟨i.succ, _, by simp only [w, Fin.cons_succ, hi, ite_eq_right hk, between]; rfl⟩
  have low (y) : m (if y = (0 : Fin 2) then p else p') = μ := by split_ifs <;> assumption
  refine hasClique_of_word proper (c := μ) fun x y xy => ?_
  rw [eval_w, eval_w]
  have other {t : Fin 2} (h : t ≠ 0) : t = 1 := Fin.eq_one_of_ne_zero t h
  by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0
  · have ends : x 1 ≠ y 1 := fun h => xy (funext (Fin.forall_fin_two.mpr ⟨hx.trans hy.symm, h⟩))
    rw [ite_eq_left hx, ite_eq_left hy]
    by_cases h : x 1 = 0
    · rwa [ite_eq_left h, ite_eq_right (h ▸ ends.symm)]
    · rwa [ite_eq_right h, ite_eq_left (by omega), Sym2.eq_swap]
  · rw [ite_eq_left hx, ite_eq_right hy, middle, low]
  · rw [ite_eq_right hx, ite_eq_left hy, Sym2.eq_swap, middle, low]
  · have ends : x 1 ≠ y 1 := fun h =>
      xy (funext (Fin.forall_fin_two.mpr ⟨(other hx).trans (other hy).symm, h⟩))
    rw [ite_eq_right hx, ite_eq_right hy]
    by_cases h : x 1 = 0
    · rwa [ite_eq_left h, ite_eq_right (h ▸ ends.symm)]
    · rwa [ite_eq_right h, ite_eq_left (by omega), Sym2.eq_swap]

/-- A clique inside one of the halves. -/
theorem hasClique_of_half {b : Fin 2} {w : Fin n → Symb 2 2} (hw : Proper w) {c : Bool}
    (same : ∀ x y, x ≠ y →
      color s(eval (copy space b) (eval w x), eval (copy space b) (eval w y)) = c) :
    HasClique color := by
  have proper : Proper (copy space b) := fun j => by
    obtain ⟨i, hi⟩ := space.proper j
    exact ⟨i.succ, false, by simp [copy, half, hi]⟩
  have value_w (x) : eval (fun i => subst w (copy space b i)) x = eval (copy space b) (eval w x) :=
    funext fun i => value_subst w _ x
  exact hasClique_of_word (proper.subst hw) fun x y xy => by
    rw [value_w, value_w]
    exact same x y xy

/-! ## A five-dimensional cube with uniform main diagonals -/

/-- The end of the edge with direction a and base point r where the entries 1 are zero. -/
def start (a : Dir) (r : Fin 5 → Fin 2) (i : Fin 5) : Fin 2 :=
  if a i = 0 then r i else if a i = 1 then 0 else 1

/-- The directions of six edges of a rectangle, as combinations of the directions of its sides. -/
theorem exists_combination : ∀ x y : Fin 2 → Fin 2, x ≠ y → ∃ α β : ZMod 3, ¬ (α = 0 ∧ β = 0) ∧
    ∀ u v : ZMod 3, u = 0 ∨ v = 0 →
      let s : Symb 2 2 :=
        if u ≠ 0 then .inr (0, u ≠ 1) else if v ≠ 0 then .inr (1, v ≠ 1) else .inl 0
      let d := α * u + β * v
      (value s x = if d = 0 then value s x else if d = 1 then 0 else 1) ∧
        value s y = if -d = 0 then value s x else if -d = 1 then 0 else 1 := by
  decide +kernel

theorem hasClique_of_diagonals
    (middle : ∀ p q, color s(eval (copy space 0) p, eval (copy space 1) q) = m p)
    {w : Fin n → Symb 2 5} (hw : Proper w) {μ : Bool} {b : Fin 2} (hm : ∀ p, m (eval w p) = μ)
    (diagonal : ∀ p, color s(eval (copy space b) (eval w p),
      eval (copy space b) (eval w (Fin.rev ∘ p))) ≠ μ) : HasClique color := by
  classical
  let good (b : Fin 2) (a : Dir) : Prop := ∀ r, color s(eval (copy space b) (eval w (start a r)),
    eval (copy space b) (eval w (start (-a) r))) ≠ μ
  have good_neg (b a) : good b (-a) ↔ good b a := by
    simp only [good, neg_neg]
    exact forall_congr' fun r => by rw [Sym2.eq_swap]
  by_contra none
  have other {a : Dir} (ha : a ≠ 0) (bad : ¬ good b a) : good (1 - b) a := by
    intro r' h'
    obtain ⟨r, h⟩ := not_forall_not.mp bad
    have ne (r) : eval w (start a r) ≠ eval w (start (-a) r) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
      obtain ⟨i, s, hi⟩ := hw j
      refine Function.ne_iff.mpr ⟨i, ?_⟩
      have : ∀ u : ZMod 3, u ≠ 0 → ∀ r : Fin 2, (if u = 0 then r else if u = 1 then 0 else 1) ≠
          (if -u = 0 then r else if -u = 1 then (0 : Fin 2) else 1) := by decide
      have := this _ hj (r j)
      cases s <;> simpa [eval, hi, value, start] using this
    have parallel (r r') (k) :
        (eval w (start a r) k = eval w (start (-a) r) k ∧
          eval w (start a r') k = eval w (start (-a) r') k) ∨
        (eval w (start a r) k = eval w (start a r') k ∧
          eval w (start (-a) r) k = eval w (start (-a) r') k) := by
      rcases h : w k with c | ⟨j, s⟩
      · simp [eval, h, value]
      · by_cases hj : a j = 0 <;> simp [eval, h, value, start, hj]
    refine none ?_
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · exact hasClique_of_parallel middle (ne r) (parallel r r') (hm _) (hm _) h h'
    · exact hasClique_of_parallel middle (ne r') (parallel r' r) (hm _) (hm _) h' h
  -- One of the halves has a rectangle all of whose sides and diagonals are good.
  obtain ⟨a, a', ha, ha', disjoint, b', h₁, h₂, h₃, h₄⟩ : ∃ a a' : Dir, a ≠ 0 ∧ a' ≠ 0 ∧
      (∀ i, a i = 0 ∨ a' i = 0) ∧ ∃ b', good b' a ∧ good b' a' ∧ good b' (a + a') ∧
        good b' (a - a') := by
    obtain ⟨a, a', ha, ha', disjoint, e₁, e₂, e₃⟩ := hasRectangle
      (color := fun a => decide (good b a)) (fun a => by simp only [good_neg]) fun a full => by
        refine decide_eq_true fun r => ?_
        have rev : start (-a) r = Fin.rev ∘ start a r := by
          have : ∀ u : ZMod 3, u ≠ 0 → ∀ r : Fin 2,
              (if -u = 0 then r else if -u = 1 then (0 : Fin 2) else 1) =
                (if u = 0 then r else if u = 1 then (0 : Fin 2) else 1).rev := by decide
          exact funext fun i => this _ (full i) (r i)
        rw [rev]
        exact diagonal _
    simp only [decide_eq_decide] at e₁ e₂ e₃
    refine ⟨a, a', ha, ha', disjoint, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hi' : a' i = 0 := (disjoint i).resolve_left hi
    by_cases h : good b a
    · exact ⟨b, h, e₁.mpr h, e₂.mpr h, e₃.mpr h⟩
    · exact ⟨1 - b, other ha h, other ha' (mt e₁.mp h),
        other (fun h => hi (by simpa [hi'] using congrFun h i)) (mt e₂.mp h),
        other (fun h => hi (by simpa [hi'] using congrFun h i)) (mt e₃.mp h)⟩
  let σ (i : Fin 5) : Symb 2 2 :=
    if a i ≠ 0 then .inr (0, a i ≠ 1) else if a' i ≠ 0 then .inr (1, a' i ≠ 1) else .inl 0
  have hσ : Proper σ := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      exact ⟨i, _, ite_eq_left hi⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha'
      have hi' : a i = 0 := (disjoint i).resolve_right hi
      exact ⟨i, _, by simp only [σ, hi', ne_eq, not_true_eq_false, ite_false]; exact ite_eq_left hi⟩
  have good_combination : ∀ α β : ZMod 3, ¬ (α = 0 ∧ β = 0) →
      good b' (α • a + β • a') := by
    have cases₃ : ∀ α : ZMod 3, α = 0 ∨ α = 1 ∨ α = -1 := by decide
    intro α β h
    rcases cases₃ α with rfl | rfl | rfl <;> rcases cases₃ β with rfl | rfl | rfl
    · simp at h
    · simpa using h₂
    · simpa using (good_neg b' a').mpr h₂
    · simpa using h₁
    · simpa using h₃
    · simpa [sub_eq_add_neg] using h₄
    · simpa using (good_neg b' a).mpr h₁
    · simpa [sub_eq_add_neg, add_comm] using (good_neg b' (a - a')).mpr h₄
    · simpa [add_comm] using (good_neg b' (a + a')).mpr h₃
  have value_σ (x) : eval (fun i => subst σ (w i)) x = eval w (eval σ x) :=
    funext fun i => value_subst σ _ x
  refine none (hasClique_of_half (space := space) (b := b') (hw.subst hσ) (c := !μ)
    fun x y xy => ?_)
  obtain ⟨α, β, nonzero, ends⟩ := exists_combination x y xy
  have hx : eval σ x = start (α • a + β • a') (eval σ x) :=
    funext fun i => (ends (a i) (a' i) (disjoint i)).1
  have hy : eval σ y = start (-(α • a + β • a')) (eval σ x) :=
    funext fun i => (ends (a i) (a' i) (disjoint i)).2
  rw [value_σ, value_σ, hy]
  nth_rw 1 [hx]
  exact Bool.eq_not.mpr (good_combination α β nonzero _)

end Copies

/-! ## Three states of a vertex -/

/-- Make the letters variable, all following the first variable. -/
def unfix {d : ℕ} : Symb 2 d → Symb 2 (d + 1)
  | .inl c => .inr (0, c = 1)
  | .inr (j, r) => .inr (j.succ, r)

theorem eval_unfix {d n : ℕ} (w : Fin n → Symb 2 d) (p : Fin (d + 1) → Fin 2) :
    eval (fun i => unfix (w i)) p = if p 0 = 0 then eval w (Fin.tail p)
      else Fin.rev ∘ eval w (Fin.rev ∘ Fin.tail p) := by
  have letters : ∀ c t : Fin 2,
      (if c = 1 then t.rev else t) = if t = 0 then c else c.rev := by decide
  funext i
  rcases h : w i with c | ⟨j, r⟩
  · have := letters c (p 0)
    split_ifs at this ⊢ <;> simp_all [eval, unfix, value]
  · split_ifs <;> cases r <;> simp [eval, unfix, value, h, Fin.tail]

theorem Proper.unfix {d n : ℕ} {w : Fin n → Symb 2 d} (hw : Proper w) {i : Fin n} {c : Fin 2}
    (hi : w i = .inl c) : Proper fun i => unfix (w i) := fun j => by
  refine Fin.cases ⟨i, _, by simp only [hi, SignedWord.unfix]; rfl⟩ (fun j => ?_) j
  obtain ⟨k, r, hk⟩ := hw j
  exact ⟨k, r, by simp [SignedWord.unfix, hk]⟩

theorem Proper.append_left {d n n' : ℕ} {w : Fin n → Symb 2 d} (hw : Proper w)
    (w' : Fin n' → Symb 2 d) : Proper (Fin.append w w') := fun j => by
  obtain ⟨k, r, hk⟩ := hw j
  exact ⟨Fin.castAdd n' k, r, by simp [hk]⟩

theorem Proper.append_right {d n n' : ℕ} (w : Fin n → Symb 2 d) {w' : Fin n' → Symb 2 d}
    (hw : Proper w') : Proper (Fin.append w w') := fun j => by
  obtain ⟨k, r, hk⟩ := hw j
  exact ⟨Fin.natAdd n k, r, by simp [hk]⟩

theorem eval_append {d n n' : ℕ} (w : Fin n → Symb 2 d) (w' : Fin n' → Symb 2 d)
    (x : Fin d → Fin 2) : eval (Fin.append w w') x = Fin.append (eval w x) (eval w' x) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [eval]

/-- A vertex with neither, the first, or the second group of coordinates reversed. -/
def state {n n' : ℕ} (t : Fin 3) (x : Fin n → Fin 2) (y : Fin n' → Fin 2) :
    Fin (n + n') → Fin 2 :=
  Fin.append (if t = 1 then Fin.rev ∘ x else x) (if t = 2 then Fin.rev ∘ y else y)

/-- The three pairs of states. -/
def pairOfStates : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

theorem state_ne {n n' : ℕ} (x : Fin (n + 1) → Fin 2) (y : Fin (n' + 1) → Fin 2) (k : Fin 3) :
    state (pairOfStates k).1 x y ≠ state (pairOfStates k).2 x y := by
  have rev : ∀ a : Fin 2, a.rev ≠ a := by decide
  intro h
  have left := congrFun h (Fin.castAdd (n' + 1) 0)
  have right := congrFun h (Fin.natAdd (n + 1) 0)
  fin_cases k
  · simp [state, pairOfStates, (rev _).symm] at left
  · simp [state, pairOfStates, (rev _).symm] at right
  · simp [state, pairOfStates, rev] at left

/-- The word length obtained from the cube lemma forces a monochromatic planar clique. -/
theorem hasClique {n n' N : ℕ} (hn : denseLength 4 4 = n)
    (hn' : denseLength 4 (denseLoss 4 4) = n') (hN : size (size (n + 1 + (n' + 1)) 2) 2 = N)
    (color : Sym2 (Fin (N + 1) → Fin 2) → Bool) : HasClique color := by
  classical
  obtain ⟨space, m, middle⟩ := exists_copies hN color
  by_contra none
  -- Label each vertex by a pair of states with the same color μ and a half where they differ.
  have label (z : (Fin n → Fin 2) × (Fin n' → Fin 2)) : ∃ c : Fin 3 × Bool × Fin 2,
      let p := state (pairOfStates c.1).1 (Fin.cons 0 z.1 : Fin (n + 1) → Fin 2)
        (Fin.cons 0 z.2 : Fin (n' + 1) → Fin 2)
      let p' := state (pairOfStates c.1).2 (Fin.cons 0 z.1 : Fin (n + 1) → Fin 2)
        (Fin.cons 0 z.2 : Fin (n' + 1) → Fin 2)
      m p = c.2.1 ∧ m p' = c.2.1 ∧
        color s(eval (copy space c.2.2) p, eval (copy space c.2.2) p') ≠ c.2.1 := by
    have two : ∀ f : Fin 3 → Bool, ∃ k, f (pairOfStates k).1 = f (pairOfStates k).2 := by decide
    obtain ⟨k, hk⟩ := two fun t => m (state t (Fin.cons 0 z.1 : Fin (n + 1) → Fin 2)
      (Fin.cons 0 z.2 : Fin (n' + 1) → Fin 2))
    by_contra all
    exact none (hasClique_of_parallel middle (state_ne _ _ k) (fun _ => .inr ⟨rfl, rfl⟩) rfl hk.symm
      (by_contra fun h => all ⟨(k, _, 0), rfl, hk.symm, h⟩)
      (by_contra fun h => all ⟨(k, _, 1), rfl, hk.symm, h⟩))
  choose c hc using label
  obtain ⟨⟨k, μ, b⟩, v, v', hv, hv', same⟩ := exists_mono_pair hn hn' (by simp) c
  -- Both parameter words get a first letter, which is constant.
  let w : Fin (n + 1) → Symb 2 4 := Fin.cons (.inl 0) v
  let w' : Fin (n' + 1) → Symb 2 4 := Fin.cons (.inl 0) v'
  have eval_w (x) : (Fin.cons 0 (fun i => value (v i) x) : Fin (n + 1) → Fin 2) = eval w x :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have eval_w' (y) : (Fin.cons 0 (fun i => value (v' i) y) : Fin (n' + 1) → Fin 2) = eval w' y :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have hw : Proper w := fun j => (hv j).elim fun i h => ⟨i.succ, h⟩
  have hw' : Proper w' := fun j => (hv' j).elim fun i h => ⟨i.succ, h⟩
  have ends (x y) := hc (fun i => value (v i) x, fun i => value (v' i) y)
  simp only [same, eval_w, eval_w'] at ends
  -- It suffices to find a five-dimensional cube whose main diagonals join the two states.
  have finish {u : Fin (n + 1 + (n' + 1)) → Symb 2 5} (hu : Proper u)
      (main : ∀ p, p 0 = 0 → ∃ x y, eval u p = state (pairOfStates k).1 (eval w x) (eval w' y) ∧
        eval u (Fin.rev ∘ p) = state (pairOfStates k).2 (eval w x) (eval w' y)) : False := by
    have twice (p : Fin 5 → Fin 2) : Fin.rev ∘ Fin.rev ∘ p = p := funext fun _ => Fin.rev_rev _
    have flip {p : Fin 5 → Fin 2} (hp : p 0 ≠ 0) : (Fin.rev ∘ p) 0 = 0 := by
      simp [Fin.eq_one_of_ne_zero _ hp]
    refine none (hasClique_of_diagonals middle hu (μ := μ) (b := b) (fun p => ?_) fun p => ?_)
    · by_cases hp : p 0 = 0
      · obtain ⟨x, y, h, -⟩ := main p hp
        exact h ▸ (ends x y).1
      · obtain ⟨x, y, -, h⟩ := main _ (flip hp)
        rw [twice] at h
        exact h ▸ (ends x y).2.1
    · by_cases hp : p 0 = 0
      · obtain ⟨x, y, h, h'⟩ := main p hp
        rw [h, h']
        exact (ends x y).2.2
      · obtain ⟨x, y, h, h'⟩ := main _ (flip hp)
        rw [twice] at h'
        rw [h, h', Sym2.eq_swap]
        exact (ends x y).2.2
  have opposite {p : Fin 5 → Fin 2} (hp : p 0 = 0) : (Fin.rev ∘ p) 0 ≠ 0 := by simp [hp]
  have tail_rev (p : Fin 5 → Fin 2) : Fin.rev ∘ Fin.tail (Fin.rev ∘ p) = Fin.tail p :=
    funext fun _ => Fin.rev_rev _
  have low {n : ℕ} (w : Fin n → Symb 2 4) {p : Fin 5 → Fin 2} (hp : p 0 = 0) :
      eval (fun i => unfix (w i)) p = eval w (Fin.tail p) := by rw [eval_unfix, ite_eq_left hp]
  have high {n : ℕ} (w : Fin n → Symb 2 4) {p : Fin 5 → Fin 2} (hp : p 0 = 0) :
      eval (fun i => unfix (w i)) (Fin.rev ∘ p) = Fin.rev ∘ eval w (Fin.tail p) := by
    rw [eval_unfix, ite_eq_right (opposite hp), tail_rev]
  have reversed {n : ℕ} (w : Fin n → Symb 2 5) (p) :
      eval (fun i => revSymb (w i)) p = Fin.rev ∘ eval w p := funext fun i => value_revSymb _ _
  have back {n : ℕ} (x : Fin n → Fin 2) : Fin.rev ∘ Fin.rev ∘ x = x :=
    funext fun _ => Fin.rev_rev _
  have unfixed : Proper fun i => unfix (w i) := hw.unfix (i := 0) rfl
  have unfixed' : Proper fun i => unfix (w' i) := hw'.unfix (i := 0) rfl
  fin_cases k
  · refine finish (unfixed.append_left fun i => .inl (eval w' 0 i)) fun p hp =>
      ⟨Fin.tail p, 0, ?_, ?_⟩ <;> rw [eval_append]
    · rw [low w hp]; rfl
    · rw [high w hp]; rfl
  · refine finish (unfixed'.append_right fun i => .inl (eval w 0 i)) fun p hp =>
      ⟨0, Fin.tail p, ?_, ?_⟩ <;> rw [eval_append]
    · rw [low w' hp]; rfl
    · rw [high w' hp]; rfl
  · refine finish (unfixed'.append_right fun i => revSymb (unfix (w i))) fun p hp =>
      ⟨Fin.tail p, Fin.tail p, ?_, ?_⟩ <;> rw [eval_append, reversed]
    · rw [low w hp, low w' hp]; rfl
    · rw [high w hp, high w' hp, back]; rfl

/-- A dimension below Lipka's bound forces a monochromatic planar clique. The dimension stays
behind an existential quantifier so that nothing tries to compute it. -/
theorem exists_dimension : ∃ n, n < arrow 2 2 (arrow 2 2 5138) ∧
    ∀ color : Sym2 (Fin n → Fin 2) → Bool, HasClique color :=
  ⟨_, size_lt_tower (l := 75 + 1 + (1200 + 1)) (by decide),
    hasClique (n := 75) (n' := 1200) (by decide) (by decide) rfl⟩

end SignedWord
end Googology
