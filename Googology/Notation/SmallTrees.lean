import Googology.Notation.TreeFamilies

/-!
# Paths, stars and other simple trees

These are the trees and families from which the cases of `WeakTreeBound` are put together. The rules
for embeddings between them are about roots with one, two or more branches.
-/

namespace Googology.TreeBounds

open Code CodeOrder

/-! ## Small trees and simple families -/

/-- A new root below a. -/
def up (a : Code) : Code := cons a leaf

/-- A root with the two branches a and b. -/
def pair (a b : Code) : Code := cons a (cons b leaf)

/-- The path with n + 1 vertices. -/
def path : ℕ → Code
  | 0 => leaf
  | n + 1 => up (path n)

/-- A root with n leaves. -/
def star : ℕ → Code
  | 0 => leaf
  | n + 1 => cons leaf (star n)

/-- The tree with two branches, one with two vertices and one with one. -/
def bent : Code := pair (path 1) leaf

/-- A stem of n vertices below a. -/
def stem : ℕ → Code → Code
  | 0, a => a
  | n + 1, a => up (stem n a)

theorem leaf_fits (t : Code) : Fits leaf t := (Rooted.leaf t).fits

theorem fits_cons {a a' : Code} (h : Fits a a') (b : Code) : Fits (up a) (cons a' b) :=
  (Rooted.cons h (Rooted.leaf b)).fits

theorem fits_pair {a a' b b' : Code} (h : Fits a a') (h' : Fits b b') (c : Code) :
    Fits (pair a b) (cons a' (cons b' c)) :=
  (Rooted.cons h (Rooted.cons h' (Rooted.leaf c))).fits

theorem fits_pair_swap {a a' b b' : Code} (h : Fits a a') (h' : Fits b b') (c : Code) :
    Fits (pair a b) (cons b' (cons a' c)) :=
  (fits_pair h h' c).trans (Rooted.swap _ _ _).fits

theorem stem_mono {a b : Code} (h : Fits a b) : ∀ m n : ℕ, m ≤ n → Fits (stem m a) (stem n b)
  | 0, 0, _ => h
  | 0, n + 1, _ => (stem_mono h 0 n n.zero_le).branch leaf
  | m + 1, n + 1, hmn => fits_cons (stem_mono h m n (Nat.le_of_succ_le_succ hmn)) leaf

theorem path_eq_stem : ∀ n, path n = stem n leaf
  | 0 => rfl
  | n + 1 => congrArg up (path_eq_stem n)

theorem path_mono {m n : ℕ} (h : m ≤ n) : Fits (path m) (path n) := by
  rw [path_eq_stem, path_eq_stem]
  exact stem_mono (Fits.refl leaf) _ _ h

theorem star_mono : ∀ m n : ℕ, m ≤ n → Rooted (star m) (star n)
  | 0, _, _ => Rooted.leaf _
  | m + 1, n + 1, h => Rooted.cons (Fits.refl leaf) (star_mono m n (Nat.le_of_succ_le_succ h))

theorem size_stem (a : Code) : ∀ n, (stem n a).size = a.size + n
  | 0 => rfl
  | n + 1 => by
    change 1 + (stem n a).size = _
    rw [size_stem a n]
    omega

theorem size_star : ∀ n, (star n).size = n + 1
  | 0 => rfl
  | n + 1 => by
    change (star n).size + 1 = _
    rw [size_star n]

/-! ## The order of the branches -/

/-- The same tree, up to the order of the branches. -/
def Same (s t : Code) : Prop := Rooted s t ∧ Rooted t s

theorem Same.refl (t : Code) : Same t t := ⟨Rooted.refl t, Rooted.refl t⟩

theorem Same.trans {s t u : Code} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Same.cons (a : Code) {s t : Code} (h : Same s t) : Same (cons a s) (cons a t) :=
  ⟨Rooted.cons (Fits.refl a) h.1, Rooted.cons (Fits.refl a) h.2⟩

theorem Same.swap (a b c : Code) :
    Same (Code.cons a (Code.cons b c)) (Code.cons b (Code.cons a c)) :=
  ⟨Rooted.swap a b c, Rooted.swap b a c⟩

theorem Same.fits {s t : Code} (h : Same s t) : Fits s t ∧ Fits t s := ⟨h.1.fits, h.2.fits⟩

/-! ## Branches from a growing sequence -/

/-- Trees g 0, g 1, … that start with a single vertex and grow. They serve as branches. -/
structure Growing (g : ℕ → Code) : Prop where
  zero : g 0 = leaf
  mono : ∀ m n, m ≤ n → Fits (g m) (g n)
  size : ∀ n, n + 1 ≤ (g n).size

theorem growing_star : Growing star :=
  ⟨rfl, fun m n h => (star_mono m n h).fits, fun n => (size_star n).ge⟩

theorem growing_path : Growing path :=
  ⟨rfl, fun _ _ => path_mono, fun n => by rw [path_eq_stem, size_stem, size]; omega⟩

/-- No branch, or the branch g n. -/
def opt (g : ℕ → Code) : ℕ → Code → Code
  | 0, r => r
  | n + 1, r => cons (g n) r

/-- The branch a, repeated n times. -/
def reps (a : Code) : ℕ → Code → Code
  | 0, r => r
  | n + 1, r => cons a (reps a n r)

theorem size_opt {g : ℕ → Code} (hg : Growing g) (r : Code) : ∀ n, r.size + n ≤ (opt g n r).size
  | 0 => le_rfl
  | n + 1 => Nat.add_le_add_left (hg.size n) _

theorem opt_mono {g : ℕ → Code} (hg : Growing g) {r r' : Code} (h : Rooted r r') :
    ∀ m n : ℕ, m ≤ n → Rooted (opt g m r) (opt g n r')
  | 0, 0, _ => h
  | 0, _ + 1, _ => h.skip _
  | m + 1, n + 1, hmn => Rooted.cons (hg.mono m n (Nat.le_of_succ_le_succ hmn)) h

theorem reps_mono (a : Code) {r r' : Code} (h : Rooted r r') :
    ∀ m n : ℕ, m ≤ n → Rooted (reps a m r) (reps a n r')
  | 0, 0, _ => h
  | 0, n + 1, _ => (reps_mono a h 0 n n.zero_le).skip a
  | m + 1, n + 1, hmn => Rooted.cons (Fits.refl a) (reps_mono a h m n (Nat.le_of_succ_le_succ hmn))

theorem cons_reps (a b r : Code) : ∀ n, Same (cons a (reps b n r)) (reps b n (cons a r))
  | 0 => Same.refl _
  | n + 1 => (Same.swap a b _).trans (Same.cons b (cons_reps a b r n))

/-! ## Families from families -/

/-- A new root below the trees of a family. -/
def Family.up (F : Family) : Family :=
  ⟨F.dim, fun u => TreeBounds.up (F.code u), fun _ _ h => fits_cons (F.mono _ _ h) leaf⟩

/-- A stem of any length below the trees of a family. -/
def Family.stems (F : Family) : Family :=
  ⟨F.dim + 1, fun u => stem (u 0) (F.code (Fin.tail u)),
    fun _ _ h => stem_mono (F.mono _ _ fun i => h i.succ) _ _ (h 0)⟩

/-- A root with a branch of each of two families. -/
def Family.pair (F G : Family) : Family :=
  ⟨F.dim + G.dim, fun u => TreeBounds.pair (F.code fun i => u (Fin.castAdd _ i))
      (G.code fun i => u (Fin.natAdd _ i)),
    fun _ _ h => fits_pair (F.mono _ _ fun _ => h _) (G.mono _ _ fun _ => h _) leaf⟩

theorem mem_up {F : Family} {a : Code} (h : a ∈ F.trees) : up a ∈ F.up.trees := by
  obtain ⟨u, ⟨h1, h2⟩, small⟩ := h
  refine ⟨u, ⟨fits_cons h1 leaf, fits_cons h2 leaf⟩, small.trans ?_⟩
  simp only [up, size]
  omega

theorem mem_stems {F : Family} {a : Code} (h : a ∈ F.trees) : a ∈ F.stems.trees := by
  obtain ⟨u, hu, small⟩ := h
  refine ⟨Fin.cons (α := fun _ => ℕ) 0 u, hu, (Fin.sum_univ_succ _).trans_le ?_⟩
  simpa using small

theorem up_mem_stems {F : Family} {a : Code} (h : a ∈ F.stems.trees) : up a ∈ F.stems.trees := by
  obtain ⟨u, ⟨h1, h2⟩, small⟩ := h
  change Fin (F.dim + 1) → ℕ at u
  refine ⟨Fin.cons (α := fun _ => ℕ) (u 0 + 1) (Fin.tail u), ⟨fits_cons h1 leaf, fits_cons h2 leaf⟩,
    (Fin.sum_univ_succ _).trans_le ?_⟩
  have small := (Fin.sum_univ_succ u).symm.trans_le small
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, up, size] at small ⊢
  omega

theorem stem_mem_stems {F : Family} {a : Code} (h : a ∈ F.stems.trees) :
    ∀ n, stem n a ∈ F.stems.trees
  | 0 => h
  | n + 1 => up_mem_stems (stem_mem_stems h n)

theorem mem_pair {F G : Family} {a b : Code} (ha : a ∈ F.trees) (hb : b ∈ G.trees) :
    pair a b ∈ (F.pair G).trees := by
  obtain ⟨u, ⟨h1, h2⟩, small⟩ := ha
  obtain ⟨v, ⟨h3, h4⟩, small'⟩ := hb
  refine ⟨Fin.append u v, ?_, ?_⟩
  · simp only [Family.pair, Fin.append_left, Fin.append_right]
    exact ⟨fits_pair h1 h3 leaf, fits_pair h2 h4 leaf⟩
  · refine (Fin.sum_univ_add _).trans_le ?_
    simp only [Fin.append_left, Fin.append_right, pair, size]
    omega

theorem mem_pair_swap {F G : Family} {a b : Code} (ha : a ∈ F.trees) (hb : b ∈ G.trees) :
    pair b a ∈ (F.pair G).trees := by
  obtain ⟨u, ⟨h1, h2⟩, small⟩ := mem_pair ha hb
  have same := (Same.swap b a leaf).fits
  refine ⟨u, ⟨same.1.trans h1, h2.trans same.2⟩, small.trans ?_⟩
  simp only [pair, size]
  omega

end Googology.TreeBounds
