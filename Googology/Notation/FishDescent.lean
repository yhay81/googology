import Googology.Notation.FishThree
import Googology.Notation.TreeDescent

/-!
# Fish's third construction computed by a sequence of trees

In `TreeDescent` a branch of the current tree is a task, and working it off enlarges the free
budget. Here `Computes l f` says that the branch whose own branches are l takes a free budget of
2 W x to at least 2 W · f(x), where W bounds its size. Fish's transformations of functions act on
such branches by adding one more branch.

* `sRow 0` turns f into x ↦ f^x(x). It adds a single vertex: the task is traded for x copies of
  the task without that vertex.
* If T adds the branch c, then the star of T, which applies T x times before it evaluates at x,
  adds a branch that may be traded for x copies of c. So `sRow n` adds the star with n leaves.
* `ssOne` takes the row from the argument. It adds a path of three vertices, since this path may be
  traded for any star. Its star adds the same path with one more leaf at the root.

Each trade also adds a cherry, whose power of two pays for the sizes. The third Fish number applies
the star of `ssOne` 63 times to the successor and iterates the result 63 times. This takes a branch
with 255 vertices, and one more vertex for the last iteration.
-/

namespace Googology.Code

open Fish

/-- Working off the tree with branches l takes a budget of 2 W x to 2 W · f(x). -/
structure Computes (l : List Code) (f : ℕ → ℕ) : Prop where
  large : ∀ N, 1 ≤ N → 2 ≤ (ofList l).rank N
  le : ∀ x, 10 ≤ x → x ≤ f x
  reach : ∀ {W x e : ℕ} {g : List Code}, (ofList l).size ≤ W → 8 ≤ W → 10 ≤ x →
    Reach g (2 * W * f x) e → Reach (ofList l :: g) (2 * W * x) e

/-- The transformation T of functions adds the branches cs. -/
def Adds (cs : List Code) (T : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∀ l f, Computes l f → Computes (cs ++ l) (T f)

private theorem rank_cons (N : ℕ) (c : Code) (l : List Code) :
    (ofList (c :: l)).rank N = N ^ c.rank N + (ofList l).rank N := rfl

namespace Computes

variable {l : List Code} {f : ℕ → ℕ}

/-- A cherry computes a power of two, and so the successor. -/
theorem succ : Computes [leaf, leaf] Nat.succ where
  large N _ := by simp [rank_ofList, rank]
  le x _ := Nat.le_succ x
  reach {W x e g} _ hW hx run := by
    refine Reach.power (run.mono ?_)
    have ten : 2 * W * 10 ≤ 2 * W * x := Nat.mul_le_mul_left _ hx
    have power := square_le_power (z := 2 * W * x) (by omega)
    rw [Nat.succ_eq_add_one, Nat.mul_succ]
    nlinarith

private theorem large_cons (h : Computes l f) (c : Code) (N : ℕ) (hN : 1 ≤ N) :
    2 < (ofList (c :: l)).rank N := by
  have := h.large N hN
  have : 0 < N ^ c.rank N := Nat.pow_pos hN
  rw [rank_cons]
  omega

private theorem cherry (h : Computes l f) (c : Code) : Drop (star 2) (ofList (c :: l)) :=
  fun N hN => by rw [rank_star]; exact h.large_cons c N ((size_pos _).trans hN)

private theorem iterate (h : Computes l f) {W e : ℕ} {g : List Code} (size : (ofList l).size ≤ W)
    (hW : 8 ≤ W) (n : ℕ) {x : ℕ} (hx : 10 ≤ x) (run : Reach g (2 * W * f^[n] x) e) :
    Reach (List.replicate n (ofList l) ++ g) (2 * W * x) e := by
  induction n generalizing x with
  | zero => exact run
  | succ n ih => exact h.reach size hW hx (ih (hx.trans (h.le x hx)) run)

private theorem le_iterate (h : Computes l f) {x : ℕ} (hx : 10 ≤ x) (n : ℕ) : x ≤ f^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (h.le _ (hx.trans ih))

end Computes

namespace Adds

/-- One more vertex lets the argument decide how often the function is applied. -/
theorem sRow_zero : Adds [leaf] (sRow 0) := fun l f h => {
  large := fun N hN => (h.large_cons leaf N hN).le
  le := fun x hx => h.le_iterate hx x
  reach := fun {W x e g} size hW hx run => by
    have size' : (ofList l).size + 1 ≤ W := size
    have copies : x * (ofList l).size ≤ x * W := Nat.mul_le_mul_left x (by omega)
    have large : 80 ≤ W * x := Nat.mul_le_mul hW hx
    have power := square_le_power (z := W * x) (by omega)
    have total_eq : total (star 2 :: List.replicate x (ofList l)) = 3 + x * (ofList l).size := by
      simp [size_star]
    refine Reach.trade (bs := star 2 :: List.replicate x (ofList l)) (r' := W * x) ?_ ?_ ?_
      (Reach.power ((h.iterate (by omega) hW x hx run).mono ?_))
    · simp only [List.mem_cons]
      rintro _ (rfl | hb)
      · exact h.cherry leaf
      · rw [List.eq_of_mem_replicate hb]
        exact Drop.ofList (bs := []) (by simp) l
    · rw [total_eq]; nlinarith
    · rw [total_eq]; nlinarith
    · nlinarith }

/-- Take the transformation from the argument. The branch c may be traded for the branches that
the transformation adds at the given argument. -/
theorem diagonal {c : Code} {bs : ℕ → List Code} {S : ℕ → (ℕ → ℕ) → ℕ → ℕ}
    (drop : ∀ x, ∀ b ∈ bs x, Drop b c) (size_bs : ∀ x, 1 ≤ x → total (bs x) ≤ x * c.size)
    (adds : ∀ x, Adds (bs x) (S x)) : Adds [c] fun f x => S x f x := fun l f h => {
  large := fun N hN => (h.large_cons c N hN).le
  le := fun x hx => (adds x l f h).le x hx
  reach := fun {W x e g} size hW hx run => by
    have size_eq : (ofList ([c] ++ l)).size = c.size + total l + 1 := by
      rw [size_ofList, total_append, total_cons, total_nil]; rfl
    rw [size_eq] at size
    have more := (size_bs x (by omega)).trans (Nat.mul_le_mul_left x (show c.size ≤ W by omega))
    have ten : W * 10 ≤ W * x := Nat.mul_le_mul_left W hx
    have small : (ofList (bs x ++ l)).size ≤ W * x + W := by
      rw [size_ofList, total_append, Nat.mul_comm W x]; omega
    have power := square_le_power (z := W * x / 2) (by omega)
    have half : W * x ≤ 2 * (W * x / 2) + 1 := by omega
    refine Reach.trade (bs := [star 2, ofList (bs x ++ l)]) (r' := W * x / 2) ?_ ?_ ?_
      (Reach.power (((adds x l f h).reach small (by omega) hx (run.mono ?_)).mono
        (le_trans ?_ power)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      exacts [h.cherry c, Drop.ofList (drop x) l]
    · simp only [total_cons, total_nil, size_star, mul_assoc]; omega
    · simp only [total_cons, total_nil, size_star, mul_assoc]; omega
    · gcongr; omega
    · generalize W * x / 2 = z at half ⊢
      nlinarith }

theorem iterate {c : Code} {T : (ℕ → ℕ) → ℕ → ℕ} (h : Adds [c] T) (n : ℕ) :
    Adds (List.replicate n c) T^[n] := by
  induction n with
  | zero => exact fun _ _ hf => hf
  | succ n ih =>
    intro l f hf
    rw [Function.iterate_succ_apply']
    exact h _ _ (ih l f hf)

/-- The star of a transformation. -/
theorem star {c d : Code} {T : (ℕ → ℕ) → ℕ → ℕ} (h : Adds [c] T) (drop : Drop c d)
    (size : c.size ≤ d.size) : Adds [d] (Fish.star T) :=
  diagonal (S := fun x => T^[x]) (fun _ _ hb => by rwa [List.eq_of_mem_replicate hb])
    (fun x _ => by rw [total_replicate]; exact Nat.mul_le_mul_left x size) h.iterate

theorem sRow (n : ℕ) : Adds [Code.star n] (Fish.sRow n) := by
  induction n with
  | zero => exact sRow_zero
  | succ n ih =>
    exact ih.star (drop_star (Nat.lt_succ_self n)) (by rw [size_star, size_star]; omega)

/-- A path of three vertices may be traded for any star. -/
theorem ssOne : Adds [ofList [Code.star 1]] Fish.ssOne :=
  diagonal (S := fun x => Fish.sRow (x - 1)) (bs := fun x => [Code.star (x - 1)])
    (fun x b hb N hN => by
      rw [List.mem_singleton.mp hb, size_star] at hN
      rw [List.mem_singleton.mp hb]
      simpa [rank_star, rank_ofList] using Nat.lt_of_succ_le hN)
    (fun x hx => by simp only [total_cons, total_nil, size_star, size_ofList]; omega)
    fun x => sRow (x - 1)

end Adds

/-! ### The third Fish number -/

/-- Its rank corresponds to ω + n. -/
private def path (n : ℕ) : Code := ofList (List.replicate n leaf ++ [star 1])

private theorem drop_path (n : ℕ) : Drop (path n) (path (n + 1)) :=
  Drop.ofList (bs := []) (by simp) _

/-- The star of `ssOne` adds a path of three vertices with one more leaf at the root. -/
private theorem adds_star_ssOne : Adds [path 1] (Fish.star ssOne) :=
  Adds.ssOne.star (drop_path 0) (by decide)

/-- The branches for 63 stars of `ssOne`, and one more vertex for the final iteration. -/
private def fishBranches : List Code := leaf :: (List.replicate 63 (path 1) ++ [leaf, leaf])

private theorem size_fishBranches : (ofList fishBranches).size = 256 := by decide

private theorem computes_fish :
    Computes fishBranches (sRow 0 ((Fish.star ssOne)^[63] Nat.succ)) :=
  Adds.sRow_zero _ _ (adds_star_ssOne.iterate 63 _ _ Computes.succ)

/-- A star may be traded for if some branch at the root is more than a single vertex. -/
private theorem drop_star_of_mem {i : ℕ} {l : List Code} {b : Code} (hb : Drop leaf b)
    (mem : b ∈ l) : Drop (star i) (ofList l) := fun N hN => by
  rw [size_star] at hN
  have := hb N (by change 1 ≤ N; omega)
  have := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp this) N
  have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun a => N ^ a.rank N) mem)
  rw [rank_star, rank_ofList]
  omega

/-- Starting with eight vertices, unlabelled trees outlast the third Fish number. -/
theorem exists_run_fish : ∃ e, ((Fish.star ssOne)^[63] Nat.succ)^[63] 3 + 11 ≤ e ∧
    BadRun size (fun s t => ∃ f, IsHom s t f) (fun _ => True) 8 e := by
  have value : ((Fish.star ssOne)^[63] Nat.succ)^[63] 3 ≤
      sRow 0 ((Fish.star ssOne)^[63] Nat.succ) 63 :=
    ((nice_ssOne.star.iterate 63).good _ goodFn_succ.pos).iterate_mono (by decide) (by decide) 63
  generalize hv : sRow 0 ((Fish.star ssOne)^[63] Nat.succ) 63 = v at value
  have large : 63 ≤ v := hv ▸ computes_fish.le 63 (by decide)
  refine ⟨2 * 256 * v + 1, by omega, BadRun.mono (fun _ _ => True.intro)
    (?_ : Reach [ofList [leaf, ofList [star 1, star 1]]] 0 _)⟩
  have hleaf : Drop leaf (star 1) := drop_star Nat.zero_lt_one
  have hsum : Drop leaf (ofList [star 1, star 1]) := drop_star_of_mem (i := 0) hleaf (by simp)
  have hpath (n : ℕ) : Drop leaf (path (n + 1)) := fun N hN =>
    Nat.add_pos_left (Nat.pow_pos hN) _
  have two {P : Code → Prop} {a b : Code} (ha : P a) (hb : P b) : ∀ c ∈ [a, b], P c := by
    simp [ha, hb]
  refine Reach.trade (bs := [leaf, ofList [ofList [star 1, star 1]]]) (r' := 1)
    (two (drop_star_of_mem (i := 0) hsum (by simp)) (Drop.ofList (bs := []) (by simp) _))
    (by decide) (by decide) (Reach.drop_leaf ?_)
  refine Reach.trade (bs := [star 1, ofList [leaf, path 2]]) (r' := 1)
    (two (drop_star_of_mem hsum (by simp)) (Drop.ofList (bs := [leaf, path 2]) (two hsum ?_) []))
    (by decide) (by decide) (Reach.double ?_)
  · exact Drop.ofList (bs := [leaf, leaf]) (two hleaf hleaf) [star 1]
  refine Reach.trade (bs := [star 3, star 2, ofList [path 2]]) (r' := 1) ?_ (by decide)
    (by decide) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    exacts [drop_star_of_mem (hpath 1) (by simp), drop_star_of_mem (hpath 1) (by simp),
      Drop.ofList (bs := []) (by simp) _]
  refine Reach.trade (bs := [star 1, star 2]) (r' := 1)
    (two (drop_star (by decide)) (drop_star (by decide))) (by decide)
    (by decide) (Reach.double (Reach.power (Reach.power ?_)))
  refine Reach.trade (bs := [ofList fishBranches]) (r' := 2 * 256 * 63) ?_ ?_ ?_
    (computes_fish.reach size_fishBranches.le (by decide) (by decide) (hv ▸ Reach.done _))
  · simp only [List.mem_singleton]
    rintro _ rfl
    refine Drop.ofList (bs := fishBranches) (fun b hb => ?_) []
    simp only [fishBranches, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hb
    obtain rfl | ⟨-, rfl⟩ | rfl | rfl := hb
    exacts [hpath 1, drop_path 1, hpath 1, hpath 1]
  all_goals simp only [total_cons, total_nil, size_fishBranches]; decide

end Googology.Code
