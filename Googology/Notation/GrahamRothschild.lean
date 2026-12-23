import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# The Graham–Rothschild theorem for edges of the binary cube

Every finite coloring of the pairs of points of a large binary cube is constant on the pairs of
points of some d-dimensional subcube. Coordinates of a subcube may be constant, copy a variable
or reverse a variable. The proof uses the Hales–Jewett theorem and has three stages. Call the
first coordinate where two points differ the *position* of their edge, and the common part before
it the *prefix*.

1. An edge with position 0 is a pair `0y`, `1z`, so it is a word over the four letters `(0,0)`,
   `(0,1)`, `(1,0)`, `(1,1)`. Hales–Jewett makes the color of such words constant on a subspace.
   Constant letters `(0,1)` and `(1,0)` of the subspace become copies and reversals of the first
   variable. Repeating this for the remaining coordinates, with one color for each value of the
   first one, leaves a color that depends only on position and prefix.
2. A combinatorial line over the letters 0 and 1, placed before the other coordinates, makes the
   colors of all edges behind it independent of the point of the line. Repeating this
   removes the prefix, and the color depends only on the position.
3. By the pigeonhole principle many positions have the same color. Fix all other coordinates.
-/

namespace Googology
namespace GrahamRothschild

open Combinatorics

/-- Points of the n-dimensional binary cube. -/
abbrev Point (n : ℕ) := Fin n → Fin 2

/-- A map that embeds a d-dimensional cube: each coordinate is constant, a variable or a reversed
variable, and every variable occurs. -/
def IsCube {d n : ℕ} (f : Point d → Point n) : Prop :=
  ∃ (space : Subspace (Fin d) (Fin 2) (Fin n)) (flip : Fin n → Bool),
    ∀ x i, f x i = if flip i then (space x i).rev else space x i

theorem IsCube.id (n : ℕ) : IsCube (fun x : Point n => x) :=
  ⟨⟨Sum.inr, fun e => ⟨e, rfl⟩⟩, fun _ => false, fun _ _ => rfl⟩

theorem IsCube.comp {d m n : ℕ} {f : Point m → Point n} {g : Point d → Point m}
    (hf : IsCube f) (hg : IsCube g) : IsCube (fun x => f (g x)) := by
  obtain ⟨s, p, hs⟩ := hf
  obtain ⟨t, q, ht⟩ := hg
  refine ⟨⟨fun i => (s.idxFun i).elim Sum.inl t.idxFun, fun e => ?_⟩,
    fun i => xor (p i) ((s.idxFun i).elim (fun _ => false) q), fun x i => ?_⟩
  · obtain ⟨j, hj⟩ := t.proper e
    obtain ⟨i, hi⟩ := s.proper j
    exact ⟨i, by simp [hi, hj]⟩
  · cases hi : s.idxFun i with
    | inl a => simp [Subspace.coe_apply, hi, hs]
    | inr j => cases hp : p i <;> cases hq : q j <;> simp [Subspace.coe_apply, hi, hp, hq, hs, ht]

/-- The points `p` and `q` differ at `k` and agree before it. -/
def FirstDiff {n : ℕ} (p q : Point n) (k : Fin n) : Prop := (∀ j < k, p j = q j) ∧ p k ≠ q k

theorem exists_firstDiff {n : ℕ} {p q : Point n} (h : p ≠ q) : ∃ k, FirstDiff p q k := by
  obtain ⟨k, hk, least⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {k | p k ≠ q k}
    (Function.ne_iff.mp h)
  exact ⟨k, fun j hj => not_not.mp fun hne => least j hne hj, hk⟩

/-- The color of an edge depends only on its position and its prefix. -/
def PrefixOnly {n : ℕ} {κ : Type} (c : Sym2 (Point n) → κ) : Prop :=
  ∀ k p q p' q', FirstDiff p q k → FirstDiff p' q' k → (∀ j < k, p j = p' j) →
    c s(p, q) = c s(p', q')

/-- Fill in a subspace of words over pairs of bits. The value `a` of the first variable selects
one side of each constant pair, and `y` gives the values of the other variables. -/
def fill {m n : ℕ} (s : Subspace (Fin m) (Fin 2 × Fin 2) (Fin n)) (a : Fin 2) (y : Point m) :
    Point n :=
  fun j => (s.idxFun j).elim (fun b => if a = 0 then b.1 else b.2) y

theorem fill_zero {m n : ℕ} (s : Subspace (Fin m) (Fin 2 × Fin 2) (Fin n)) (y z : Point m) :
    fill s 0 y = fun j => (s (fun e => (y e, z e)) j).1 := by
  ext j
  cases h : s.idxFun j <;> simp [fill, Subspace.coe_apply, h]

theorem fill_one {m n : ℕ} (s : Subspace (Fin m) (Fin 2 × Fin 2) (Fin n)) (y z : Point m) :
    fill s 1 z = fun j => (s (fun e => (y e, z e)) j).2 := by
  ext j
  cases h : s.idxFun j <;> simp [fill, Subspace.coe_apply, h]

theorem isCube_fill {d m n : ℕ} (s : Subspace (Fin m) (Fin 2 × Fin 2) (Fin n))
    {g : Point d → Point m} (hg : IsCube g) :
    IsCube (fun x : Point (d + 1) => (Fin.cons (x 0) (fill s (x 0) (g (Fin.tail x))) :
      Point (n + 1))) := by
  obtain ⟨t, q, ht⟩ := hg
  refine ⟨⟨Fin.cons (Sum.inr 0) fun j => (s.idxFun j).elim
      (fun b => if b.1 = b.2 then Sum.inl b.1 else Sum.inr 0)
      (fun e => (t.idxFun e).map id Fin.succ), fun e => ?_⟩,
    Fin.cons false fun j => (s.idxFun j).elim (fun b => decide (b.1 = 1 ∧ b.2 = 0)) q,
    fun x i => ?_⟩
  · refine Fin.cases ⟨0, rfl⟩ (fun e => ?_) e
    obtain ⟨j, hj⟩ := t.proper e
    obtain ⟨i, hi⟩ := s.proper j
    exact ⟨i.succ, by simp [hi, hj]⟩
  · refine Fin.cases (by simp [Subspace.coe_apply]) (fun j => ?_) i
    cases hj : s.idxFun j with
    | inl b =>
      obtain ⟨b, b'⟩ := b
      generalize hx : x 0 = a
      fin_cases b <;> fin_cases b' <;> fin_cases a <;>
        simp [Subspace.coe_apply, fill, hj, hx]
    | inr e =>
      cases he : t.idxFun e <;> simp [Subspace.coe_apply, fill, hj, ht, he, Fin.tail]

/-- A line before a cube embeds a cube with one more variable. -/
theorem isCube_append {d m n : ℕ} (l : Subspace (Fin 1) (Fin 2) (Fin n))
    {g : Point d → Point m} (hg : IsCube g) :
    IsCube (fun x : Point (d + 1) => Fin.append (l fun _ => x 0) (g (Fin.tail x))) := by
  obtain ⟨t, q, ht⟩ := hg
  refine ⟨⟨Fin.append (fun i => (l.idxFun i).map id fun _ => 0)
      (fun j => (t.idxFun j).map id Fin.succ), fun e => ?_⟩,
    Fin.append (fun _ => false) q, fun x i => ?_⟩
  · refine Fin.cases ?_ (fun e => ?_) e
    · obtain ⟨i, hi⟩ := l.proper 0
      exact ⟨Fin.castAdd m i, by simp [hi]⟩
    · obtain ⟨j, hj⟩ := t.proper e
      exact ⟨Fin.natAdd n j, by simp [hj]⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · cases hi : l.idxFun i <;> simp [Subspace.coe_apply, hi]
    · cases hj : t.idxFun j <;> simp [Subspace.coe_apply, hj, ht, Fin.tail]

theorem FirstDiff.tail {n : ℕ} {p q : Point (n + 1)} {k : Fin n} (h : FirstDiff p q k.succ) :
    FirstDiff (Fin.tail p) (Fin.tail q) k :=
  ⟨fun j hj => h.1 j.succ (Fin.succ_lt_succ_iff.mpr hj), h.2⟩

theorem FirstDiff.append_left {m n : ℕ} {l l' : Point n} {k : Fin n} (h : FirstDiff l l' k)
    (y z : Point m) : FirstDiff (Fin.append l y) (Fin.append l' z) (Fin.castAdd m k) := by
  refine ⟨fun j hj => ?_, by simpa using h.2⟩
  have hjk : j.val < k.val := hj
  have := h.1 ⟨j, hjk.trans k.isLt⟩ hjk
  rw [show j = Fin.castAdd m ⟨j, hjk.trans k.isLt⟩ from rfl]
  simpa only [Fin.append_left] using this

theorem append_eq_of_lt {m n : ℕ} (l : Point n) {y z : Point m} {k : Fin m}
    (h : ∀ j < k, y j = z j) : ∀ j < Fin.natAdd n k, Fin.append l y j = Fin.append l z j := by
  intro j
  refine Fin.addCases (fun j _ => by simp) (fun j hj => ?_) j
  simpa using h j (by simpa using hj)

theorem FirstDiff.append_right {m n : ℕ} {y z : Point m} {k : Fin m} (h : FirstDiff y z k)
    (l : Point n) : FirstDiff (Fin.append l y) (Fin.append l z) (Fin.natAdd n k) :=
  ⟨append_eq_of_lt l h.1, by simpa using h.2⟩

/-- To color all edges with position 0, it is enough to color the pairs `0y`, `1z`. -/
theorem color_position_zero {n : ℕ} {κ : Type} {c : Sym2 (Point (n + 1)) → κ} {col : κ}
    (h : ∀ p q, p 0 = 0 → q 0 = 1 → c s(p, q) = col) {p q : Point (n + 1)}
    (hpq : p 0 ≠ q 0) : c s(p, q) = col := by
  obtain ⟨hp, hq⟩ | ⟨hp, hq⟩ : p 0 = 0 ∧ q 0 = 1 ∨ q 0 = 0 ∧ p 0 = 1 := by omega
  · exact h p q hp hq
  · rw [Sym2.eq_swap]
    exact h q p hp hq

/-- Stage 1: some subcube has colors that depend only on position and prefix. -/
theorem exists_prefixOnly (m : ℕ) : ∀ (κ : Type) [Finite κ], ∃ n, ∀ c : Sym2 (Point n) → κ,
    ∃ f : Point m → Point n, IsCube f ∧ PrefixOnly (fun e => c (e.map f)) := by
  induction m with
  | zero => exact fun κ _ => ⟨0, fun c => ⟨_, IsCube.id 0, fun k => k.elim0⟩⟩
  | succ m ih =>
    intro κ _
    obtain ⟨M, hM⟩ := ih (Fin 2 → κ)
    obtain ⟨N, hN⟩ := Subspace.exists_mono_in_high_dimension_fin (Fin 2 × Fin 2) κ (Fin M)
    refine ⟨N + 1, fun c => ?_⟩
    obtain ⟨s, col, hs⟩ := hN fun b =>
      c s(Fin.cons 0 fun j => (b j).1, Fin.cons 1 fun j => (b j).2)
    obtain ⟨v, hv, hpre⟩ := hM fun e a => c (e.map fun y => Fin.cons a (fill s a y))
    refine ⟨_, isCube_fill s hv, fun k => ?_⟩
    refine Fin.cases (fun p q p' q' h h' _ => ?_) (fun k p q p' q' h h' hp => ?_) k
    · have zero {p q : Point (m + 1)} (hpq : p 0 ≠ q 0) :
          c (s(p, q).map fun x => Fin.cons (x 0) (fill s (x 0) (v (Fin.tail x)))) = col := by
        refine color_position_zero (c := fun e => c (e.map _)) (fun p q hp hq => ?_) hpq
        rw [Sym2.map_mk, hp, hq, fill_zero s _ (v (Fin.tail q)), fill_one s (v (Fin.tail p))]
        exact hs _
      exact (zero h.2).trans (zero h'.2).symm
    · have key := congrFun (hpre k _ _ _ _ h.tail h'.tail fun j hj =>
        hp j.succ (Fin.succ_lt_succ_iff.mpr hj)) (p 0)
      have hq : q 0 = p 0 := (h.1 0 k.succ_pos).symm
      have hp' : p' 0 = p 0 := (hp 0 k.succ_pos).symm
      have hq' : q' 0 = p 0 := (h'.1 0 k.succ_pos).symm.trans hp'
      simpa only [Sym2.map_mk, hq, hp', hq'] using key

/-- Stage 2: if colors depend only on position and prefix, some subcube has colors that depend
only on the position. -/
theorem exists_positionOnly (d : ℕ) (κ : Type) [Finite κ] : ∃ n, ∀ c : Sym2 (Point n) → κ,
    PrefixOnly c → ∃ f : Point d → Point n, IsCube f ∧
      ∃ col : Fin d → κ, ∀ p q k, FirstDiff p q k → c s(f p, f q) = col k := by
  induction d with
  | zero => exact ⟨0, fun c _ => ⟨_, IsCube.id 0, fun k => k.elim0, fun _ _ k => k.elim0⟩⟩
  | succ d ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := Subspace.exists_mono_in_high_dimension_fin (Fin 2)
      (Sym2 (Point m) → κ) (Fin 1)
    refine ⟨n + m, fun c hc => ?_⟩
    obtain ⟨l, c', hl⟩ := hn fun a e => c (e.map (Fin.append a))
    have hl' (a : Fin 2) (y z : Point m) :
        c s(Fin.append (l fun _ => a) y, Fin.append (l fun _ => a) z) = c' s(y, z) :=
      congrFun (hl fun _ => a) s(y, z)
    have hc' : PrefixOnly c' := by
      intro k p q p' q' h h' hp
      rw [← hl' 0, ← hl' 0]
      exact hc _ _ _ _ _ (h.append_right _) (h'.append_right _) (append_eq_of_lt _ hp)
    obtain ⟨g, hg, col, hcol⟩ := hm c' hc'
    obtain ⟨i, hi⟩ := l.proper 0
    obtain ⟨r, hr⟩ := exists_firstDiff (p := l fun _ => 0) (q := l fun _ => 1)
      fun h => by simpa [Subspace.coe_apply, hi] using congrFun h i
    refine ⟨_, isCube_append l hg, Fin.cons
      (c s(Fin.append (l fun _ => 0) 0, Fin.append (l fun _ => 1) 0)) col, fun p q k => ?_⟩
    refine Fin.cases (fun h => ?_) (fun k h => ?_) k
    · refine color_position_zero (c := fun e => c (e.map fun x : Point (d + 1) =>
        Fin.append (l fun _ => x 0) (g (Fin.tail x)))) (fun p q hp hq => ?_) h.2
      simp only [Sym2.map_mk, hp, hq, Fin.cons_zero]
      refine hc _ _ _ _ _ (hr.append_left _ _) (hr.append_left _ _) fun j hj => ?_
      have hjr : j.val < r.val := hj
      rw [show j = Fin.castAdd m ⟨j, hjr.trans r.isLt⟩ from rfl, Fin.append_left, Fin.append_left]
    · have hq : q 0 = p 0 := (h.1 0 k.succ_pos).symm
      simp only [hq, hl', Fin.cons_succ]
      exact hcol _ _ k h.tail

/-- Stage 3: two colors on 2d positions leave d positions of the same color. -/
theorem exists_mono_positions (d : ℕ) (col : Fin (2 * d) → Bool) :
    ∃ (e : Fin d → Fin (2 * d)) (b : Bool), StrictMono e ∧ ∀ i, col (e i) = b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (f := col) (n := d) (by simp) Finset.univ_nonempty
    (by simp)
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hb
  exact ⟨s.orderEmbOfFin hcard, b, (s.orderEmbOfFin hcard).strictMono, fun i =>
    (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem hcard i))).2⟩

/-- Use the chosen positions as variables and put 0 elsewhere. -/
theorem exists_isCube_positions {d m : ℕ} {e : Fin d → Fin m} (he : StrictMono e) :
    ∃ f : Point d → Point m, IsCube f ∧ ∀ p q k, FirstDiff p q k → FirstDiff (f p) (f q) (e k) := by
  classical
  let space : Subspace (Fin d) (Fin 2) (Fin m) :=
    ⟨fun i => if h : ∃ k, e k = i then Sum.inr h.choose else Sum.inl 0, fun k => ⟨e k, by
      have h : ∃ k', e k' = e k := ⟨k, rfl⟩
      rw [dite_eq_left h, he.injective h.choose_spec]⟩⟩
  have on (x : Point d) (k : Fin d) : space x (e k) = x k := by
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    exact Subspace.apply_inr (by
      simp only [space, dite_eq_left h, he.injective h.choose_spec])
  refine ⟨space, ⟨space, fun _ => false, fun _ _ => rfl⟩, fun p q k h => ⟨fun j hj => ?_, ?_⟩⟩
  · by_cases hj' : ∃ k', e k' = j
    · obtain ⟨k', rfl⟩ := hj'
      rw [on, on]
      exact h.1 k' (he.lt_iff_lt.mp hj)
    · simp [space, Subspace.coe_apply, hj']
  · rw [on, on]
    exact h.2

/-- The Graham–Rothschild theorem for edges and two colors: for every d some binary cube has, for
each two-coloring of its edges, a d-dimensional subcube whose edges all have the same color. -/
theorem exists_mono_cube (d : ℕ) : ∃ n, ∀ c : Sym2 (Point n) → Bool,
    ∃ f : Point d → Point n, IsCube f ∧ ∃ b, ∀ p q, p ≠ q → c s(f p, f q) = b := by
  obtain ⟨m, hm⟩ := exists_positionOnly (2 * d) Bool
  obtain ⟨n, hn⟩ := exists_prefixOnly m Bool
  refine ⟨n, fun c => ?_⟩
  obtain ⟨f, hf, hpre⟩ := hn c
  obtain ⟨g, hg, col, hcol⟩ := hm _ hpre
  obtain ⟨e, b, he, hb⟩ := exists_mono_positions d col
  obtain ⟨h, hh, hdiff⟩ := exists_isCube_positions he
  refine ⟨_, hf.comp (hg.comp hh), b, fun p q hpq => ?_⟩
  obtain ⟨k, hk⟩ := exists_firstDiff hpq
  exact (hcol _ _ _ (hdiff p q k hk)).trans (hb k)

end GrahamRothschild
end Googology
