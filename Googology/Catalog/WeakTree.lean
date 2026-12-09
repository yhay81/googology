import Googology.Catalog.Trees
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card

/-!
# Kruskal’s weak tree function

A larger starting budget lets an unlabelled tree sequence grow longer.
-/

namespace Googology

namespace LabelledTree

variable {k : ℕ}

/-! ### Elementary consequences of an embedding -/

/-- Three distinct vertices lying on a single ancestor chain. -/
def Chain3 (T : LabelledTree k) : Prop :=
  ∃ x y z : Fin T.size, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ T.ancestry.le x y ∧ T.ancestry.le y z

theorem iff_inf_eq_left {T : LabelledTree k} (a b : Fin T.size) :
    T.ancestry.inf a b = a ↔ T.ancestry.le a b :=
  @inf_eq_left (Fin T.size) T.ancestry a b

theorem iff_inf_eq_right {T : LabelledTree k} (a b : Fin T.size) :
    T.ancestry.inf b a = a ↔ T.ancestry.le a b :=
  @inf_eq_right (Fin T.size) T.ancestry b a

theorem inf_eq_left' {T : LabelledTree k} {a b : Fin T.size} (h : T.ancestry.le a b) :
    T.ancestry.inf a b = a :=
  (iff_inf_eq_left a b).mpr h

theorem inf_eq_right' {T : LabelledTree k} {a b : Fin T.size} (h : T.ancestry.le a b) :
    T.ancestry.inf b a = a :=
  (iff_inf_eq_right a b).mpr h

theorem le_of_inf_eq {T : LabelledTree k} {a b : Fin T.size}
    (h : T.ancestry.inf a b = a) : T.ancestry.le a b :=
  (iff_inf_eq_left a b).mp h

theorem inf_idem' {T : LabelledTree k} (a : Fin T.size) : T.ancestry.inf a a = a :=
  inf_eq_left' (T.ancestry.le_refl a)

/-- An embedding preserves the ancestry order. -/
theorem le_of_embeds {S T : LabelledTree k} {f : Fin S.size ↪ Fin T.size}
    (hmeet : ∀ x y, f (S.ancestry.inf x y) = T.ancestry.inf (f x) (f y))
    {x y : Fin S.size} (h : S.ancestry.le x y) : T.ancestry.le (f x) (f y) := by
  have h1 : S.ancestry.inf x y = x := inf_eq_left' h
  have h2 : T.ancestry.inf (f x) (f y) = f x := by rw [← hmeet, h1]
  exact le_of_inf_eq h2

/-! ### The star: a root with pairwise incomparable children -/

/-- A root with `k` pairwise incomparable children. -/
def star (k : ℕ) : LabelledTree 1 where
  size := k + 1
  inhabited := Nat.zero_lt_succ k
  ancestry :=
    { le := fun x y : Fin (k + 1) => x = 0 ∨ x = y
      le_refl := fun x => Or.inr rfl
      le_trans := fun x y z h1 h2 => by
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · subst h1
          rcases h2 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr h2
      le_antisymm := fun x y h1 h2 => by
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact h1.trans h2.symm
          · exact h2.symm
        · exact h1
      lt := fun x y => (x = 0 ∨ x = y) ∧ ¬ (y = 0 ∨ y = x)
      lt_iff_le_not_ge := fun x y => Iff.rfl
      inf := fun x y => if x = y then x else 0
      inf_le_left := fun x y => by
        by_cases h : x = y
        · simp [h]
        · simp [h]
      inf_le_right := fun x y => by
        by_cases h : x = y
        · simp [h]
        · simp [h]
      le_inf := fun x y z h1 h2 => by
        by_cases h : y = z
        · simpa [h] using h1
        · simp only [h, ite_false]
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · rcases h2 with h2 | h2
            · exact Or.inl h2
            · exact absurd (h1.symm.trans h2) h }
  ancestors_linear := fun x y _ h1 h2 => by
    by_cases hx : x = 0
    · exact Or.inl (Or.inl hx)
    · by_cases hy : y = 0
      · exact Or.inr (Or.inl hy)
      · refine Or.inl (Or.inr ?_)
        rcases h1 with h1 | h1
        · exact absurd h1 hx
        · rcases h2 with h2 | h2
          · exact absurd h2 hy
          · exact h1.trans h2.symm
  label := fun _ => 0

theorem star_le {k : ℕ} {x y : Fin (k + 1)} :
    (star k).ancestry.le x y ↔ x = 0 ∨ x = y := Iff.rfl

theorem star_le_root {k : ℕ} {x y : Fin (k + 1)} (h : (star k).ancestry.le x y) (hne : x ≠ y) :
    x = 0 := by
  rcases (star_le.mp h) with h' | h'
  · exact h'
  · exact absurd h' hne

/-- A star never contains a three-chain. -/
theorem star_no_chain3 (k : ℕ) : ¬ Chain3 (star k) := by
  rintro ⟨x, y, z, hxy, hyz, -, h1, h2⟩
  have hx := star_le_root h1 hxy
  have hy := star_le_root h2 hyz
  exact hxy (hx.trans hy.symm)

/-- A three-vertex chain never embeds into a star. -/
theorem chain_no_embeds_star (k : ℕ) :
    ¬ (chain 2 (0 : Fin 1)).Embeds (star k) := by
  rintro ⟨f, -, hmeet⟩
  have h0 : (0 : ℕ) < (chain 2 (0 : Fin 1)).size := by simp [chain]
  have h1 : (1 : ℕ) < (chain 2 (0 : Fin 1)).size := by simp [chain]
  have h2 : (2 : ℕ) < (chain 2 (0 : Fin 1)).size := by simp [chain]
  have h01 : (chain 2 (0 : Fin 1)).ancestry.le ⟨0, h0⟩ ⟨1, h1⟩ := by
    show (0 : ℕ) ≤ 1
    omega
  have h12 : (chain 2 (0 : Fin 1)).ancestry.le ⟨1, h1⟩ ⟨2, h2⟩ := by
    show (1 : ℕ) ≤ 2
    omega
  have e1 := le_of_embeds hmeet h01
  have e2 := le_of_embeds hmeet h12
  have hne1 : f ⟨0, h0⟩ ≠ f ⟨1, h1⟩ := f.injective.ne (by simp)
  have hne2 : f ⟨1, h1⟩ ≠ f ⟨2, h2⟩ := f.injective.ne (by simp)
  have hx := star_le_root e1 hne1
  have hy := star_le_root e2 hne2
  exact hne1 (hx.trans hy.symm)

/-! ### Roots -/

/-- Every finite ancestor order has a least vertex. -/
theorem exists_root (T : LabelledTree k) : ∃ r : Fin T.size, ∀ x, T.ancestry.le r x := by
  suffices h : ∀ s : Finset (Fin T.size), ∃ r : Fin T.size, ∀ x ∈ s, T.ancestry.le r x by
    obtain ⟨r, hr⟩ := h Finset.univ
    exact ⟨r, fun x => hr x (Finset.mem_univ x)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0, T.inhabited⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨T.ancestry.inf r a, fun x hx => by
      rcases Finset.mem_insert.mp hx with h | hx
      · rw [h]; exact T.ancestry.inf_le_right r a
      · exact T.ancestry.le_trans _ _ _ (T.ancestry.inf_le_left r a) (hr x hx)⟩

/-- In a tree without a three-chain two vertices above the root are incomparable. -/
theorem not_le_of_ne_root {T : LabelledTree k} {r : Fin T.size}
    (hroot : ∀ x, T.ancestry.le r x) (h : ¬ Chain3 T)
    {x y : Fin T.size} (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) : ¬ T.ancestry.le x y := by
  intro hle
  exact h ⟨r, x, y, Ne.symm hx, hxy, Ne.symm hy, hroot x, hle⟩

/-- In a tree without a three-chain the meet of two distinct vertices above the root is the
root. -/
theorem inf_eq_root {T : LabelledTree k} {r : Fin T.size}
    (hroot : ∀ x, T.ancestry.le r x) (h : ¬ Chain3 T)
    {x y : Fin T.size} (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) :
    T.ancestry.inf x y = r := by
  by_contra hne
  have h1 : T.ancestry.inf x y = x := by
    by_contra h1
    exact not_le_of_ne_root hroot h hne hx h1 (T.ancestry.inf_le_left x y)
  have h2 : T.ancestry.inf x y = y := by
    by_contra h2
    exact not_le_of_ne_root hroot h hne hy h2 (T.ancestry.inf_le_right x y)
  exact hxy (h1.symm.trans h2)

/-! ### Trees without a three-chain -/

/-- Two trees without a three-chain embed as soon as the source is no larger. -/
theorem embeds_of_no_three_chain {S T : LabelledTree 1}
    (hS : ¬ Chain3 S) (hT : ¬ Chain3 T) (hsize : S.size ≤ T.size) : S.Embeds T := by
  obtain ⟨rS, hrS⟩ := exists_root S
  obtain ⟨rT, hrT⟩ := exists_root T
  set sS := Finset.univ.erase rS with hsS
  set sT := Finset.univ.erase rT with hsT
  have hcardS : sS.card = S.size - 1 := by
    rw [hsS, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcardT : sT.card = T.size - 1 := by
    rw [hsT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcard : sS.card ≤ sT.card := by rw [hcardS, hcardT]; omega
  have hex : ∀ x : Fin S.size, x ≠ rS →
      ∃ i : Fin sS.card, sS.orderEmbOfFin rfl i = x := by
    intro x hx
    have hmem : x ∈ sS := by rw [hsS]; simp [hx]
    have hx' : x ∈ Set.range (sS.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, hi⟩
  let f : Fin S.size → Fin T.size := fun x =>
    if hx : x = rS then rT else sT.orderEmbOfCardLe hcard (Classical.choose (hex x hx))
  have hf_root : f rS = rT := by simp [f]
  have hf_ne : ∀ (x : Fin S.size) (hx : x ≠ rS),
      f x = sT.orderEmbOfCardLe hcard (Classical.choose (hex x hx)) := by
    intro x hx
    simp only [f, dite_eq_right hx]
  have hf_mem : ∀ (x : Fin S.size) (hx : x ≠ rS), f x ∈ sT := by
    intro x hx
    rw [hf_ne x hx]
    exact Finset.orderEmbOfCardLe_mem sT hcard _
  have hf_ne_root : ∀ (x : Fin S.size) (hx : x ≠ rS), f x ≠ rT := by
    intro x hx h
    have h1 := hf_mem x hx
    rw [h] at h1
    rw [hsT] at h1
    simp at h1
  have hf_inj : Function.Injective f := by
    intro x y h
    by_cases hx : x = rS
    · rw [hx] at h ⊢
      by_cases hy : y = rS
      · exact hy.symm
      · exact absurd (h.symm.trans hf_root) (hf_ne_root y hy)
    · by_cases hy : y = rS
      · rw [hy] at h
        exact absurd (h.trans hf_root) (hf_ne_root x hx)
      · rw [hf_ne x hx, hf_ne y hy] at h
        have h3 := (sT.orderEmbOfCardLe hcard).injective h
        have h4 : sS.orderEmbOfFin rfl (Classical.choose (hex x hx)) =
            sS.orderEmbOfFin rfl (Classical.choose (hex y hy)) := by rw [h3]
        rw [Classical.choose_spec (hex x hx), Classical.choose_spec (hex y hy)] at h4
        exact h4
  refine ⟨⟨f, hf_inj⟩, fun x => Subsingleton.elim _ _, ?_⟩
  intro x y
  show f (S.ancestry.inf x y) = T.ancestry.inf (f x) (f y)
  by_cases hx : x = rS
  · rw [hx]
    by_cases hy : y = rS
    · rw [hy, inf_idem' rS, hf_root,
        inf_idem' rT]
    · rw [inf_eq_left' (hrS y), hf_root, hf_ne y hy]
      exact (inf_eq_left' (hrT _)).symm
  · by_cases hy : y = rS
    · rw [hy, inf_eq_right' (hrS x), hf_root, hf_ne x hx]
      exact (inf_eq_right' (hrT _)).symm
    · by_cases hxy : x = y
      · rw [hxy, inf_idem' y, inf_idem' (f y)]
      · rw [inf_eq_root hrS hS hx hy hxy, hf_root]
        exact (inf_eq_root hrT hT (hf_ne_root x hx) (hf_ne_root y hy) (hf_inj.ne hxy)).symm

/-! ### Chains -/

/-- The vertices weakly below `x`. -/
private def downSet (T : LabelledTree k) (x : Fin T.size) : Finset (Fin T.size) :=
  Finset.univ.filter (fun y => T.ancestry.inf y x = y)

private theorem mem_downSet {T : LabelledTree k} {x y : Fin T.size} :
    y ∈ downSet T x ↔ T.ancestry.le y x := by
  simp only [downSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_inf_eq_left y x

private theorem downSet_subset {T : LabelledTree k} {x y : Fin T.size}
    (h : T.ancestry.le x y) : downSet T x ⊆ downSet T y := by
  intro z hz
  rw [mem_downSet] at hz ⊢
  exact T.ancestry.le_trans _ _ _ hz h

private theorem downSet_card_lt {T : LabelledTree k} {x y : Fin T.size}
    (h : T.ancestry.le x y) (hne : x ≠ y) : (downSet T x).card < (downSet T y).card := by
  have hsub : downSet T x ⊆ downSet T y := downSet_subset h
  have hy : y ∈ downSet T y := by rw [mem_downSet]; exact T.ancestry.le_refl y
  have hny : y ∉ downSet T x := by
    rw [mem_downSet]
    exact fun hyx => hne (T.ancestry.le_antisymm _ _ h hyx)
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hny (heq.symm ▸ hy)⟩)

private theorem downSet_card_inf {T : LabelledTree k}
    (hT : ∀ x y : Fin T.size, T.ancestry.le x y ∨ T.ancestry.le y x) (x y : Fin T.size) :
    (downSet T (T.ancestry.inf x y)).card = min (downSet T x).card (downSet T y).card := by
  rcases hT x y with h | h
  · rw [inf_eq_left' h, min_eq_left (Finset.card_le_card (downSet_subset h))]
  · rw [inf_eq_right' h, min_eq_right (Finset.card_le_card (downSet_subset h))]

/-- Two chains embed as soon as the source is no larger. -/
theorem embeds_of_chain {S T : LabelledTree 1}
    (hS : ∀ x y : Fin S.size, S.ancestry.le x y ∨ S.ancestry.le y x)
    (hT : ∀ x y : Fin T.size, T.ancestry.le x y ∨ T.ancestry.le y x)
    (hsize : S.size ≤ T.size) : S.Embeds T := by
  have hinjS : ∀ x y : Fin S.size, (downSet S x).card = (downSet S y).card → x = y := by
    intro x y h
    rcases hS x y with hxy | hxy
    · by_contra hne
      have := downSet_card_lt hxy hne
      omega
    · by_contra hne
      have := downSet_card_lt hxy (Ne.symm hne)
      omega
  have hinjT : ∀ x y : Fin T.size, (downSet T x).card = (downSet T y).card → x = y := by
    intro x y h
    rcases hT x y with hxy | hxy
    · by_contra hne
      have := downSet_card_lt hxy hne
      omega
    · by_contra hne
      have := downSet_card_lt hxy (Ne.symm hne)
      omega
  have himg : ∀ m, 1 ≤ m → m ≤ T.size → ∃ y : Fin T.size, (downSet T y).card = m := by
    intro m h1 h2
    have hcard : (Finset.univ.image (fun y : Fin T.size => (downSet T y).card)).card = T.size := by
      rw [Finset.card_image_of_injective _ (fun x y h => hinjT x y h)]
      simp
    have hsub : Finset.univ.image (fun y : Fin T.size => (downSet T y).card) ⊆
        Finset.Icc 1 T.size := by
      intro z hz
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Finset.card_pos.mpr ⟨y, by rw [mem_downSet]; exact T.ancestry.le_refl y⟩
      · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have heq : Finset.univ.image (fun y : Fin T.size => (downSet T y).card) =
        Finset.Icc 1 T.size :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Nat.card_Icc]; omega)
    have hm : m ∈ Finset.Icc 1 T.size := Finset.mem_Icc.mpr ⟨h1, h2⟩
    rw [← heq] at hm
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hm
    exact ⟨y, hy⟩
  have hex : ∀ x : Fin S.size, ∃ y : Fin T.size, (downSet T y).card = (downSet S x).card := by
    intro x
    have h1 : 1 ≤ (downSet S x).card :=
      Finset.card_pos.mpr ⟨x, by rw [mem_downSet]; exact S.ancestry.le_refl x⟩
    have h2 : (downSet S x).card ≤ T.size := by
      have h3 := Finset.card_le_card (Finset.subset_univ (s := downSet S x))
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      omega
    exact himg _ h1 h2
  let f : Fin S.size → Fin T.size := fun x => Classical.choose (hex x)
  have hf : ∀ x, (downSet T (f x)).card = (downSet S x).card := fun x =>
    Classical.choose_spec (hex x)
  have hf_inj : Function.Injective f := by
    intro x y h
    have h' : (downSet S x).card = (downSet S y).card := by rw [← hf x, ← hf y, h]
    exact hinjS x y h'
  refine ⟨⟨f, hf_inj⟩, fun x => Subsingleton.elim _ _, ?_⟩
  intro x y
  have key : (downSet T (f (S.ancestry.inf x y))).card =
      (downSet T (T.ancestry.inf (f x) (f y))).card := by
    rw [hf, downSet_card_inf hS, downSet_card_inf hT, hf x, hf y]
  exact hinjT _ _ key

/-! ### A three-vertex chain embeds into any tree with a three-chain -/

theorem embeds_of_size_three_chain {S T : LabelledTree 1}
    (hsize : S.size = 3) (hSc : Chain3 S) (hTc : Chain3 T) : S.Embeds T := by
  obtain ⟨x, y, z, hxy, hyz, hxz, hle1, hle2⟩ := hSc
  obtain ⟨p, q, r, hpq, hqr, hpr, hle1', hle2'⟩ := hTc
  have huniv : ∀ t : Fin S.size, t = x ∨ t = y ∨ t = z := by
    intro t
    by_contra hcon
    push_neg at hcon
    obtain ⟨htx, hty, htz⟩ := hcon
    have h1 : ({t, x, y, z} : Finset (Fin S.size)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [htx, hty, htz]),
        Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have h2 : ({t, x, y, z} : Finset (Fin S.size)).card ≤ S.size := by
      have h3 := Finset.card_le_card (Finset.subset_univ (s := ({t, x, y, z} : Finset (Fin S.size))))
      simpa using h3
    omega
  have hxy' : y ≠ x := Ne.symm hxy
  have hxz' : z ≠ x := Ne.symm hxz
  have hyz' : z ≠ y := Ne.symm hyz
  let f : Fin S.size → Fin T.size := fun t => if t = x then p else if t = y then q else r
  have fx : f x = p := by simp [f]
  have fy : f y = q := by simp [f, hxy']
  have fz : f z = r := by simp [f, hxz', hyz']
  have hSxy : S.ancestry.inf x y = x := inf_eq_left' hle1
  have hSyz : S.ancestry.inf y z = y := inf_eq_left' hle2
  have hSxz : S.ancestry.inf x z = x := inf_eq_left' (S.ancestry.le_trans _ _ _ hle1 hle2)
  have hSyx : S.ancestry.inf y x = x := inf_eq_right' hle1
  have hSzy : S.ancestry.inf z y = y := inf_eq_right' hle2
  have hSzx : S.ancestry.inf z x = x := inf_eq_right' (S.ancestry.le_trans _ _ _ hle1 hle2)
  have hTpq : T.ancestry.inf p q = p := inf_eq_left' hle1'
  have hTqr : T.ancestry.inf q r = q := inf_eq_left' hle2'
  have hTpr : T.ancestry.inf p r = p := inf_eq_left' (T.ancestry.le_trans _ _ _ hle1' hle2')
  have hTqp : T.ancestry.inf q p = p := inf_eq_right' hle1'
  have hTrq : T.ancestry.inf r q = q := inf_eq_right' hle2'
  have hTrp : T.ancestry.inf r p = p := inf_eq_right' (T.ancestry.le_trans _ _ _ hle1' hle2')
  have hSxx : S.ancestry.inf x x = x := inf_idem' x
  have hSyy : S.ancestry.inf y y = y := inf_idem' y
  have hSzz : S.ancestry.inf z z = z := inf_idem' z
  have hTpp : T.ancestry.inf p p = p := inf_idem' p
  have hTqq : T.ancestry.inf q q = q := inf_idem' q
  have hTrr : T.ancestry.inf r r = r := inf_idem' r
  have hfinj : Function.Injective f := by
    intro t1 t2 h
    have hh := huniv t1
    have hk := huniv t2
    rcases hh with hh | hh | hh <;> rcases hk with hk | hk | hk
    · rw [hh, hk]
    · rw [hh, hk] at h; rw [fx, fy] at h; exact absurd h hpq
    · rw [hh, hk] at h; rw [fx, fz] at h; exact absurd h hpr
    · rw [hh, hk] at h; rw [fy, fx] at h; exact absurd h.symm hpq
    · rw [hh, hk]
    · rw [hh, hk] at h; rw [fy, fz] at h; exact absurd h hqr
    · rw [hh, hk] at h; rw [fz, fx] at h; exact absurd h.symm hpr
    · rw [hh, hk] at h; rw [fz, fy] at h; exact absurd h.symm hqr
    · rw [hh, hk]
  refine ⟨⟨f, hfinj⟩, fun t => Subsingleton.elim _ _, ?_⟩
  intro t1 t2
  show f (S.ancestry.inf t1 t2) = T.ancestry.inf (f t1) (f t2)
  have hh := huniv t1
  have hk := huniv t2
  rcases hh with hh | hh | hh <;> rcases hk with hk | hk | hk
  · rw [hh, hk, hSxx, fx, hTpp]
  · rw [hh, hk, hSxy, fx, fy, hTpq]
  · rw [hh, hk, hSxz, fx, fz, hTpr]
  · rw [hh, hk, hSyx, fy, fx, hTqp]
  · rw [hh, hk, hSyy, fy, hTqq]
  · rw [hh, hk, hSyz, fy, fz, hTqr]
  · rw [hh, hk, hSzx, fz, fx, hTrp]
  · rw [hh, hk, hSzy, fz, fy, hTrq]
  · rw [hh, hk, hSzz, fz, hTrr]

/-! ### A three-vertex tree without a three-chain embeds into any tree with an
incomparable pair -/

theorem embeds_of_incomparable {S T : LabelledTree 1}
    (hsize : S.size = 3) (hS : ¬ Chain3 S)
    {u v : Fin T.size} (huv : u ≠ v) (h1 : ¬ T.ancestry.le u v)
    (h2 : ¬ T.ancestry.le v u) : S.Embeds T := by
  obtain ⟨r, hr⟩ := exists_root S
  have hcard : (Finset.univ.erase r).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hsize]
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hcard
  have hxr : x ≠ r := by
    have h : x ∈ Finset.univ.erase r := by rw [hset]; simp
    simpa using h
  have hyr : y ≠ r := by
    have h : y ∈ Finset.univ.erase r := by rw [hset]; simp
    simpa using h
  have huniv : ∀ t : Fin S.size, t = r ∨ t = x ∨ t = y := by
    intro t
    by_cases h : t = r
    · exact Or.inl h
    · refine Or.inr ?_
      have ht : t ∈ ({x, y} : Finset (Fin S.size)) := by
        rw [← hset]
        simp [h]
      simpa using ht
  have hSxy : S.ancestry.inf x y = r := inf_eq_root hr hS hxr hyr hxy
  have hSyx : S.ancestry.inf y x = r := inf_eq_root hr hS hyr hxr (Ne.symm hxy)
  have hSrx : S.ancestry.inf r x = r := inf_eq_left' (hr x)
  have hSry : S.ancestry.inf r y = r := inf_eq_left' (hr y)
  have hSxr : S.ancestry.inf x r = r := inf_eq_right' (hr x)
  have hSyr : S.ancestry.inf y r = r := inf_eq_right' (hr y)
  have hSrr : S.ancestry.inf r r = r := inf_idem' r
  have hSxx : S.ancestry.inf x x = x := inf_idem' x
  have hSyy : S.ancestry.inf y y = y := inf_idem' y
  let w : Fin T.size := T.ancestry.inf u v
  have hwu : T.ancestry.le w u := T.ancestry.inf_le_left u v
  have hwv : T.ancestry.le w v := T.ancestry.inf_le_right u v
  have hwun : w ≠ u := by intro h; exact h1 (h ▸ hwv)
  have hwvn : w ≠ v := by intro h; exact h2 (h ▸ hwu)
  have hTuw : T.ancestry.inf u w = w := inf_eq_right' hwu
  have hTvw : T.ancestry.inf v w = w := inf_eq_right' hwv
  have hTwu : T.ancestry.inf w u = w := inf_eq_left' hwu
  have hTwv : T.ancestry.inf w v = w := inf_eq_left' hwv
  have hTuv : T.ancestry.inf u v = w := rfl
  have hTvu : T.ancestry.inf v u = w := by
    have h1 : T.ancestry.le (T.ancestry.inf v u) (T.ancestry.inf u v) :=
      T.ancestry.le_inf _ _ _ (T.ancestry.inf_le_right v u) (T.ancestry.inf_le_left v u)
    have h2 : T.ancestry.le (T.ancestry.inf u v) (T.ancestry.inf v u) :=
      T.ancestry.le_inf _ _ _ (T.ancestry.inf_le_right u v) (T.ancestry.inf_le_left u v)
    exact (T.ancestry.le_antisymm _ _ h1 h2).trans hTuv
  have hTww : T.ancestry.inf w w = w := inf_idem' w
  have hTuu : T.ancestry.inf u u = u := inf_idem' u
  have hTvv : T.ancestry.inf v v = v := inf_idem' v
  let f : Fin S.size → Fin T.size := fun t => if t = r then w else if t = x then u else v
  have fr : f r = w := by simp [f]
  have fx : f x = u := by simp [f, hxr]
  have fy : f y = v := by simp [f, hyr, Ne.symm hxy]
  have hfinj : Function.Injective f := by
    intro t1 t2 h
    have hh := huniv t1
    have hk := huniv t2
    rcases hh with hh | hh | hh <;> rcases hk with hk | hk | hk
    · rw [hh, hk]
    · rw [hh, hk] at h; rw [fr, fx] at h; exact absurd h hwun
    · rw [hh, hk] at h; rw [fr, fy] at h; exact absurd h hwvn
    · rw [hh, hk] at h; rw [fx, fr] at h; exact absurd h.symm hwun
    · rw [hh, hk]
    · rw [hh, hk] at h; rw [fx, fy] at h; exact absurd h huv
    · rw [hh, hk] at h; rw [fy, fr] at h; exact absurd h.symm hwvn
    · rw [hh, hk] at h; rw [fy, fx] at h; exact absurd h.symm huv
    · rw [hh, hk]
  refine ⟨⟨f, hfinj⟩, fun t => Subsingleton.elim _ _, ?_⟩
  intro t1 t2
  show f (S.ancestry.inf t1 t2) = T.ancestry.inf (f t1) (f t2)
  have hh := huniv t1
  have hk := huniv t2
  rcases hh with hh | hh | hh <;> rcases hk with hk | hk | hk
  · rw [hh, hk, hSrr, fr, hTww]
  · rw [hh, hk, hSrx, fr, fx, hTwu]
  · rw [hh, hk, hSry, fr, fy, hTwv]
  · rw [hh, hk, hSxr, fx, fr, hTuw]
  · rw [hh, hk, hSxx, fx, hTuu]
  · rw [hh, hk, hSxy, fr, fx, fy, hTuv]
  · rw [hh, hk, hSyr, fy, fr, hTvw]
  · rw [hh, hk, hSyx, fr, fy, fx, hTvu]
  · rw [hh, hk, hSyy, fy, hTvv]

end LabelledTree

/-- Kruskal's weak tree function tree(n) uses unlabelled rooted trees, represented with a
single possible vertex label. The ith tree may have i+n vertices, counting i from one.
No earlier tree may embed in a later one by an injection preserving lowest common ancestors.
Giroux (2026), Definitions 3–4. Uppercase TREE(n) uses n labels and a different size budget. -/
@[googol_node "Weak tree({})"]
noncomputable def weakTree : Fn := fun n => supOf fun m =>
  ∃ T : Fin m → LabelledTree 1, (∀ i, (T i).size ≤ i.val + 1 + n) ∧
    ∀ i j, i < j → ¬ (T i).Embeds (T j)

@[googol_edge] theorem weakTree_zero_eq_tree_one : weakTree 0 = tree 1 := rfl

@[googol_edge] theorem weakTree_mono : Monotone weakTree := by
  intro k l h
  apply supOf_le
  rintro m ⟨T, bound, bad⟩
  exact le_supOf ⟨T, fun i => (bound i).trans (Nat.add_le_add_left h _), bad⟩

/-- The two-vertex chain followed by a singleton is longest at budget one. -/
@[googol_edge] theorem weakTree_one : weakTree 1 = 2 := by
  change supOf _ = ((2 : ℕ) : ℕ∞)
  apply supOf_eq
  · let T : Fin 2 → LabelledTree 1 := ![.chain 1 0, .singleton 0]
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j h
      have cases₂ : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
      obtain ⟨rfl, rfl⟩ := cases₂ i j h
      rintro ⟨f, _⟩
      exact (by decide : ¬ (T 0).size ≤ (T 1).size) (Fin.le_of_embedding f)
  · rintro m ⟨T, bound, bad⟩
    by_contra! h
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    let c : Fin m := ⟨2, by omega⟩
    have ab : a < b := show (0 : ℕ) < 1 by decide
    have bc : b < c := show (1 : ℕ) < 2 by decide
    have small {i j : Fin m} (ij : i < j) : ¬ (T i).size ≤ 1 := fun s =>
      bad i j ij (LabelledTree.embeds_of_size_one s ⟨0, (T j).inhabited⟩ fun _ => Subsingleton.elim ..)
    have haMax : (T a).size ≤ 2 := bound a
    have ha : (T a).size = 2 := by have := small ab; omega
    have hb : 2 ≤ (T b).size := by have := small bc; omega
    exact bad a b ab (LabelledTree.embeds_of_size_two ha hb fun _ _ => Subsingleton.elim ..)

/-- Five trees exhaust the budget two. Giroux (2026), Proposition 7. -/
@[googol_edge "Mark Giroux, A Lower Bound for Kruskal’s Weak Tree Function, Proposition 7. https://arxiv.org/abs/2601.19658"]
theorem weakTree_two : weakTree 2 = 5 := by
  change supOf _ = ((5 : ℕ) : ℕ∞)
  apply supOf_eq
  · let T : Fin 5 → LabelledTree 1 :=
      ![LabelledTree.chain 2 0, LabelledTree.star 3, LabelledTree.star 2,
        LabelledTree.star 1, LabelledTree.singleton 0]
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j h emb
      have pairs : ∀ i j : Fin 5, i < j →
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
          (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
          (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by decide
      rcases pairs i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact LabelledTree.chain_no_embeds_star 3 emb
      · exact LabelledTree.chain_no_embeds_star 2 emb
      · exact LabelledTree.chain_no_embeds_star 1 emb
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
      · obtain ⟨f, -, -⟩ := emb
        exact absurd (Fin.le_of_embedding f) (by decide)
  · rintro m ⟨T, bound, bad⟩
    by_contra hle
    have hm : 6 ≤ m := by omega
    have hlast : ∀ i : Fin m, (T i).size ≤ 1 → i.val + 1 = m := by
      intro i hi
      by_contra hne
      have hlt : i.val + 1 < m := by have := i.isLt; omega
      let j : Fin m := ⟨i.val + 1, hlt⟩
      have hij : i < j := by show i.val < i.val + 1; omega
      exact bad i j hij (LabelledTree.embeds_of_size_one hi ⟨0, (T j).inhabited⟩
        fun _ => Subsingleton.elim ..)
    have hge2 : ∀ i : Fin m, i.val + 1 < m → 2 ≤ (T i).size := by
      intro i hi
      by_contra hlt
      have h2 := hlast i (by omega)
      omega
    have htwo : ∀ i : Fin m, (T i).size = 2 → i.val + 1 < m → i.val + 2 = m := by
      intro i hi hlt
      let j : Fin m := ⟨i.val + 1, hlt⟩
      have hij : i < j := by show i.val < i.val + 1; omega
      by_cases hj : 2 ≤ (T j).size
      · exact absurd (LabelledTree.embeds_of_size_two hi hj fun _ _ => Subsingleton.elim ..) (bad i j hij)
      · have h1 : (T j).size ≤ 1 := by omega
        have h2 : j.val + 1 = m := hlast j h1
        simp only [j] at h2
        omega
    have hge3 : ∀ i : Fin m, i.val + 3 ≤ m → 3 ≤ (T i).size := by
      intro i hi
      have h1 : i.val + 1 < m := by omega
      have h2 := hge2 i h1
      by_cases h3 : (T i).size = 2
      · have h4 := htwo i h3 h1; omega
      · omega
    let a : Fin m := ⟨0, by omega⟩
    have ha3 : 3 ≤ (T a).size := hge3 a (by show (0 : ℕ) + 3 ≤ m; omega)
    have ha4 : (T a).size ≤ 3 := by
      have h := bound a
      simp only [a] at h
      omega
    have ha : (T a).size = 3 := by omega
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    let i3 : Fin m := ⟨3, by omega⟩
    let i4 : Fin m := ⟨4, by omega⟩
    let i5 : Fin m := ⟨5, by omega⟩
    have e12 : i1 < i2 := by show (1 : ℕ) < 2; omega
    have e23 : i2 < i3 := by show (2 : ℕ) < 3; omega
    have e34 : i3 < i4 := by show (3 : ℕ) < 4; omega
    have e45 : i4 < i5 := by show (4 : ℕ) < 5; omega
    have la1 : a < i1 := by show (0 : ℕ) < 1; omega
    have la2 : a < i2 := by show (0 : ℕ) < 2; omega
    have la3 : a < i3 := by show (0 : ℕ) < 3; omega
    have la4 : a < i4 := by show (0 : ℕ) < 4; omega
    have la5 : a < i5 := by show (0 : ℕ) < 5; omega
    have bnd1 : (T i1).size ≤ 4 := by
      have h := bound i1
      simp only [i1] at h
      omega
    have b5 : 1 ≤ (T i5).size := (T i5).inhabited
    by_cases hA : LabelledTree.Chain3 (T a)
    · have hno : ∀ j : Fin m, a < j → ¬ LabelledTree.Chain3 (T j) := by
        intro j hj hc
        exact bad a j hj (LabelledTree.embeds_of_size_three_chain ha hA hc)
      have step : ∀ j j' : Fin m, j < j' → a < j → a < j' → (T j).size > (T j').size := by
        intro j j' hlt hj hj'
        by_contra h
        exact bad j j' hlt (LabelledTree.embeds_of_no_three_chain (hno j hj) (hno j' hj')
          (not_lt.mp h))
      have s1 := step i1 i2 e12 la1 la2
      have s2 := step i2 i3 e23 la2 la3
      have s3 := step i3 i4 e34 la3 la4
      have s4 := step i4 i5 e45 la4 la5
      omega
    · have hchain : ∀ j : Fin m, a < j →
          ∀ x y : Fin (T j).size, (T j).ancestry.le x y ∨ (T j).ancestry.le y x := by
        intro j hj x y
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨hxy, hyx⟩ := hcon
        have hne : x ≠ y := by
          rintro rfl
          exact hxy ((T j).ancestry.le_refl x)
        exact bad a j hj (LabelledTree.embeds_of_incomparable ha hA hne hxy hyx)
      have step : ∀ j j' : Fin m, j < j' → a < j → a < j' → (T j).size > (T j').size := by
        intro j j' hlt hj hj'
        by_contra h
        exact bad j j' hlt (LabelledTree.embeds_of_chain (hchain j hj) (hchain j' hj')
          (not_lt.mp h))
      have s1 := step i1 i2 e12 la1 la2
      have s2 := step i2 i3 e23 la2 la3
      have s3 := step i3 i4 e34 la3 la4
      have s4 := step i4 i5 e45 la4 la5
      omega

end Googology
