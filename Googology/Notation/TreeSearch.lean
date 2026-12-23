import Googology.Notation.DigitCode
import Googology.Notation.LabelledTree

/-!
# Searching for admissible tree sequences is primitive recursive

A sequence of m trees, the ith with at most i vertices, consists of three finite tables. They list
the sizes, the lowest common ancestors and the labels. Written in a large enough base, each table
is a number below a primitive recursive bound. The tree laws and the absence of embeddings are
bounded statements about the entries, where an embedding is itself such a table.

So a primitive recursive test decides whether an admissible sequence of length m exists.
-/

namespace Googology.TreeSearch

open DigitCode Primrec

/-- The number of labels, the length of the sequence, and its tables of sizes, lowest common
ancestors and labels. -/
abbrev Tables : Type := ℕ × ℕ × ℕ × ℕ × ℕ

namespace Tables

variable (e : Tables)

/-- A base that exceeds every entry. -/
def base : ℕ := e.1 + e.2.1 + 1

def size (i : ℕ) : ℕ := digit (base e) e.2.2.1 i

def meet (i x y : ℕ) : ℕ := digit (base e) e.2.2.2.1 (Nat.pair (Nat.pair i x) y)

def label (i x : ℕ) : ℕ := digit (base e) e.2.2.2.2 (Nat.pair i x)

/-- The laws for tree number i. -/
def IsTree (i : ℕ) : Prop :=
  0 < size e i ∧ size e i ≤ i + 1 ∧ ∀ x < size e i,
    label e i x < e.1 ∧ meet e i x x = x ∧ ∀ y < size e i,
      meet e i x y < size e i ∧ meet e i x y = meet e i y x ∧ ∀ z < size e i,
        meet e i (meet e i x y) z = meet e i x (meet e i y z) ∧
        (¬ meet e i x z = x ∨ ¬ meet e i y z = y ∨ meet e i x y = x ∨ meet e i y x = y)

/-- Tree number i embeds in tree number j by the function with table f. -/
def EmbedsBy (i j f : ℕ) : Prop :=
  ∀ x < size e i, digit (base e) f x < size e j ∧
    label e j (digit (base e) f x) = label e i x ∧ ∀ y < size e i,
      (¬ digit (base e) f x = digit (base e) f y ∨ x = y) ∧
      digit (base e) f (meet e i x y) = meet e j (digit (base e) f x) (digit (base e) f y)

/-- The tables list a sequence of trees in which no earlier tree embeds in a later one. -/
def IsAdmissible : Prop :=
  (∀ i < e.2.1, IsTree e i) ∧
    ∀ j < e.2.1, ∀ i < j, ¬ ∃ f < base e ^ e.2.1, EmbedsBy e i j f

end Tables

open Tables

/-- Some tables below the bounds list an admissible sequence of length m. -/
def Found (k m : ℕ) : Prop :=
  ∃ s < (k + m + 1) ^ m, ∃ t < (k + m + 1) ^ (m ^ 2 + m) ^ 2, ∃ l < (k + m + 1) ^ m ^ 2,
    IsAdmissible (k, m, s, t, l)

/-! ### The test is primitive recursive -/

section Primrec

variable {α : Type*} [Primcodable α] {e : α → Tables} {i j x y f : α → ℕ}

theorem primrec_base (he : Primrec e) : Primrec fun a => base (e a) :=
  Primrec.succ.comp (nat_add.comp (fst.comp he) (fst.comp (snd.comp he)))

theorem primrec_size (he : Primrec e) (hi : Primrec i) : Primrec fun a => size (e a) (i a) :=
  primrec_digit (primrec_base he) (fst.comp (snd.comp (snd.comp he))) hi

theorem primrec_meet (he : Primrec e) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => meet (e a) (i a) (x a) (y a) :=
  primrec_digit (primrec_base he) (fst.comp (snd.comp (snd.comp (snd.comp he))))
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp hi hx) hy)

theorem primrec_label (he : Primrec e) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => label (e a) (i a) (x a) :=
  primrec_digit (primrec_base he) (snd.comp (snd.comp (snd.comp (snd.comp he))))
    (Primrec₂.natPair.comp hi hx)

theorem primrecPred_isTree (he : Primrec e) (hi : Primrec i) :
    PrimrecPred fun a => IsTree (e a) (i a) := by
  have size₀ := primrec_size he hi
  refine (nat_lt.comp (const 0) size₀).and <| (nat_le.comp size₀ (Primrec.succ.comp hi)).and <|
    primrecPred_forall_lt size₀ ?_
  -- Now one vertex x is given, later also y and z.
  have he₁ := he.comp (fst (β := ℕ))
  have hi₁ := hi.comp (fst (β := ℕ))
  have x₁ : Primrec fun a : α × ℕ => a.2 := snd
  refine (nat_lt.comp (primrec_label he₁ hi₁ x₁) (fst.comp he₁)).and <|
    (Primrec.eq.comp (primrec_meet he₁ hi₁ x₁ x₁) x₁).and <|
    primrecPred_forall_lt (primrec_size he₁ hi₁) ?_
  have he₂ := he₁.comp (fst (β := ℕ))
  have hi₂ := hi₁.comp (fst (β := ℕ))
  have x₂ := x₁.comp (fst (β := ℕ))
  have y₂ : Primrec fun a : (α × ℕ) × ℕ => a.2 := snd
  refine (nat_lt.comp (primrec_meet he₂ hi₂ x₂ y₂) (primrec_size he₂ hi₂)).and <|
    (Primrec.eq.comp (primrec_meet he₂ hi₂ x₂ y₂) (primrec_meet he₂ hi₂ y₂ x₂)).and <|
    primrecPred_forall_lt (primrec_size he₂ hi₂) ?_
  have he₃ := he₂.comp (fst (β := ℕ))
  have hi₃ := hi₂.comp (fst (β := ℕ))
  have x₃ := x₂.comp (fst (β := ℕ))
  have y₃ := y₂.comp (fst (β := ℕ))
  have z₃ : Primrec fun a : ((α × ℕ) × ℕ) × ℕ => a.2 := snd
  have meet₃ {u v : ((α × ℕ) × ℕ) × ℕ → ℕ} (hu : Primrec u) (hv : Primrec v) :=
    primrec_meet he₃ hi₃ hu hv
  exact (Primrec.eq.comp (meet₃ (meet₃ x₃ y₃) z₃) (meet₃ x₃ (meet₃ y₃ z₃))).and <|
    (Primrec.eq.comp (meet₃ x₃ z₃) x₃).not.or <| (Primrec.eq.comp (meet₃ y₃ z₃) y₃).not.or <|
    (Primrec.eq.comp (meet₃ x₃ y₃) x₃).or (Primrec.eq.comp (meet₃ y₃ x₃) y₃)

theorem primrecPred_embedsBy (he : Primrec e) (hi : Primrec i) (hj : Primrec j) (hf : Primrec f) :
    PrimrecPred fun a => EmbedsBy (e a) (i a) (j a) (f a) := by
  refine primrecPred_forall_lt (primrec_size he hi) ?_
  have he₁ := he.comp (fst (β := ℕ))
  have hi₁ := hi.comp (fst (β := ℕ))
  have hj₁ := hj.comp (fst (β := ℕ))
  have hf₁ := hf.comp (fst (β := ℕ))
  have x₁ : Primrec fun a : α × ℕ => a.2 := snd
  have fx₁ := primrec_digit (primrec_base he₁) hf₁ x₁
  refine (nat_lt.comp fx₁ (primrec_size he₁ hj₁)).and <|
    (Primrec.eq.comp (primrec_label he₁ hj₁ fx₁) (primrec_label he₁ hi₁ x₁)).and <|
    primrecPred_forall_lt (primrec_size he₁ hi₁) ?_
  have he₂ := he₁.comp (fst (β := ℕ))
  have x₂ := x₁.comp (fst (β := ℕ))
  have y₂ : Primrec fun a : (α × ℕ) × ℕ => a.2 := snd
  have map₂ {u : (α × ℕ) × ℕ → ℕ} (hu : Primrec u) :=
    primrec_digit (primrec_base he₂) (hf₁.comp (fst (β := ℕ))) hu
  exact ((Primrec.eq.comp (map₂ x₂) (map₂ y₂)).not.or (Primrec.eq.comp x₂ y₂)).and <|
    Primrec.eq.comp (map₂ (primrec_meet he₂ (hi₁.comp fst) x₂ y₂))
      (primrec_meet he₂ (hj₁.comp fst) (map₂ x₂) (map₂ y₂))

theorem primrecPred_isAdmissible (he : Primrec e) : PrimrecPred fun a => IsAdmissible (e a) := by
  have length : Primrec fun a => (e a).2.1 := fst.comp (snd.comp he)
  refine (primrecPred_forall_lt (p := fun a i => IsTree (e a) i) length
    (primrecPred_isTree (he.comp fst) snd)).and <|
    primrecPred_forall_lt length <| primrecPred_forall_lt snd <| PrimrecPred.not <|
    primrecPred_exists_lt (primrec_pow.comp (primrec_base (he.comp (fst.comp fst)))
      (length.comp (fst.comp fst))) ?_
  exact primrecPred_embedsBy (he.comp (fst.comp (fst.comp fst))) (snd.comp fst)
    (snd.comp (fst.comp fst)) snd

theorem primrecRel_found : PrimrecRel Found := by
  have b₀ : Primrec fun a : ℕ × ℕ => a.1 + a.2 + 1 := Primrec.succ.comp (nat_add.comp fst snd)
  have square {β : Type} [Primcodable β] {g : β → ℕ} (hg : Primrec g) :
      Primrec fun a => g a ^ 2 := primrec_pow.comp hg (const 2)
  refine primrecPred_exists_lt (primrec_pow.comp b₀ snd) <|
    primrecPred_exists_lt (primrec_pow.comp (b₀.comp fst)
      (square (nat_add.comp (square snd) snd) |>.comp fst)) <|
    primrecPred_exists_lt (primrec_pow.comp (b₀.comp (fst.comp fst))
      ((square snd).comp (fst.comp fst))) ?_
  apply primrecPred_isAdmissible
  exact (fst.comp (fst.comp (fst.comp fst))).pair <| (snd.comp (fst.comp (fst.comp fst))).pair <|
    (snd.comp (fst.comp fst)).pair <| (snd.comp fst).pair snd

end Primrec

/-! ### The test is correct -/

section Correct

variable {k : ℕ} {e : Tables} {i j : ℕ} {S T : LabelledTree k}

/-- Tree number i of the tables is T. -/
structure Lists (e : Tables) (i : ℕ) (T : LabelledTree k) : Prop where
  size : size e i = T.size
  meet : ∀ x y : Fin T.size, meet e i x y = T.ancestry.inf x y
  label : ∀ x : Fin T.size, label e i x = T.label x

theorem Lists.isTree (h : Lists e i T) (he : e.1 = k) (hi : T.size ≤ i + 1) : IsTree e i := by
  have le_iff (x y : Fin T.size) : (T.ancestry.inf x y : ℕ) = x ↔ T.ancestry.le x y :=
    Fin.val_inj.trans (@inf_eq_left _ T.ancestry x y)
  rw [IsTree, h.size]
  refine ⟨T.inhabited, hi, fun x hx => ?_⟩
  lift x to Fin T.size using hx
  refine ⟨by rw [h.label, he]; exact Fin.isLt _,
    (h.meet x x).trans (congrArg Fin.val (@inf_idem _ T.ancestry x)), fun y hy => ?_⟩
  lift y to Fin T.size using hy
  rw [h.meet x y, h.meet y x]
  refine ⟨Fin.isLt _, congrArg Fin.val (@inf_comm _ T.ancestry x y), fun z hz => ?_⟩
  lift z to Fin T.size using hz
  rw [h.meet y z, h.meet x z, h.meet, h.meet, le_iff, le_iff, le_iff, le_iff]
  refine ⟨congrArg Fin.val (@inf_assoc _ T.ancestry x y z), ?_⟩
  have := T.ancestors_linear x y z
  tauto

theorem exists_lists (h : IsTree e i) (he : e.1 = k) :
    ∃ T : LabelledTree k, T.size ≤ i + 1 ∧ Lists e i T := by
  obtain ⟨pos, le, laws⟩ := h
  let L : SemilatticeInf (Fin (size e i)) :=
    let _ : Min (Fin (size e i)) := ⟨fun x y => ⟨meet e i x y, ((laws x x.2).2.2 y y.2).1⟩⟩
    .mk' (fun x y => Fin.ext ((laws x x.2).2.2 y y.2).2.1)
      (fun x y z => Fin.ext (((laws x x.2).2.2 y y.2).2.2 z z.2).1)
      (fun x => Fin.ext (laws x x.2).2.1)
  have le_iff (x y : Fin (size e i)) : L.le x y ↔ meet e i x y = x :=
    inf_eq_left.symm.trans Fin.ext_iff
  refine ⟨⟨size e i, pos, L, fun x y z hxz hyz => ?_, fun x => ⟨label e i x, he ▸ (laws x x.2).1⟩⟩,
    le, rfl, fun _ _ => rfl, fun _ => rfl⟩
  rw [le_iff] at hxz hyz
  rw [le_iff, le_iff]
  have := (((laws x x.2).2.2 y y.2).2.2 z z.2).2
  tauto

theorem Lists.embeds_iff (hS : Lists e i S) (hT : Lists e j T) {m : ℕ} (hm : S.size ≤ m)
    (hb : T.size ≤ base e) : (∃ f < base e ^ m, EmbedsBy e i j f) ↔ S.Embeds T := by
  constructor
  · rintro ⟨f, -, h⟩
    rw [EmbedsBy, hS.size, hT.size] at h
    let g : Fin S.size → Fin T.size := fun x => ⟨digit (base e) f x, (h x x.2).1⟩
    refine ⟨⟨g, fun x y hxy => Fin.ext ?_⟩, fun x => Fin.ext ?_, fun x y => Fin.ext ?_⟩
    · exact (((h x x.2).2.2 y y.2).1).resolve_left (not_not.mpr (congrArg Fin.val hxy))
    · rw [← hT.label, ← hS.label]
      exact (h x x.2).2.1
    · rw [← hT.meet]
      have := ((h x x.2).2.2 y y.2).2
      rwa [hS.meet] at this
  · rintro ⟨g, colors, meets⟩
    obtain ⟨f, hf, digits⟩ := exists_digit_eq (b := base e) (N := m)
      (fun x => if h : x < S.size then g ⟨x, h⟩ else 0) (fun x _ => by
        split
        · exact (Fin.isLt _).trans_le hb
        · exact Nat.succ_pos _)
    have digit_eq (x : Fin S.size) : digit (base e) f x = g x := by
      simpa using digits x (x.2.trans_le hm)
    refine ⟨f, hf, ?_⟩
    rw [EmbedsBy, hS.size, hT.size]
    intro x hx
    lift x to Fin S.size using hx
    refine ⟨by rw [digit_eq]; exact Fin.isLt _,
      by rw [digit_eq, hT.label, hS.label, colors], fun y hy => ?_⟩
    lift y to Fin S.size using hy
    refine ⟨?_, by rw [hS.meet, digit_eq, digit_eq, digit_eq, hT.meet, meets]⟩
    simp only [digit_eq, Fin.val_inj, g.injective.eq_iff]
    tauto

theorem admissible_of_found {m : ℕ} (h : Found k m) : LabelledTree.Admissible k m := by
  obtain ⟨s, -, t, -, l, -, trees, bad⟩ := h
  choose T bound lists using fun i : Fin m => exists_lists (k := k) (trees i i.2) rfl
  refine ⟨T, bound, fun i j hij emb => bad j j.2 i hij ?_⟩
  exact ((lists i).embeds_iff (lists j) ((bound i).trans i.2)
    ((bound j).trans (by have := j.2; simp only [base]; omega))).mpr emb

theorem found_of_admissible {m : ℕ} (h : LabelledTree.Admissible k m) : Found k m := by
  obtain ⟨T, bound, bad⟩ := h
  have small (i : Fin m) : (T i).size ≤ m := (bound i).trans i.2
  obtain ⟨s, hs, sizes⟩ := exists_digit_eq (b := k + m + 1) (N := m)
    (fun i => if h : i < m then (T ⟨i, h⟩).size else 0) (fun i _ => by
      split
      · exact (small _).trans_lt (by omega)
      · omega)
  let meetEntry (i x y : ℕ) : ℕ :=
    if h : ∃ hi : i < m, x < (T ⟨i, hi⟩).size ∧ y < (T ⟨i, hi⟩).size then
      (T ⟨i, h.1⟩).ancestry.inf ⟨x, h.2.1⟩ ⟨y, h.2.2⟩ else 0
  let labelEntry (i x : ℕ) : ℕ :=
    if h : ∃ hi : i < m, x < (T ⟨i, hi⟩).size then (T ⟨i, h.1⟩).label ⟨x, h.2⟩ else 0
  obtain ⟨t, ht, meets⟩ := exists_digit_eq (b := k + m + 1) (N := (m ^ 2 + m) ^ 2)
    (fun p => meetEntry p.unpair.1.unpair.1 p.unpair.1.unpair.2 p.unpair.2) (fun _ _ => by
      unfold meetEntry
      split
      · exact (Fin.isLt _).trans_le ((small _).trans (by omega))
      · omega)
  obtain ⟨l, hl, labels⟩ := exists_digit_eq (b := k + m + 1) (N := m ^ 2)
    (fun p => labelEntry p.unpair.1 p.unpair.2) (fun _ _ => by
      unfold labelEntry
      split
      · exact (Fin.isLt _).trans_le (by omega)
      · omega)
  have lists (i : Fin m) : Lists (k, m, s, t, l) i (T i) := by
    have pair_lt (x : Fin (T i).size) : Nat.pair i x < m ^ 2 := by
      refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
      have := x.2.trans_le (small i)
      omega
    refine ⟨(sizes i i.2).trans (dite_eq_left i.2), fun x y => ?_, fun x => ?_⟩
    · have hp : Nat.pair (Nat.pair i x) y < (m ^ 2 + m) ^ 2 := by
        refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
        have := pair_lt x
        have := y.2.trans_le (small i)
        omega
      refine (meets _ hp).trans ?_
      simp only [Nat.unpair_pair]
      exact dite_eq_left ⟨i.2, x.2, y.2⟩
    · refine (labels _ (pair_lt x)).trans ?_
      simp only [Nat.unpair_pair]
      exact dite_eq_left ⟨i.2, x.2⟩
  refine ⟨s, hs, t, ht, l, hl, fun i hi => (lists ⟨i, hi⟩).isTree rfl (bound _), ?_⟩
  intro j hj i hij h
  exact bad ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij (((lists _).embeds_iff (lists _) (small _)
    ((small _).trans (by simp only [base]; omega))).mp h)

end Correct

end Googology.TreeSearch
