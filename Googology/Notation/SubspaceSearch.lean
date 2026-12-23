import Googology.Notation.DigitCode
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Sym.Sym2

/-!
# Searching for monochromatic subspaces is primitive recursive

A word of length n over a letters is a number below a^n. A d-dimensional subspace of such words is
a number written with a + d digits, where the first a digits are the constant letters and the
others are the variables. A second number says which coordinates reverse their letter. A coloring
of all pairs of words is a number in base two.

So "every coloring has a monochromatic subspace" is a statement with bounded quantifiers about
numbers, and a primitive recursive test decides it.
-/

namespace Googology.SubspaceSearch

open DigitCode Primrec Combinatorics

/-! ### The test -/

/-- Letter i of the point x of the subspace p, with the reversals q. -/
def entry (a d p q x i : ℕ) : ℕ :=
  let v := if digit (a + d) p i < a then digit (a + d) p i else digit a x (digit (a + d) p i - a)
  if digit 2 q i = 1 then a - 1 - v else v

/-- The point x of the subspace, as a number. -/
def image (a d n p q x : ℕ) : ℕ := ((List.range n).map fun i => entry a d p q x i * a ^ i).sum

/-- Every variable occurs. -/
def Proper (a d n p : ℕ) : Prop := ∀ e < d, ∃ i < n, digit (a + d) p i = a + e

/-- The place of an unordered pair in a table. -/
def edge (u v : ℕ) : ℕ := Nat.pair (min u v) (max u v)

/-- Every coloring of the pairs of points of the n-dimensional cube has a monochromatic subcube. -/
def FoundCube (d n : ℕ) : Prop :=
  ∀ c < 2 ^ (2 ^ n) ^ 2, ∃ p < (2 + d) ^ n, ∃ q < 2 ^ n, Proper 2 d n p ∧
    ∃ v < 2, ∀ x < 2 ^ d, ∀ y < 2 ^ d,
      x = y ∨ digit 2 c (edge (image 2 d n p q x) (image 2 d n p q y)) = v

section Primrec

variable {α : Type*} [Primcodable α] {d n p q x : α → ℕ}

theorem primrec_image (a : ℕ) (hd : Primrec d) (hn : Primrec n) (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun t => image a (d t) (n t) (p t) (q t) (x t) := by
  refine list_sum (list_map (list_range.comp hn) ?_)
  have i : Primrec fun t : α × ℕ => t.2 := snd
  have base : Primrec fun t : α × ℕ => a + d t.1 := nat_add.comp (const a) (hd.comp fst)
  have symbol := primrec_digit base (hp.comp fst) i
  have v := ite (nat_lt.comp symbol (const a)) symbol
    (primrec_digit (const a) (hx.comp fst) (nat_sub.comp symbol (const a)))
  exact nat_mul.comp (ite (Primrec.eq.comp (primrec_digit (const 2) (hq.comp fst) i) (const 1))
    (nat_sub.comp (const (a - 1)) v) v) (primrec_pow.comp (const a) i)

theorem primrecPred_proper (a : ℕ) (hd : Primrec d) (hn : Primrec n) (hp : Primrec p) :
    PrimrecPred fun t => Proper a (d t) (n t) (p t) := by
  refine primrecPred_forall_lt hd <| primrecPred_exists_lt (hn.comp fst) ?_
  exact Primrec.eq.comp (primrec_digit (nat_add.comp (const a) (hd.comp (fst.comp fst)))
    (hp.comp (fst.comp fst)) snd) (nat_add.comp (const a) (snd.comp fst))

theorem primrecRel_foundCube : PrimrecRel FoundCube := by
  have pow {β : Type} [Primcodable β] {g : β → ℕ} (hg : Primrec g) :
      Primrec fun t => 2 ^ g t := primrec_pow.comp (const 2) hg
  refine primrecPred_forall_lt (pow (primrec_pow.comp (pow snd) (const 2))) <|
    primrecPred_exists_lt (primrec_pow.comp (nat_add.comp (const 2) (fst.comp fst))
      (snd.comp fst)) <|
    primrecPred_exists_lt (pow (snd.comp (fst.comp fst))) <|
    (primrecPred_proper 2 (fst.comp (fst.comp (fst.comp fst)))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst)).and <|
    primrecPred_exists_lt (const 2) <|
    primrecPred_forall_lt (pow (fst.comp (fst.comp (fst.comp (fst.comp fst))))) <|
    primrecPred_forall_lt (pow (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))) ?_
  have t₃ : Primrec fun t : (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => t.1.1.1 :=
    fst.comp (fst.comp fst)
  have t₀ := fst.comp (fst.comp (fst.comp t₃))
  have point {z : (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) → ℕ} (hz : Primrec z) :=
    primrec_image 2 (fst.comp t₀) (snd.comp t₀) (snd.comp (fst.comp t₃)) (snd.comp t₃) hz
  have x := point (snd.comp fst)
  have y := point snd
  exact (Primrec.eq.comp (snd.comp fst) snd).or <|
    Primrec.eq.comp (primrec_digit (const 2) (snd.comp (fst.comp (fst.comp t₃)))
      (Primrec₂.natPair.comp (nat_min.comp x y) (nat_max.comp x y))) (snd.comp (fst.comp fst))

end Primrec

/-! ### The test is correct -/

section Correct

variable {a d n p q : ℕ}

/-- A word as a number. -/
def code (x : Fin n → Fin a) : ℕ := finFunctionFinEquiv x

theorem code_lt (x : Fin n → Fin a) : code x < a ^ n := Fin.isLt _

theorem exists_code_eq {c : ℕ} (hc : c < a ^ n) : ∃ x : Fin n → Fin a, code x = c :=
  ⟨finFunctionFinEquiv.symm ⟨c, hc⟩, by simp [code]⟩

theorem digit_code (x : Fin n → Fin a) (i : Fin n) : digit a (code x) i = x i :=
  congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply x) i)

/-- The point x of a subspace in which some coordinates reverse their letter. -/
def point (space : Subspace (Fin d) (Fin a) (Fin n)) (flip : Fin n → Bool) (x : Fin d → Fin a)
    (i : Fin n) : Fin a :=
  if flip i then (space x i).rev else space x i

/-- The numbers p and q describe the subspace and its reversals. -/
structure Describes (p q : ℕ) (space : Subspace (Fin d) (Fin a) (Fin n)) (flip : Fin n → Bool) :
    Prop where
  symbol : ∀ i : Fin n,
    digit (a + d) p i = (space.idxFun i).elim (fun b => b.val) (fun e => a + e.val)
  flip : ∀ i : Fin n, digit 2 q i = 1 ↔ flip i = true

variable {space : Subspace (Fin d) (Fin a) (Fin n)} {flip : Fin n → Bool}

theorem Describes.proper (h : Describes p q space flip) : Proper a d n p := by
  intro e he
  obtain ⟨i, hi⟩ := space.proper ⟨e, he⟩
  exact ⟨i, i.isLt, by rw [h.symbol, hi]; rfl⟩

theorem Describes.image (h : Describes p q space flip) (x : Fin d → Fin a) :
    image a d n p q (code x) = code (point space flip x) := by
  have value (i : Fin n) : (if digit (a + d) p i < a then digit (a + d) p i else
      digit a (code x) (digit (a + d) p i - a)) = (space x i).val := by
    rw [h.symbol, Subspace.coe_apply]
    cases space.idxFun i with
    | inl b => simp
    | inr e => simp [digit_code]
  rw [SubspaceSearch.image, ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def,
    code, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change entry a d p q (code x) i * a ^ i.val = _
  rw [entry, value, point]
  by_cases hi : flip i = true
  · simp [(h.flip i).mpr hi, hi, Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  · simp [mt (h.flip i).mp hi, hi]

theorem exists_describes (space : Subspace (Fin d) (Fin a) (Fin n)) (flip : Fin n → Bool) :
    ∃ p < (a + d) ^ n, ∃ q < 2 ^ n, Describes p q space flip := by
  let symbol (i : Fin n) : Fin (a + d) := (space.idxFun i).elim (Fin.castAdd d) (Fin.natAdd a)
  let reversal (i : Fin n) : Fin 2 := if flip i then 1 else 0
  refine ⟨code symbol, code_lt _, code reversal, code_lt _, fun i => ?_, fun i => ?_⟩
  · rw [digit_code]
    cases h : space.idxFun i <;> simp [symbol, h]
  · rw [digit_code]
    cases h : flip i <;> simp [reversal, h]

theorem exists_subspace (hp : p < (a + d) ^ n) (proper : Proper a d n p) :
    ∃ (space : Subspace (Fin d) (Fin a) (Fin n)) (flip : Fin n → Bool),
      Describes p q space flip := by
  obtain ⟨symbol, rfl⟩ := exists_code_eq hp
  refine ⟨⟨fun i => finSumFinEquiv.symm (symbol i), fun e => ?_⟩, fun i => digit 2 q i = 1,
    fun i => ?_, fun i => by simp⟩
  · obtain ⟨i, hi, h⟩ := proper e e.isLt
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [Equiv.symm_apply_eq]
    exact Fin.ext ((digit_code symbol ⟨i, hi⟩).symm.trans h)
  · rw [digit_code]
    dsimp only
    obtain ⟨b, hb⟩ := finSumFinEquiv.surjective (symbol i)
    rw [← hb, Equiv.symm_apply_apply]
    cases b <;> simp

/-- The word that a number stands for. -/
def word [NeZero a] (n u : ℕ) (i : Fin n) : Fin a := ⟨digit a u i, Nat.mod_lt _ (NeZero.pos a)⟩

theorem word_code [NeZero a] (x : Fin n → Fin a) : word n (code x) = x :=
  funext fun i => Fin.ext (digit_code x i)

/-- The digit that stands for a color. -/
theorem toNat_digit (c i : ℕ) : (digit 2 c i == 1).toNat = digit 2 c i := by
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ i) with h | h <;> simp [digit, h]

theorem edge_comm (u v : ℕ) : edge u v = edge v u := by rw [edge, edge, min_comm, max_comm]

theorem edge_lt {N u v : ℕ} (hu : u < N) (hv : v < N) : edge u v < N ^ 2 :=
  (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)

/-- The numerical test for pairs of points is correct. -/
theorem foundCube_iff : FoundCube d n ↔ ∀ color : Sym2 (Fin n → Fin 2) → Bool,
    ∃ (space : Subspace (Fin d) (Fin 2) (Fin n)) (flip : Fin n → Bool) (c : Bool),
      ∀ x y : Fin d → Fin 2, x ≠ y → color s(point space flip x, point space flip y) = c := by
  constructor
  · intro h color
    obtain ⟨c, hc, hcolor⟩ := exists_digit_eq (b := 2) (N := (2 ^ n) ^ 2)
      (fun e => (color s(word n e.unpair.1, word n e.unpair.2)).toNat) fun _ _ => Bool.toNat_lt _
    have hcolor (x y : Fin n → Fin 2) :
        digit 2 c (edge (code x) (code y)) = (color s(x, y)).toNat := by
      rw [hcolor _ (edge_lt (code_lt x) (code_lt y)), edge, Nat.unpair_pair]
      rcases le_total (code x) (code y) with h | h
      · rw [min_eq_left h, max_eq_right h, word_code, word_code]
      · rw [min_eq_right h, max_eq_left h, word_code, word_code, Sym2.eq_swap]
    obtain ⟨p, hp, q, -, proper, v, -, mono⟩ := h c hc
    obtain ⟨space, flip, hspace⟩ := exists_subspace (q := q) hp proper
    refine ⟨space, flip, v == 1, fun x y hxy => ?_⟩
    have := (mono _ (code_lt x) _ (code_lt y)).resolve_left fun h =>
      hxy (by rw [← word_code x, h, word_code])
    rw [hspace.image, hspace.image, hcolor] at this
    rw [← this]
    cases color _ <;> rfl
  · intro h c _
    obtain ⟨space, flip, v, mono⟩ := h <| Sym2.lift
      ⟨fun x y => digit 2 c (edge (code x) (code y)) == 1, fun x y => by simp only [edge_comm]⟩
    obtain ⟨p, hp, q, hq, hspace⟩ := exists_describes space flip
    refine ⟨p, hp, q, hq, hspace.proper, v.toNat, Bool.toNat_lt v, fun x hx y hy => ?_⟩
    obtain ⟨x, rfl⟩ := exists_code_eq hx
    obtain ⟨y, rfl⟩ := exists_code_eq hy
    refine or_iff_not_imp_left.mpr fun hxy => ?_
    rw [hspace.image, hspace.image, ← mono x y fun h => hxy (congrArg code h), Sym2.lift_mk,
      toNat_digit]

end Correct

end Googology.SubspaceSearch
