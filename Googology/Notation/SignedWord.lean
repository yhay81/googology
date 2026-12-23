import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fin.Rev

/-!
# Words with variables that may be reversed

A coordinate of a parameter space is a letter, a variable, or a reversed variable. Writing it as
one symbol, instead of a combinatorial subspace with a separate set of reversed coordinates, makes
it easy to substitute one parameter space into another.
-/

namespace Googology
namespace SignedWord

/-- A letter, or a variable with a mark saying whether it is reversed. -/
abbrev Symb (a d : ℕ) := Fin a ⊕ Fin d × Bool

/-- The letter a symbol denotes once the variables have values. -/
def value {a d : ℕ} : Symb a d → (Fin d → Fin a) → Fin a
  | .inl c, _ => c
  | .inr (j, r), x => if r then (x j).rev else x j

/-- Every variable occurs. -/
def Proper {a d n : ℕ} (w : Fin n → Symb a d) : Prop := ∀ j, ∃ i r, w i = .inr (j, r)

/-- The point of a combinatorial subspace, with the letters at the marked coordinates reversed. -/
def point {a d n : ℕ} (space : Combinatorics.Subspace (Fin d) (Fin a) (Fin n))
    (flip : Fin n → Bool) (x : Fin d → Fin a) (i : Fin n) : Fin a :=
  if flip i then (space x i).rev else space x i

/-- A subspace with reversed coordinates is a word of symbols. -/
theorem exists_word {a d n : ℕ} (space : Combinatorics.Subspace (Fin d) (Fin a) (Fin n))
    (flip : Fin n → Bool) :
    ∃ w : Fin n → Symb a d, Proper w ∧ ∀ x i, point space flip x i = value (w i) x := by
  refine ⟨fun i => (space.idxFun i).elim
    (fun c => .inl (if flip i then c.rev else c)) (fun j => .inr (j, flip i)), fun j => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := space.proper j
    exact ⟨i, flip i, by simp [hi]⟩
  · intro x i
    cases h : space.idxFun i <;> simp [point, value, Combinatorics.Subspace.coe_apply, h]

/-- A word of symbols in which every variable occurs is a subspace with reversed coordinates. -/
theorem exists_space {a d n : ℕ} {w : Fin n → Symb a d} (hw : Proper w) :
    ∃ (space : Combinatorics.Subspace (Fin d) (Fin a) (Fin n)) (flip : Fin n → Bool),
      ∀ x i, point space flip x i = value (w i) x := by
  refine ⟨⟨fun i => (w i).map id Prod.fst, fun j => ?_⟩,
    fun i => (w i).elim (fun _ => false) Prod.snd, ?_⟩
  · obtain ⟨i, r, hi⟩ := hw j
    exact ⟨i, by simp [hi]⟩
  · intro x i
    rcases h : w i with c | ⟨j, r⟩ <;>
      simp [point, value, Combinatorics.Subspace.coe_apply, h]

/-! ## Four letters as pairs of bits -/

/-- Two bits as one of four letters. An edge between two binary words becomes a word of these. -/
def pair (p q : Fin 2) : Fin 4 := ⟨2 * p + q, by omega⟩

/-- The first bit of a letter. -/
def fstBit (z : Fin 4) : Fin 2 := ⟨z / 2, by omega⟩

/-- The second bit of a letter. -/
def sndBit (z : Fin 4) : Fin 2 := ⟨z % 2, by omega⟩

theorem pair_bits : ∀ z, pair (fstBit z) (sndBit z) = z := by decide
theorem fstBit_pair : ∀ p q, fstBit (pair p q) = p := by decide
theorem sndBit_pair : ∀ p q, sndBit (pair p q) = q := by decide
theorem pair_rev : ∀ p q, pair p.rev q.rev = (pair p q).rev := by decide
theorem fstBit_rev : ∀ z, fstBit z.rev = (fstBit z).rev := by decide
theorem sndBit_rev : ∀ z, sndBit z.rev = (sndBit z).rev := by decide

end SignedWord
end Googology
