import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Two-colorings of the directions of a five-dimensional cube

An edge of a binary cube has a direction, a vector with entries 0, 1, -1 that is determined up to
sign. Two directions a and b with disjoint supports span a rectangle, whose diagonals have the
directions a + b and a - b. If parallel edges have the same color, a monochromatic planar clique is
such a rectangle with a, b, a + b and a - b of one color.

Lavrov, Lee and Mackey (https://arxiv.org/abs/1304.6910, Lemma 2.2) found by computer that six
dimensions force one. Here all directions without a zero entry have the same color, and then five
dimensions suffice, by a short case distinction. The case distinction is written down as a
certificate, which was found by a computer search. The kernel evaluates its checker.
-/

namespace Googology
namespace CubeDirections

/-- A direction in five dimensions. Entry 2 means -1. -/
abbrev Dir := Fin 5 → ZMod 3

/-- The sides and diagonals of a rectangle have the same color. -/
def HasRectangle (color : Dir → Bool) : Prop :=
  ∃ a b : Dir, a ≠ 0 ∧ b ≠ 0 ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
    color b = color a ∧ color (a + b) = color a ∧ color (a - b) = color a

/-- A case distinction. A leaf names the sides of a monochromatic rectangle. A split asks for the
color of a direction. Directions are given by their entries as digits in base three. -/
inductive Cases
  | leaf (a b : ℕ)
  | split (a : ℕ) (yes no : Cases)

/-- The direction with the given digits. -/
def dir (n : ℕ) : Dir := fun i => ((n / 3 ^ i.val : ℕ) : ZMod 3)

/-- A direction, or its opposite, is in the list. -/
def listed (l : List ℕ) (a : Dir) : Bool := l.any fun n => dir n = a || dir n = -a

/-- Check a case distinction, given directions of color true and of color false. -/
def check : Cases → List ℕ → List ℕ → Bool
  | .leaf m n, yes, no =>
    let a := dir m
    let b := dir n
    a ≠ 0 && b ≠ 0 && (∀ i, a i = 0 ∨ b i = 0) &&
      ([a, b, a + b, a - b].all (listed yes) || [a, b, a + b, a - b].all (listed no))
  | .split n s t, yes, no => check s (n :: yes) no && check t yes (n :: no)

theorem color_of_listed {color : Dir → Bool} (neg : ∀ a, color (-a) = color a)
    {l : List ℕ} {c : Bool}
    (hl : ∀ n ∈ l, color (dir n) = c) {a : Dir} (ha : listed l a) : color a = c := by
  obtain ⟨n, hn, h⟩ := List.any_eq_true.mp ha
  rcases (by simpa using h : dir n = a ∨ dir n = -a) with h | h
  · rw [← h, hl n hn]
  · rw [← neg, ← h, hl n hn]

theorem hasRectangle_of_check {color : Dir → Bool} (neg : ∀ a, color (-a) = color a) (s : Cases) :
    ∀ yes no : List ℕ, check s yes no → (∀ n ∈ yes, color (dir n) = true) →
      (∀ n ∈ no, color (dir n) = false) → HasRectangle color := by
  induction s with
  | leaf m n =>
    intro yes no h hyes hno
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_cons,
      List.all_nil, Bool.and_true] at h
    obtain ⟨⟨⟨a, b⟩, disjoint⟩, ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩⟩ := h
    · have color_eq {a} := color_of_listed (a := a) neg hyes
      exact ⟨_, _, a, b, disjoint, by rw [color_eq h₁, color_eq h₂],
        by rw [color_eq h₁, color_eq h₃], by rw [color_eq h₁, color_eq h₄]⟩
    · have color_eq {a} := color_of_listed (a := a) neg hno
      exact ⟨_, _, a, b, disjoint, by rw [color_eq h₁, color_eq h₂],
        by rw [color_eq h₁, color_eq h₃], by rw [color_eq h₁, color_eq h₄]⟩
  | split n s t ihs iht =>
    intro yes no h hyes hno
    simp only [check, Bool.and_eq_true] at h
    cases hn : color (dir n)
    · exact iht yes (n :: no) h.2 hyes (by simpa [hn] using hno)
    · exact ihs (n :: yes) no h.1 (by simpa [hn] using hyes) hno

/-- The directions without a zero entry, one of each opposite pair. -/
def fullDirections : List ℕ :=
  [121, 202, 148, 229, 130, 211, 157, 238, 124, 205, 151, 232, 133, 214, 160, 241]

/-- The certificate. -/
def certificate : Cases :=
  .split 3 (.split 235 (.leaf 3 235) (.split 154 (.leaf 3 154) (.split 208 (.leaf 3 208) (.split
  127 (.leaf 3 127) (.split 226 (.leaf 3 226) (.split 145 (.leaf 3 145) (.split 199 (.leaf 3 199)
  (.split 118 (.leaf 3 118) (.split 81 (.split 79 (.leaf 81 79) (.split 52 (.leaf 81 52) (.split
  70 (.leaf 81 70) (.split 10 (.split 219 (.leaf 10 219) (.split 1 (.split 237 (.leaf 1 237)
  (.split 228 (.leaf 1 228) (.split 9 (.split 19 (.leaf 9 1) (.split 189 (.split 108 (.split 27
  (.leaf 81 27) (.split 25 (.leaf 189 25) (.leaf 27 25))) (.leaf 108 19)) (.leaf 189 19))) (.leaf
  9 219)))) (.split 225 (.split 144 (.split 63 (.leaf 81 63) (.split 7 (.leaf 7 225) (.leaf 63
  7))) (.leaf 1 144)) (.leaf 1 225)))) (.split 189 (.split 108 (.split 27 (.leaf 81 27) (.split 25
  (.leaf 189 25) (.leaf 27 25))) (.leaf 108 10)) (.leaf 189 10)))))) (.split 73 (.split 46 (.split
  64 (.split 165 (.leaf 165 73) (.split 9 (.split 55 (.leaf 9 55) (.split 142 (.leaf 9 142)
  (.split 220 (.leaf 9 220) (.leaf 165 55)))) (.split 217 (.split 190 (.split 21 (.leaf 21 217)
  (.split 163 (.split 27 (.leaf 27 163) (.split 75 (.leaf 163 75) (.split 48 (.leaf 163 48) (.leaf
  27 21)))) (.split 63 (.split 1 (.leaf 1 63) (.split 88 (.leaf 63 88) (.split 166 (.leaf 63 166)
  (.leaf 1 165)))) (.leaf 63 163)))) (.leaf 9 190)) (.leaf 9 217)))) (.leaf 81 64)) (.leaf 81 46))
  (.leaf 81 73))))))))))) (.split 9 (.split 223 (.leaf 9 223) (.split 142 (.leaf 9 142) (.split
  196 (.leaf 9 196) (.split 115 (.leaf 9 115) (.split 220 (.leaf 9 220) (.split 139 (.leaf 9 139)
  (.split 193 (.leaf 9 193) (.split 217 (.split 136 (.split 190 (.split 21 (.leaf 21 217) (.split
  1 (.split 189 (.leaf 1 189) (.split 156 (.leaf 1 156) (.split 210 (.leaf 1 210) (.leaf 189
  21)))) (.split 219 (.split 192 (.split 19 (.leaf 19 219) (.split 55 (.split 81 (.leaf 81 55)
  (.split 183 (.leaf 55 183) (.split 102 (.leaf 55 102) (.leaf 81 21)))) (.split 165 (.split 27
  (.leaf 27 165) (.split 73 (.leaf 165 73) (.split 46 (.leaf 165 46) (.leaf 27 19)))) (.leaf 165
  55)))) (.leaf 1 192)) (.leaf 1 219)))) (.leaf 3 190)) (.leaf 3 136)) (.leaf 3 217)))))))))
  (.split 190 (.split 21 (.leaf 21 190) (.split 12 (.leaf 12 190) (.leaf 9 3))) (.split 217
  (.split 21 (.leaf 21 217) (.split 12 (.leaf 12 217) (.leaf 9 3))) (.split 27 (.split 187 (.leaf
  27 187) (.split 106 (.leaf 27 106) (.split 178 (.leaf 27 178) (.split 97 (.leaf 27 97) (.split
  184 (.leaf 27 184) (.split 94 (.leaf 27 94) (.split 169 (.split 181 (.split 88 (.split 91
  (.split 63 (.leaf 63 169) (.split 57 (.leaf 57 181) (.split 90 (.split 1 (.leaf 1 90) (.split 34
  (.leaf 90 34) (.split 58 (.leaf 90 58) (.leaf 1 57)))) (.split 7 (.split 81 (.leaf 81 7) (.split
  225 (.leaf 7 225) (.split 144 (.leaf 7 144) (.leaf 81 63)))) (.leaf 90 7))))) (.leaf 3 91))
  (.leaf 9 88)) (.leaf 3 181)) (.leaf 9 169)))))))) (.split 163 (.split 75 (.leaf 163 75) (.split
  48 (.leaf 163 48) (.split 66 (.leaf 163 66) (.split 39 (.leaf 163 39) (.split 57 (.split 36
  (.split 30 (.split 169 (.leaf 36 169) (.split 166 (.leaf 36 166) (.split 193 (.split 223 (.leaf
  30 163) (.split 196 (.split 220 (.leaf 57 163) (.leaf 3 217)) (.leaf 27 169))) (.split 220
  (.split 196 (.leaf 57 163) (.leaf 3 190)) (.leaf 27 166))))) (.leaf 9 30)) (.leaf 3 36)) (.leaf
  9 57)))))) (.leaf 27 163))))))

/-- If the directions without a zero entry have the same color, there is a monochromatic
rectangle with monochromatic diagonals. -/
theorem hasRectangle {color : Dir → Bool} (neg : ∀ a, color (-a) = color a)
    (full : ∀ a, (∀ i, a i ≠ 0) → color a = true) : HasRectangle color :=
  hasRectangle_of_check neg certificate fullDirections [] (by decide +kernel)
    (fun n hn => full _ ((by decide +kernel : ∀ n ∈ fullDirections, ∀ i, dir n i ≠ 0) n hn))
    (by simp)

end CubeDirections
end Googology
