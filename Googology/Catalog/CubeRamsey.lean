import Googology.Graph.Attr
import Googology.Notation.FirstWitness
import Googology.Notation.BinaryArrow
import Googology.Notation.CubeCliques
import Googology.Notation.CubeEdges
import Googology.Notation.TicTacToeBound
import Googology.Notation.GrahamRothschild
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Sym.Sym2

/-!
# Ramsey numbers for cubes and words

A monochromatic planar clique motivates Graham’s number. The related word-coloring problems give sharper bounds.
-/

namespace Googology
namespace Cube

abbrev Grid (a n : ℕ) := Fin n → Fin a

/-- A coordinate of a parameter word may be constant, a variable, or a reversed variable.
Reversing a constant just selects another constant. Each variable occurs by Subspace.proper. -/
def signed {a d n : ℕ} (space : Combinatorics.Subspace (Fin d) (Fin a) (Fin n))
    (flip : Fin n → Bool) (x : Grid a d) (i : Fin n) : Fin a :=
  if flip i then (space x i).rev else space x i

def HJ (d n : ℕ) : Prop := ∀ color : Grid 4 n → Bool,
  ∃ space : Combinatorics.Subspace (Fin d) (Fin 4) (Fin n), space.IsMono color

def TTT (d n : ℕ) : Prop := ∀ color : Grid 4 n → Bool,
  ∃ (space : Combinatorics.Subspace (Fin d) (Fin 4) (Fin n)) (flip : Fin n → Bool) (c : Bool),
    ∀ x, color (signed space flip x) = c

theorem hj_exists (d : ℕ) : ∃ n, HJ d n :=
  Combinatorics.Subspace.exists_mono_in_high_dimension_fin (Fin 4) Bool (Fin d)

theorem ttt_of_hj {d n : ℕ} (h : HJ d n) : TTT d n := by
  intro color
  obtain ⟨space, c, hc⟩ := h color
  exact ⟨space, fun _ => false, c, hc⟩

theorem ttt_exists (d : ℕ) : ∃ n, TTT d n := (hj_exists d).imp fun _ => ttt_of_hj

/-- Color unordered edges. Values on diagonal pairs are ignored. -/
def Graham (d n : ℕ) : Prop := ∀ color : Sym2 (Grid 2 n) → Bool,
  ∃ (space : Combinatorics.Subspace (Fin d) (Fin 2) (Fin n)) (flip : Fin n → Bool) (c : Bool),
    ∀ x y : Grid 2 d, x ≠ y → color (Sym2.mk (signed space flip x) (signed space flip y)) = c

theorem graham_exists (d : ℕ) : ∃ n, Graham d n := by
  obtain ⟨n, hn⟩ := GrahamRothschild.exists_mono_cube d
  refine ⟨n, fun color => ?_⟩
  obtain ⟨f, ⟨space, flip, hf⟩, c, hc⟩ := hn color
  obtain rfl : f = signed space flip := funext fun x => funext (hf x)
  exact ⟨space, flip, c, hc⟩

end Cube

/-- Graham(d) is the least dimension of a binary cube in which every red-blue coloring of
the complete graph yields a monochromatic d-dimensional subcube. Coordinates in a subcube
may copy or reverse variables. At d = 2, all six edges joining four coplanar vertices must
agree. Lavrov, Lee and Mackey distinguish this minimum from Graham's famous upper bound. -/
@[googol_node "Graham’s cube dimension Graham({})"]
noncomputable def grahamDimension : Fn := fun d => firstWitness (Cube.Graham d)

/-- HJ(4,2,d) is the minimum dimension where every two-coloring of four-letter words
contains a monochromatic d-dimensional combinatorial space. A coordinate fixes a letter
or copies a variable, and every variable occurs. -/
@[googol_node "Hales–Jewett HJ(4,2,{})"]
noncomputable def halesJewett (d : ℕ) : Num := by
  classical exact ((Nat.find (Cube.hj_exists d) : ℕ) : ℕ∞)

/-- TTT(4,2,d) is the same least-dimension problem as HJ(4,2,d), allowing variables in
either order: reversing a four-letter variable interchanges 0 with 3 and 1 with 2.
The six-dimensional case enters the bound on Graham(2). -/
@[googol_node "Tic-tac-toe TTT(4,2,{})"]
noncomputable def ticTacToe (d : ℕ) : Num := by
  classical exact ((Nat.find (Cube.ttt_exists d) : ℕ) : ℕ∞)

@[googol_edge] theorem halesJewett_finite : Fn.AllFinite halesJewett :=
  fun _ => ENat.natCast_ne_top _

@[googol_edge] theorem ticTacToe_finite : Fn.AllFinite ticTacToe :=
  fun _ => ENat.natCast_ne_top _

/-- Hales–Jewett over pairs of bits makes the color of an edge depend only on the first coordinate
where its endpoints differ and on the common part before it. Combinatorial lines then remove the
dependence on the common part, and the pigeonhole principle selects d coordinates of one color. -/
@[googol_edge] theorem grahamDimension_finite : Fn.AllFinite grahamDimension := by
  intro d
  obtain ⟨n, hn⟩ := Cube.graham_exists d
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) (firstWitness_le hn)

/-- Every ordinary combinatorial space is a tic-tac-toe space with no coordinate reversed. -/
@[googol_edge] theorem ticTacToe_le_halesJewett : Fn.LeFrom 0 ticTacToe halesJewett := by
  classical
  exact fun d _ => Nat.cast_le.mpr (Nat.find_min' (Cube.ttt_exists d)
    (Cube.ttt_of_hj (Nat.find_spec (Cube.hj_exists d))))

/-- Color the edges of the (n + 1)-cube by the four-letter words of their last n coordinates,
each edge directed from its lexicographically smaller end. In a monochromatic planar clique,
the four edges that change the first varying coordinate spell a monochromatic tic-tac-toe line.
Hence TTT(4,2,1) + 1 ≤ Graham(2). -/
@[googol_edge] theorem ticTacToe_one_lt_cube_two : ticTacToe 1 < grahamDimension 2 := by
  classical
  by_cases h : ∃ n, Cube.Graham 2 n
  · have dim : Cube.Graham 2 (Nat.find h) := Nat.find_spec h
    rw [grahamDimension, firstWitness_eq dim fun _ => Nat.find_min h]
    generalize Nat.find h = n at dim
    cases n with
    | zero =>
      obtain ⟨space, -⟩ := dim fun _ => true
      exact (space.proper 0).elim fun i _ => i.elim0
    | succ m =>
      have line : Cube.TTT 1 m := SignedWord.exists_mono_space_of_edges dim
      exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (Nat.find_min' (Cube.ttt_exists 1) line))
  · rw [show grahamDimension 2 = ⊤ by simp [grahamDimension, firstWitness, h]]
    exact ENat.natCast_lt_top _

/-- The 1971 Graham–Rothschild upper bound for the planar clique problem. Apply
F(m) = 2 ↑ᵐ 3 seven times to 12. Lavrov, Lee and Mackey give this transcription in their
author manuscript. The minimum dimension is a separate entry, Graham(2). -/
@[googol_node "Graham–Rothschild bound"]
def grahamRothschild : Num := (((fun m => arrow 2 m 3)^[7] 12 : ℕ) : ℕ∞)

/-- The 2014 bound for Graham(2), obtained by Lavrov, Lee and Mackey after Theorem 1.3:
2↑↑(2↑↑(2↑↑9)). Each tetration uses its entire right-hand argument as the tower height. -/
@[googol_node "Lavrov–Lee–Mackey bound"]
def lavrovBound : Num := (arrow 2 2 (arrow 2 2 (arrow 2 2 9)) : ℕ)

/-- Lipka's Lemma 6 bounds TTT(4,2,6) + 1 by 2↑↑(2↑↑5138). Theorem 1 gives
the simpler headline bound 2↑↑↑5 for Graham(2). -/
@[googol_node "Lipka’s tower bound"]
def lipkaBound : Num := (arrow 2 2 (arrow 2 2 5138) : ℕ)

/-- Base-two pentation, 2↑↑↑n. At five and six it gives the short forms of the published
geometric Ramsey bounds. The five-argument value also occurs as a busy-beaver time bound. -/
@[googol_node "Binary pentation 2↑↑↑{}"]
def binaryPentation : Fn := fun n => (arrow 2 3 n : ℕ)

@[googol_edge] theorem binaryPentation_strict : StrictMono binaryPentation :=
  fun _ _ h => Nat.cast_lt.mpr (binaryArrow_strict 3 h)

@[googol_edge] theorem binaryPentation_finite : Fn.AllFinite binaryPentation := fun _ => ENat.natCast_ne_top _
@[googol_edge] theorem grahamRothschild_finite : grahamRothschild ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem lavrovBound_finite : lavrovBound ≠ ⊤ := ENat.natCast_ne_top _
@[googol_edge] theorem lipkaBound_finite : lipkaBound ≠ ⊤ := ENat.natCast_ne_top _

private theorem tower_four : arrow 2 2 4 = 65536 := by
  have step (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow, arrow_one]
  norm_num [step, show arrow 2 2 0 = 1 by rw [arrow]]

@[googol_edge] theorem lipka_lt_lavrov : lipkaBound < lavrovBound := by
  have h : 5138 < arrow 2 2 9 := calc
    5138 < 65536 := by decide
    _ = arrow 2 2 4 := tower_four.symm
    _ ≤ arrow 2 2 9 := (binaryArrow_strict 2).monotone (by decide)
  exact Nat.cast_lt.mpr (binaryArrow_strict 2 (binaryArrow_strict 2 h))

@[googol_edge] theorem ticTacToe_six_le_halesJewett : ticTacToe 6 ≤ halesJewett 6 :=
  ticTacToe_le_halesJewett 6 (by decide)

/-- Shelah's cube lemma, used twice, gives a 126-dimensional space on which a color depends only
on whether each letter is at least 2. On the letters 1 and 2 the more frequent color then contains
a six-dimensional tic-tac-toe space, because 126 = 2(2⁶ - 1). Each dimension in the cube lemma
adds two floors to a tower of twos, so the words need fewer than 2↑↑(2↑↑5138) letters. -/
@[googol_edge] theorem ticTacToe_six_lt_lipka : ticTacToe 6 < lipkaBound := by
  classical
  obtain ⟨n, lt, space⟩ := SignedWord.exists_length_six
  exact Nat.cast_lt.mpr ((Nat.find_min' (Cube.ttt_exists 6) space).trans_lt
    (Nat.lt_of_succ_lt lt))

/-- After two uses of Shelah's cube lemma, the color of an edge between two copies of a
1277-dimensional cube depends only on its lower end. A pigeonhole argument inside this cube gives
five dimensions in which all main diagonals of one copy have the same color, and a short case
distinction on the directions of edges finds a monochromatic planar clique there, unless there is
one that uses edges between the copies. The tower of twos comes from the cube lemma alone. -/
@[googol_edge] theorem grahamDimension_two_lt_lipka : grahamDimension 2 < lipkaBound := by
  obtain ⟨n, lt, clique⟩ := SignedWord.exists_dimension
  exact (firstWitness_le (P := Cube.Graham 2) clique).trans_lt (Nat.cast_lt.mpr lt)

/-- Lipka's bound is smaller, because 5138 < 2↑↑9. -/
@[googol_edge] theorem grahamDimension_two_le_lavrov : grahamDimension 2 ≤ lavrovBound :=
  (grahamDimension_two_lt_lipka.trans lipka_lt_lavrov).le

private theorem pent_step (n : ℕ) : arrow 2 3 (n + 1) = arrow 2 2 (arrow 2 3 n) := by rw [arrow]

private theorem pent_three : arrow 2 3 3 = 65536 := by
  have tstep (n : ℕ) : arrow 2 2 (n + 1) = 2 ^ arrow 2 2 n := by rw [arrow, arrow_one]
  have one : arrow 2 2 1 = 2 := by rw [tstep 0, show arrow 2 2 0 = 1 by rw [arrow]]; decide
  have two : arrow 2 2 2 = 4 := by rw [tstep 1, one]; decide
  rw [pent_step 2, pent_step 1, pent_step 0, show arrow 2 3 0 = 1 by rw [arrow], one, two, tower_four]

@[googol_edge] theorem lipka_lt_pentation_five : lipkaBound < binaryPentation 5 := by
  apply Nat.cast_lt.mpr
  rw [pent_step 4, pent_step 3, pent_three]
  exact binaryArrow_strict 2 (binaryArrow_strict 2 (by decide : 5138 < 65536))

@[googol_edge] theorem lavrov_lt_pentation_six : lavrovBound < binaryPentation 6 := by
  apply Nat.cast_lt.mpr
  rw [pent_step 5, pent_step 4, pent_step 3, pent_three]
  exact binaryArrow_strict 2 (binaryArrow_strict 2 (binaryArrow_strict 2 (by decide : 9 < 65536)))

/-- A single application of F(m) = 2 ↑ᵐ 3 is already enough. By the recursion for arrows,
2 ↑⁵ 3 = 2 ↑⁴ 4 = 2 ↑³ (2 ↑³ 4), which exceeds 2↑↑↑6 and hence the bound of Lavrov, Lee and
Mackey. Seven applications of F to 12 give at least F(12) ≥ F(5). -/
@[googol_edge] theorem grahamDimension_two_le_original : grahamDimension 2 ≤ grahamRothschild := by
  have one (r : ℕ) : arrow 2 r 1 = 2 := by
    induction r with
    | zero => rw [arrow]
    | succ r ih => rw [arrow, show arrow 2 (r + 1) 0 = 1 by rw [arrow], ih]
  have two (r : ℕ) : arrow 2 r 2 = 4 := by
    induction r with
    | zero => rw [arrow]
    | succ r ih => rw [arrow, one, ih]
  have big : 65536 ≤ arrow 2 3 4 := pent_three ▸ (binaryArrow_strict 3).monotone (by decide)
  have five : arrow 2 3 6 ≤ arrow 2 5 3 := by
    rw [show arrow 2 5 3 = arrow 2 4 (arrow 2 5 2) by rw [arrow], two,
      show arrow 2 4 4 = arrow 2 3 (arrow 2 4 3) by rw [arrow],
      show arrow 2 4 3 = arrow 2 3 (arrow 2 4 2) by rw [arrow], two]
    exact (binaryArrow_strict 3).monotone (by omega)
  have twelve : arrow 2 3 6 ≤ arrow 2 12 3 :=
    five.trans (binaryArrow_rank_mono 3 (by decide : 5 ≤ 12))
  have inflates : 12 ≤ arrow 2 12 3 :=
    ((by decide : 12 ≤ 65536).trans (pent_three ▸ (binaryArrow_strict 3).monotone (by decide))).trans
      twelve
  have iterate : arrow 2 12 3 ≤ (fun m => arrow 2 m 3)^[7] 12 :=
    (binaryArrow_rank_mono 3).monotone_iterate_of_le_map inflates (by decide : 1 ≤ 7)
  exact grahamDimension_two_le_lavrov.trans
    (lavrov_lt_pentation_six.le.trans (Nat.cast_le.mpr (twelve.trans iterate)))

end Googology
