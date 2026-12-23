import Googology.Notation.CounterRuns
import Googology.Notation.DiagonalScale
import Googology.Notation.ForestWord
import Googology.Notation.HalesJewettBound
import Googology.Notation.RootColor
import Googology.Notation.ShorterSubspace
import Googology.Notation.WordMaps
import Googology.Catalog.Ackermann
import Googology.Catalog.CubeRamsey
import Googology.Catalog.FriedmanBounds
import Googology.Catalog.Goodstein
import Googology.Catalog.Graham
import Googology.Catalog.WeakTree

/-!
# One scale for the functions

Tetration and pentation, the Ackermann diagonals, Graham's sequence and the Löb–Wainer levels form
one chain. Each of these edges joins neighbours in the order of growth and holds from the least
possible threshold on. Friedman's word and tuple problems, the tree functions and the Ramsey
numbers for words are attached to this chain. Their exact values are mostly unknown, so a docstring
there says whether the threshold is known to be the least one.
-/

namespace Googology

open DiagonalScale

/-- Two more steps pay for base three, and 2↑↑↑ takes far more than two. At three,
3↑↑3 = 7625597484987 is still above 2↑↑↑3 = 65536. -/
@[googol_edge] theorem tetr3_le_binaryPentation : Fn.LeFrom 4 tetr3 binaryPentation :=
  fun _ hn => Nat.cast_le.mpr (tetration_le_binaryPentation hn)

/-- The same three arrows with a larger base. -/
@[googol_edge] theorem binaryPentation_le_pent3 : Fn.LeFrom 0 binaryPentation pent3 :=
  fun n _ => Nat.cast_le.mpr (ArrowBases.arrow_base_mono le_rfl (by decide) 3 n)

/-- A(n, n) is 2 ↑ⁿ⁻² (n + 3) − 3, which has three arrows from n = 5 on. At four it has two, and
A(4, 4) = 2↑↑7 − 3 is below 3↑↑↑4. -/
@[googol_edge] theorem pent3_le_ackermann : Fn.LeFrom 5 pent3 ackermann :=
  fun _ hn => Nat.cast_le.mpr (pentation_le_ack hn)

/-- Level ω at n iterates the finite level n − 1, which is at least 2 ↑ⁿ⁻², and two iterations
already pass A(n, n). At one, A(1, 1) = 3 is above f_ω(1) = 2. -/
@[googol_edge] theorem ackermann_le_wainerOmega : Fn.LeFrom 2 ackermann wainerOmega :=
  fun _ hn => Nat.cast_le.mpr (ack_le_block hn)

/-- Level ω at n is at most half of 3 ↑ⁿ⁻¹ 2n, and n ↑ⁿ n is n ↑ⁿ⁻¹ of a much larger argument.
At two, f_ω(2) = 8 is above 2 ↑↑ 2 = 4. -/
@[googol_edge] theorem wainerOmega_le_ackermannNumber :
    Fn.LeFrom 3 wainerOmega ackermannNumber :=
  fun _ hn => Nat.cast_le.mpr (block_le_diagonal hn)

/-- Changing the base from n to three costs n steps of the right argument, so n ↑ⁿ n is at most
3 ↑ⁿ⁺¹ 3. Graham's sequence uses at least n + 3 arrows at n. -/
@[googol_edge] theorem ackermannNumber_le_grahamG : Fn.LeFrom 0 ackermannNumber grahamG :=
  fun n _ => Nat.cast_le.mpr (diagonal_le_grahamSeq n)

/-- Both sides iterate a diagonal n times. Graham's sequence starts at four and level ω + 1 at n,
so five is the first argument at which the second one has the lead, and it keeps the lead. At
n ≤ 4 the order is the opposite one, because f_ω(x) ≤ 3 ↑ˣ 3. -/
@[googol_edge] theorem grahamG_le_wainerOmegaSucc : Fn.LeFrom 5 grahamG wainerOmegaSucc :=
  fun n hn => Nat.cast_le.mpr (grahamSeq_lt_iterate_block hn n).le

/-- Level ω² at n is level ω·n at n, and higher levels give larger values. -/
@[googol_edge] theorem wainerOmegaSucc_le_omegaSquared :
    Fn.LeFrom 0 wainerOmegaSucc wainerOmegaSquared :=
  fun n _ => Nat.cast_le.mpr (rise_block_le_diagonal n)

/-! ## Friedman's word and tuple problems -/

/-- Count down in n + 3 coordinates. For each value of the first coordinate, a bad sequence in the
others can be repeated from a later start, which gives the arrow recursion with base two. The
sequence lasts for 2 ↑ⁿ⁺² 3 − 4 steps, and n ↑ⁿ n is smaller. With one coordinate less, the same
construction gives 2 ↑ⁿ 4 − 4, which is too short from n = 3 on. -/
@[googol_edge] theorem ackermannNumber_le_friedmanVector :
    Fn.LeAffine 0 1 3 ackermannNumber friedmanVector := by
  intro n _
  obtain ⟨m, hm, u, bound, bad⟩ := CounterRuns.exists_bad_tuples n
  have pos : 1 * n + 3 ≠ 0 := by omega
  rw [friedmanVector, ite_eq_right pos, Nat.one_mul]
  exact (Nat.cast_le.mpr hm).trans (le_supOf ⟨u, bound, bad⟩)

/-- Write a tuple as a word that has the letter j as often as coordinate j says. A subsequence has
no letter more often. -/
@[googol_edge] theorem friedmanVector_le_friedmanF : Fn.LeFrom 0 friedmanVector friedmanF := by
  intro k _
  rcases eq_or_ne k 0 with rfl | hk
  · rfl
  rw [friedmanVector, friedmanF, ite_eq_right hk, ite_eq_right hk]
  apply supOf_le
  rintro m ⟨u, bound, bad⟩
  exact le_supOf ⟨fun i => WordMaps.spell (u i),
    fun i => (WordMaps.length_spell _).trans_le ((bound i).trans (Nat.le_succ _)),
    fun i j hij h => bad i j hij (WordMaps.le_of_spell_sublist h)⟩

/-- Three letters are enough for words with two scales of counters. The words with s twos reach
level ω·(s + 1) of the hierarchy, and a fourth letter supplies the short words at the beginning.
The proof says nothing about three letters. -/
@[googol_edge] theorem wainerOmegaSquared_le_friedmanF :
    Fn.LeFrom 4 wainerOmegaSquared friedmanF := by
  intro k hk
  have pos : k ≠ 0 := by omega
  obtain ⟨m, hm, w, bound, bad⟩ := CounterRuns.exists_bad_words hk
  rw [friedmanF, ite_eq_right pos]
  exact (Nat.cast_le.mpr hm).trans (le_supOf ⟨w, bound, bad⟩)

/-- The m / 2 blocks of a word are a sequence for F. The m / 2 + 1 proper beginnings of the last
block, longest first, can follow them. -/
@[googol_edge] theorem friedmanN_le_friedmanF : Fn.LeFrom 0 friedmanN friedmanF := by
  intro k _
  apply supOf_le
  rintro m ⟨w, hw, bad⟩
  rcases eq_or_ne k 0 with rfl | hk
  · cases w with
    | nil => rw [← hw]; exact zero_le
    | cons a w => exact a.elim0
  rw [friedmanF, ite_eq_right hk]
  exact le_supOf (WordMaps.exists_words_of_blocks w hw bad)

/-- The word for m(k) is restricted only from position k on. With k letters, the positions before
k can get letters that make the earlier blocks harmless. Three is the least threshold if
m(2) = 31 and n(2) = 11, which the library lists as claims from Friedman's paper. -/
@[googol_edge] theorem friedmanM_le_friedmanN : Fn.LeFrom 3 friedmanM friedmanN := by
  intro k hk
  have pos : k ≠ 0 := by omega
  rw [friedmanM, ite_eq_right pos]
  apply supOf_le
  rintro m ⟨w, hw, bad⟩
  exact le_supOf (WordMaps.exists_word_of_late hk w hw bad)

/-! ## Trees -/

/-- A word on k letters becomes a path with two side paths for each letter. Letter j has side paths
of j + 1 and 2k - 1 - j vertices, so no letter fits into another one. Stars with many branches fill
the positions before the first word. From k = 8 on there are enough of them. Whether the comparison
already holds for a smaller k is not settled by this proof. -/
@[googol_edge] theorem friedmanF_le_weakTree : Fn.LeFrom 8 friedmanF weakTree := by
  intro k hk
  have pos : k ≠ 0 := by omega
  rw [friedmanF, ite_eq_right pos]
  apply supOf_le
  rintro m ⟨w, bound, bad⟩
  obtain ⟨l, hl, trees⟩ := ForestWord.exists_trees_of_words hk w bound bad
  exact (Nat.cast_le.mpr hl).trans (le_supOf trees)

/-- The weak tree problem lets tree i have i + n vertices, and TREE only i. With three or more
colours, paths with a coloured root fill enough positions to make up for that. TREE(2) = 3 is
proved. If tree(2) = 5, which the library lists as a claim, three is the least threshold. -/
@[googol_edge] theorem weakTree_le_tree : Fn.LeFrom 3 weakTree tree := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply supOf_le
  rintro m ⟨T, bound, bad⟩
  exact (Nat.cast_le.mpr (Nat.le_add_left m _)).trans
    (le_supOf (RootColor.admissible_of_weak T bound bad))

/-! ## Ramsey numbers for words and cubes -/

/-- Shelah's cube lemma, used three times, leaves a space on which every word has the color of the
word of zeros. The length is a tower of height below 2↑↑(2↑↑(3d + 2)), so it is below 2↑↑↑d once
3d + 2 is at most 2↑↑↑(d − 3), and that begins at six. Below six the proof says nothing. -/
@[googol_edge] theorem halesJewett_le_binaryPentation :
    Fn.LeFrom 6 halesJewett binaryPentation := by
  classical
  intro d hd
  exact Nat.cast_le.mpr ((Nat.find_min' (Cube.hj_exists d)
    fun color => HalesJewettBound.exists_mono d rfl color).trans
      (HalesJewettBound.size_size_size_le hd))

/-- A coloring of four-letter words colors the edges of a cube with one more dimension, and the
edges of a monochromatic subcube along one of its variables spell a tic-tac-toe space. This is
Theorem 1.2 of Lavrov, Lee and Mackey, https://arxiv.org/abs/1304.6910. -/
@[googol_edge] theorem ticTacToe_le_grahamDimension :
    Fn.LeAffine 0 1 1 ticTacToe grahamDimension := by
  classical
  intro d _
  rw [Nat.one_mul]
  by_cases h : ∃ n, Cube.Graham (d + 1) n
  · have dim : Cube.Graham (d + 1) (Nat.find h) := Nat.find_spec h
    rw [grahamDimension, firstWitness_eq dim fun _ => Nat.find_min h]
    generalize Nat.find h = n at dim
    obtain ⟨space, -⟩ := dim fun _ => true
    obtain ⟨m, rfl⟩ := ShorterSubspace.exists_succ space
    have tic : Cube.TTT d m := SignedWord.exists_mono_space_of_edges dim
    exact Nat.cast_le.mpr ((Nat.find_min' (Cube.ttt_exists d) tic).trans (Nat.le_succ m))
  · rw [show grahamDimension (d + 1) = ⊤ by simp [grahamDimension, firstWitness, h]]
    exact le_top

/-! ## Growth -/

/-- Forget the first letter of each word. The space keeps all but one of its variables, so one
dimension less needs at least one letter less. -/
@[googol_edge] theorem halesJewett_strictMono : StrictMono halesJewett := by
  classical
  refine strictMono_nat_of_lt_succ fun d => Nat.cast_lt.mpr ?_
  have dim := Nat.find_spec (Cube.hj_exists (d + 1))
  generalize Nat.find (Cube.hj_exists (d + 1)) = n at dim
  obtain ⟨space, -⟩ := dim fun _ => true
  obtain ⟨m, rfl⟩ := ShorterSubspace.exists_succ space
  refine Nat.lt_succ_of_le (Nat.find_min' _ fun color => ?_)
  obtain ⟨space, c, mono⟩ := dim fun w => color fun i => w i.succ
  obtain ⟨small, g, -, value⟩ := ShorterSubspace.exists_tail space
  exact ⟨small, c, fun x => (congrArg color (funext (value x))).trans (mono (g x))⟩

/-- Forgetting the first letter also keeps the reversed coordinates of a tic-tac-toe space. -/
@[googol_edge] theorem ticTacToe_strictMono : StrictMono ticTacToe := by
  classical
  refine strictMono_nat_of_lt_succ fun d => Nat.cast_lt.mpr ?_
  have dim := Nat.find_spec (Cube.ttt_exists (d + 1))
  generalize Nat.find (Cube.ttt_exists (d + 1)) = n at dim
  obtain ⟨space, -⟩ := dim fun _ => true
  obtain ⟨m, rfl⟩ := ShorterSubspace.exists_succ space
  refine Nat.lt_succ_of_le (Nat.find_min' _ fun color => ?_)
  obtain ⟨space, flip, c, mono⟩ := dim fun w => color fun i => w i.succ
  obtain ⟨small, g, -, value⟩ := ShorterSubspace.exists_tail space
  refine ⟨small, fun i => flip i.succ, c, fun x => ?_⟩
  rw [← mono (g x)]
  exact congrArg color (funext fun i => by simp only [Cube.signed, value])

/-- The base, the arrow count and the right argument all grow. -/
@[googol_edge] theorem ackermannNumber_strictMono : StrictMono ackermannNumber :=
  fun _ _ h => Nat.cast_lt.mpr (diagonal_strict h)

/-- Raising the number of iterations and the starting point both raise the value. -/
@[googol_edge] theorem wainerOmega_strictMono : StrictMono wainerOmega :=
  fun _ _ h => Nat.cast_lt.mpr ((inflating_block 1).strict h)

@[googol_edge] theorem wainerOmegaSucc_strictMono : StrictMono wainerOmegaSucc :=
  fun _ _ h => Nat.cast_lt.mpr (((inflating_block 1).rise 1).strict h)

@[googol_edge] theorem wainerOmegaSquared_strictMono : StrictMono wainerOmegaSquared :=
  fun _ _ h => Nat.cast_lt.mpr (block_diagonal_strict h)

/-- An additional letter leaves every old word available. -/
@[googol_edge] theorem friedmanN_monotone : Monotone friedmanN := by
  intro k l h
  apply supOf_le
  rintro m ⟨w, hw, bad⟩
  refine le_supOf ⟨w.map (Fin.castLE h), by simpa using hw, fun i j hi hij hj e => ?_⟩
  rw [← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take] at e
  exact bad i j hi hij hj (WordMaps.sublist_of_map_castLE h e)

/-- An additional coordinate can stay zero. -/
@[googol_edge] theorem friedmanVector_monotone : Monotone friedmanVector := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · exact zero_le
  rw [friedmanVector, friedmanVector, ite_eq_right hk, ite_eq_right (Nat.succ_ne_zero k)]
  apply supOf_le
  rintro m ⟨u, bound, bad⟩
  refine le_supOf ⟨fun i => Fin.cons 0 (u i), fun i => ?_, fun i j hij h =>
    bad i j hij fun s => h s.succ⟩
  rw [Fin.sum_cons, Nat.zero_add]
  exact bound i

/-- An additional letter leaves every old sequence of words available. -/
@[googol_edge] theorem friedmanF_monotone : Monotone friedmanF := by
  intro k l h
  rcases eq_or_ne k 0 with rfl | hk
  · exact zero_le
  have hl : l ≠ 0 := by omega
  rw [friedmanF, friedmanF, ite_eq_right hk, ite_eq_right hl]
  apply supOf_le
  rintro m ⟨w, bound, bad⟩
  exact le_supOf ⟨fun i => (w i).map (Fin.castLE h), fun i => by simpa using bound i,
    fun i j hij e => bad i j hij (WordMaps.sublist_of_map_castLE h e)⟩

end Googology
