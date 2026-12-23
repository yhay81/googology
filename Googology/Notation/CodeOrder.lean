import Googology.Notation.HereditaryRank
import Googology.Notation.Kruskal

/-!
# Every unlabelled tree has a code

`HereditaryRank` builds trees from codes, where the code `cons a b` has one more branch a at the
root of b. Here is the way back. Every tree with a single label has a code with the same size, whose
vertices are the vertices of the tree, with the same meets. So embeddings of trees are maps between
codes, and those can be put together branch by branch.
-/

namespace Googology.CodeOrder

open Code

/-- There is an injection of the vertices that preserves meets. -/
def Fits (s t : Code) : Prop := ∃ f, IsHom s t f

/-- There is such an injection that takes the root to the root. -/
def Rooted (s t : Code) : Prop := ∃ f, IsHom s t f ∧ f s.root = t.root

variable {s t u a a' b b' c : Code}

theorem Rooted.fits (h : Rooted s t) : Fits s t := h.imp fun _ => And.left

theorem Rooted.refl (t : Code) : Rooted t t := ⟨id, ⟨Function.injective_id, fun _ _ => rfl⟩, rfl⟩

theorem Fits.refl (t : Code) : Fits t t := (Rooted.refl t).fits

theorem Fits.trans (h : Fits s t) (h' : Fits t u) : Fits s u := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g ∘ f, hg.comp hf⟩

theorem Rooted.trans (h : Rooted s t) (h' : Rooted t u) : Rooted s u := by
  obtain ⟨f, hf, rf⟩ := h
  obtain ⟨g, hg, rg⟩ := h'
  exact ⟨g ∘ f, hg.comp hf, (congrArg g rf).trans rg⟩

theorem Rooted.leaf : ∀ t, Rooted leaf t := fun t =>
  ⟨fun _ => t.root, ⟨fun _ _ _ => rfl, fun _ _ => (t.meet_self _).symm⟩, rfl⟩

theorem Fits.branch (h : Fits s a) (b : Code) : Fits s (cons a b) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨_, IsHom.comp (g := (Sum.inr : Vertex a → Vertex (cons a b)))
    ⟨Sum.inr_injective, fun _ _ => rfl⟩ hf⟩

theorem Rooted.skip (h : Rooted s b) (a : Code) : Rooted s (cons a b) := by
  obtain ⟨f, hf, r⟩ := h
  exact ⟨fun x => .inl (f x), ⟨Sum.inl_injective.comp hf.1,
    fun x y => congrArg Sum.inl (hf.2 x y)⟩, congrArg Sum.inl r⟩

theorem Fits.skip (h : Fits s b) (a : Code) : Fits s (cons a b) :=
  h.trans ((Rooted.refl b).skip a).fits

theorem Rooted.cons (h : Fits a a') (h' : Rooted b b') : Rooted (cons a b) (cons a' b') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg, r⟩ := h'
  refine ⟨Sum.map g f, ⟨hg.1.sumMap hf.1, ?_⟩, congrArg Sum.inl r⟩
  rintro (x | x) (y | y)
  · exact congrArg Sum.inl (hg.2 x y)
  · exact congrArg Sum.inl r
  · exact congrArg Sum.inl r
  · exact congrArg Sum.inr (hf.2 x y)

/-- Exchange the first two branches. -/
def swap (a b c : Code) :
    Vertex (Code.cons a (Code.cons b c)) → Vertex (Code.cons b (Code.cons a c))
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr x) => .inr x
  | .inr x => .inl (.inr x)

theorem Rooted.swap (a b c : Code) :
    Rooted (Code.cons a (Code.cons b c)) (Code.cons b (Code.cons a c)) := by
  refine ⟨CodeOrder.swap a b c, ⟨Function.LeftInverse.injective (g := CodeOrder.swap b a c) ?_, ?_⟩,
    rfl⟩
  · rintro ((x | x) | x) <;> rfl
  · rintro ((x | x) | x) ((y | y) | y) <;> rfl

/-! ## The code of a tree -/

open Kruskal in
/-- The branches at v that belong to a set C of children have a code. -/
theorem exists_code_of_children {T : LabelledTree 1} (v : Kruskal.Vertex T) :
    ∀ C : Finset (Kruskal.Vertex T), (∀ c ∈ C, v ⋖ c) →
      ∃ (t : Code) (g : Code.Vertex t → Kruskal.Vertex T), Function.Injective g ∧
        (∀ x y, g (t.meet x y) = g x ⊓ g y) ∧ g t.root = v ∧
        ∀ x, (∃ y, g y = x) ↔ x = v ∨ ∃ c ∈ C, c ≤ x := by
  classical
  induction v using (wellFounded_gt (α := Kruskal.Vertex T)).induction with
  | _ v ih =>
  intro C
  induction C using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨leaf, fun _ => v, fun _ _ _ => rfl, fun _ _ => (inf_idem v).symm, rfl,
      fun x => ⟨fun ⟨_, h⟩ => .inl h.symm, fun h => ⟨(), by simpa [eq_comm] using h⟩⟩⟩
  | insert c C hc ihC =>
    intro child
    obtain ⟨t, g, inj, meets, root, range⟩ := ihC fun d hd => child d (Finset.mem_insert_of_mem hd)
    have hvc := child c (Finset.mem_insert_self c C)
    obtain ⟨t', g', inj', meets', root', range'⟩ := ih c hvc.lt
      (Set.toFinite {d | c ⋖ d}).toFinset fun d hd => by simpa using hd
    have above (x) : (∃ y, g' y = x) ↔ c ≤ x := by
      rw [range']
      constructor
      · rintro (rfl | ⟨d, hd, h⟩)
        · exact le_rfl
        · exact (show c ⋖ d by simpa using hd).le.trans h
      · intro h
        exact h.eq_or_lt.imp Eq.symm fun h => by
          obtain ⟨d, hd, h⟩ := exists_covBy_le_of_lt h
          exact ⟨d, by simpa using hd, h⟩
    have apart (x y) : g x ⊓ g' y = v := by
      have hy := (above _).mp ⟨y, rfl⟩
      rcases (range _).mp ⟨x, rfl⟩ with h | ⟨d, hd, h⟩
      · rw [h]
        exact inf_eq_left.mpr (hvc.le.trans hy)
      · exact inf_eq_of_children_ne (child d (Finset.mem_insert_of_mem hd)) hvc h hy
          (ne_of_mem_of_not_mem hd hc)
    refine ⟨cons t' t, Sum.elim g g', ?_, ?_, root, fun x => ?_⟩
    · refine inj.sumElim inj' fun x y h => ?_
      have hy := (above _).mp ⟨y, rfl⟩
      have := apart x y
      rw [h, inf_idem] at this
      exact hvc.lt.not_ge (this ▸ hy)
    · rintro (x | x) (y | y)
      · exact meets x y
      · exact root.trans (apart x y).symm
      · exact root.trans ((inf_comm _ _).trans (apart y x)).symm
      · exact meets' x y
    · constructor
      · rintro ⟨y | y, rfl⟩
        · exact ((range _).mp ⟨y, rfl⟩).imp_right fun ⟨d, hd, h⟩ =>
            ⟨d, Finset.mem_insert_of_mem hd, h⟩
        · exact .inr ⟨c, Finset.mem_insert_self c C, (above _).mp ⟨y, rfl⟩⟩
      · rintro (h | ⟨d, hd, h⟩)
        · obtain ⟨y, hy⟩ := (range x).mpr (.inl h)
          exact ⟨.inl y, hy⟩
        · rcases Finset.mem_insert.mp hd with rfl | hd
          · obtain ⟨y, hy⟩ := (above x).mpr h
            exact ⟨.inr y, hy⟩
          · obtain ⟨y, hy⟩ := (range x).mpr (.inr ⟨d, hd, h⟩)
            exact ⟨.inl y, hy⟩

/-- Every tree with one label has a code of the same size and with the same vertices. -/
theorem exists_code (T : LabelledTree 1) : ∃ (t : Code) (g : Code.Vertex t ≃ Fin T.size),
    ∀ x y, g (t.meet x y) = T.ancestry.inf (g x) (g y) := by
  classical
  obtain ⟨v, hv⟩ := (Set.toFinite (Set.univ : Set (Kruskal.Vertex T))).bddBelow
  obtain ⟨t, g, inj, meets, -, range⟩ := exists_code_of_children v
    (Set.toFinite {c | v ⋖ c}).toFinset fun c hc => by simpa using hc
  refine ⟨t, Equiv.ofBijective g ⟨inj, fun x => (range x).mpr ?_⟩, meets⟩
  exact (show v ≤ x from hv (Set.mem_univ x)).eq_or_lt.imp Eq.symm fun h => by
    obtain ⟨c, hc, h⟩ := exists_covBy_le_of_lt h
    exact ⟨c, by simpa using hc, h⟩

/-- So a sequence of trees without an embedding is a sequence of codes that do not fit. -/
theorem exists_codes {ι : Type*} (T : ι → LabelledTree 1) : ∃ t : ι → Code,
    (∀ i, (t i).size = (T i).size) ∧ ∀ i j, Fits (t i) (t j) → (T i).Embeds (T j) := by
  choose t g hg using fun i => exists_code (T i)
  refine ⟨t, fun i => ?_, fun i j ⟨f, inj, meets⟩ => ?_⟩
  · simpa using Fintype.card_congr ((t i).vertexEquiv.symm.trans (g i))
  · refine ⟨⟨fun x => g j (f ((g i).symm x)), fun x y h => ?_⟩, fun _ => Subsingleton.elim ..,
      fun x y => ?_⟩
    · exact (g i).symm.injective (inj ((g j).injective h))
    · change g j (f ((g i).symm (T i |>.ancestry.inf x y))) = _
      have : (g i).symm (T i |>.ancestry.inf x y) =
          (t i).meet ((g i).symm x) ((g i).symm y) := by
        rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [this, meets, hg]
      rfl

end Googology.CodeOrder
