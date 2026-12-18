import Googology.Notation.GoucherOrder
import Googology.Notation.GoucherPrefix
import Googology.Notation.GoucherLength

/-!
# Goucher's iterated weak-tree bound

We adapt Goucher's two counts of blue branches. A short initial phase with
one extra green ancestor lets us start the five passes at a sufficient budget.
See Adam P. Goucher, Fast-growing functions revisited (2020), Theorem 1.
-/

namespace Googology.Goucher

private def Play (t n : ℕ) (T : Fin n → LabelledTree 3) : Prop :=
  (∀ i, (T i).size ≤ t + i.val) ∧ ∀ i j, i < j → ¬ (T i).Embeds (T j)

private theorem join {t m u n : ℕ} {T : Fin m → LabelledTree 3} {U : Fin n → LabelledTree 3}
    (p : Play t m T) (q : Play u n U) (budget : u ≤ t + m)
    (no : ∀ i j, ¬ (T i).Embeds (U j)) :
    Play t (m+n) (Fin.addCases T U) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using p.1 i
    | right i => simp; have := q.1 i; omega
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp
    · exact p.2 _ _
    · intro _; exact no _ _
    · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
    · exact q.2 _ _

private abbrev Tags := ℕ → ℕ → ℕ → Prop

private def Family (P : Tags) (T : LabelledTree 3) :=
  ∃ d a b X, P d a b ∧ 0 < a+b ∧ T = slot d a b X

private def Run (t L : ℕ) (P : Tags) :=
  ∃ n, L ≤ n ∧ ∃ T, Play t n T ∧ ∀ i, Family P (T i)

private theorem block (d a b x t : ℕ) (pos : 0 < a+b)
    (fit : d+1+2*a+b+x+1 ≤ t) :
    Run t (w x) (fun e c h => e=d ∧ c=a ∧ h=b) := by
  obtain ⟨T,cost,bad⟩ := witness x
  refine ⟨w x, le_rfl, fun i => slot d a b (T i), ⟨?_,?_⟩,
    fun i => ⟨d,a,b,T i,⟨rfl,rfl,rfl⟩,pos,rfl⟩⟩
  · intro i
    rw [slot_size]
    have := cost i
    omega
  · intro i j hij emb
    exact bad i j hij ((slot_order pos emb).2.2.2 rfl rfl rfl)

private theorem combine {P Q R : Tags} {t L u K : ℕ}
    (first : Run t L P) (next : Run u K Q) (time : u ≤ t+L)
    (sep : ∀ d a b e c h, P d a b → Q e c h → d ≤ e → a ≤ c → a+b ≤ c+h → False)
    (closed : ∀ d a b, P d a b ∨ Q d a b → R d a b) : Run t K R := by
  obtain ⟨m,hm,T,p,pt⟩ := first
  obtain ⟨n,hn,U,q,qu⟩ := next
  refine ⟨m+n,by omega, Fin.addCases T U, join p q (by omega) ?_, ?_⟩
  · intro i j emb
    obtain ⟨d,a,b,X,hp,pos,e1⟩ := pt i
    obtain ⟨e,c,h,Y,hq,_,e2⟩ := qu j
    rw [e1,e2] at emb
    obtain ⟨h1,h2,h3,_⟩ := slot_order pos emb
    exact sep _ _ _ _ _ _ hp hq h1 h2 h3
  · intro i
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨d,a,b,X,hp,pos,e⟩ := pt i
      simp only [Fin.addCases_left]
      exact ⟨d,a,b,X,closed _ _ _ (.inl hp),pos,e⟩
    | right j =>
      obtain ⟨d,a,b,X,hq,pos,e⟩ := qu j
      simp only [Fin.addCases_right]
      exact ⟨d,a,b,X,closed _ _ _ (.inr hq),pos,e⟩

private theorem pass (a m x t : ℕ) (hm : 0 < m) (fit : 1+2*a+m+x+1 ≤ t) :
    Run t (w^[m] x) (fun d c b => d=0 ∧ c=a ∧ b ≤ m) := by
  induction m generalizing x t with
  | zero => omega
  | succ m ih =>
    have p := block 0 a (m+1) x t (by omega) fit
    rw [Function.iterate_succ_apply]
    by_cases h : m=0
    · subst m
      obtain ⟨n,hn,T,play,all⟩ := p
      refine ⟨n,hn,T,play,fun i => ?_⟩
      obtain ⟨d,c,b,X,⟨hd,hc,hb⟩,pos,e⟩ := all i
      exact ⟨d,c,b,X,⟨hd,hc,hb.le⟩,pos,e⟩
    exact combine p (ih (w x) (t+w x) (by omega) (by omega)) le_rfl
      (by intros; omega) (by intros; omega)

private def cap (d a b : ℕ) : Tags :=
  fun e c h => e < d ∨ (e=d ∧ (c < a ∨ (c=a ∧ h ≤ b)))

private theorem passes (k m t : ℕ) (pos : 0 < m) (fit : 1+2*k+m+8 ≤ t) :
    Run t (f^[k+1] m) (cap 0 k m) := by
  induction k generalizing m t with
  | zero =>
    obtain ⟨n,hn,T,p,all⟩ := pass 0 m 7 t pos (by omega)
    refine ⟨n,hn,T,p,fun i => ?_⟩
    obtain ⟨d,c,b,X,⟨hd,hc,hb⟩,bp,e⟩ := all i
    exact ⟨d,c,b,X,Or.inr ⟨hd,Or.inr ⟨hc,hb⟩⟩,bp,e⟩
  | succ k ih =>
    have positive (j : ℕ) : 0 < f j := by
      cases j with
      | zero => exact Nat.succ_pos _
      | succ j =>
        unfold f
        rw [Function.iterate_succ_apply']
        exact Nat.zero_lt_of_lt (grow _)
    rw [Function.iterate_succ_apply]
    exact combine (pass (k+1) m 7 t pos (by omega))
      (ih (f m) (t+f m) (positive m) (by omega)) le_rfl
      (by unfold cap; intros; omega) (by unfold cap; intros; omega)

private theorem prepend (d a b x t : ℕ) {u K e c h : ℕ}
    (later : Run u K (cap e c h)) (pos : 0 < a+b) (fit : d+1+2*a+b+x+1 ≤ t)
    (time : u ≤ t+x+1) (lt : e<d ∨ e=d ∧ (c<a ∨ c=a ∧ h<b)) :
    Run t K (cap d a b) :=
  combine (block d a b x t pos fit) later (by have := grow x; omega)
    (by unfold cap; intros; omega) (by unfold cap; intros; omega)

-- Each row uses at least x+1 turns. The extra ancestor separates the first
-- four blocks from the last two, which have more long blue branches.
private theorem setup : Run 5 (f^[5] 8) (cap 1 1 0) := by
  have a := passes 4 8 25 (by decide) (by decide)
  have b := prepend 0 5 0 3 22 a (by decide) (by decide) (by decide) (by decide)
  have c := prepend 0 5 1 4 17 b (by decide) (by decide) (by decide) (by decide)
  have d := prepend 1 0 1 6 10 c (by decide) (by decide) (by decide) (by decide)
  have e := prepend 1 0 2 2 7 d (by decide) (by decide) (by decide) (by decide)
  have g := prepend 1 0 3 0 6 e (by decide) (by decide) (by decide) (by decide)
  exact prepend 1 1 0 0 5 g (by decide) (by decide) (by decide) (by decide)

theorem length_bound : goucherTreeBound < tree 3 := by
  obtain ⟨T,cost,bad,avoid⟩ := Goucher.prefix
  obtain ⟨n,hn,U,play,all⟩ := setup
  have start : Play 1 4 T := ⟨fun i => by have := cost i; omega,bad⟩
  have total := join start play (by decide) (by
    intro i j
    obtain ⟨d,a,b,X,h,_,e⟩ := all j
    rw [e]
    exact avoid i _ _ _ _ (by unfold cap at h; omega))
  have legal : LabelledTree.Admissible 3 (4+n) :=
    ⟨_, fun i => by simpa [Nat.add_comm] using total.1 i, total.2⟩
  rw [goucher_eq]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show f^[5] 8 < 4+n by omega)) (le_supOf legal)

end Googology.Goucher

namespace Googology

@[googol_edge "Adam P. Goucher, Fast-growing functions revisited (2020), Theorem 1. https://cp4space.hatsya.com/2020/07/24/fast-growing-functions-revisited/"]
theorem goucherTreeBound_lt_tree_three : goucherTreeBound < tree 3 := Goucher.length_bound

end Googology
