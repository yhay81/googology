import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Halting times survive Mathlib's compilation to Turing machines

Mathlib translates every partial recursive function, step by step, into a Turing machine with one
two-symbol tape. Each translation is a simulation in which one step of the source costs at least one
step of the target. So a source program that halts after k steps becomes a machine that halts after
at least k steps, and a lower bound on running time never requires a look at the final tape.

To turn a large value into a long run, a program for f is followed by a loop that counts the value
down to zero.
-/

namespace Googology.HaltingTime

open Turing StateTransition Relation

variable {σ σ₁ σ₂ : Type*}

/-- Starting from a, the machine takes exactly k steps and then stops. -/
def HaltsIn (f : σ → Option σ) : ℕ → σ → Prop
  | 0, a => f a = none
  | k + 1, a => ∃ b, f a = some b ∧ HaltsIn f k b

/-- Starting from a, the machine stops after k or more steps. -/
def HaltsAfter (f : σ → Option σ) (k : ℕ) (a : σ) : Prop := ∃ j ≥ k, HaltsIn f j a

theorem HaltsAfter.step {f : σ → Option σ} {k : ℕ} {a b : σ} (h : f a = some b) :
    HaltsAfter f k b → HaltsAfter f (k + 1) a :=
  fun ⟨j, hj, hb⟩ => ⟨j + 1, by omega, b, h, hb⟩

theorem HaltsAfter.mono {f : σ → Option σ} {k l : ℕ} {a : σ} (h : k ≤ l) :
    HaltsAfter f l a → HaltsAfter f k a :=
  fun ⟨j, hj, ha⟩ => ⟨j, h.trans hj, ha⟩

theorem HaltsAfter.of_reaches {f : σ → Option σ} {k : ℕ} {a b : σ} (h : Reaches f a b)
    (hb : HaltsAfter f k b) : HaltsAfter f k a := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hb
  | head h _ ih => exact (ih.step h).mono k.le_succ

theorem HaltsAfter.of_reaches₁ {f : σ → Option σ} {k : ℕ} {a b : σ} (h : Reaches₁ f a b)
    (hb : HaltsAfter f k b) : HaltsAfter f (k + 1) a := by
  obtain ⟨c, hac, hcb⟩ := TransGen.head'_iff.mp h
  exact (hb.of_reaches hcb).step hac

/-- A step-by-step simulation takes at least as long as the machine it simulates. -/
theorem HaltsAfter.simulate {f₁ : σ₁ → Option σ₁} {f₂ : σ₂ → Option σ₂} {tr : σ₁ → σ₂ → Prop}
    (H : Respects f₁ f₂ tr) {k : ℕ} {a₁ : σ₁} {a₂ : σ₂} (ha : tr a₁ a₂) :
    HaltsAfter f₁ k a₁ → HaltsAfter f₂ k a₂ := by
  rintro ⟨j, hj, h⟩
  refine HaltsAfter.mono hj ?_
  clear hj
  induction j generalizing a₁ a₂ with
  | zero =>
    have := H ha
    rw [show f₁ a₁ = none from h] at this
    exact ⟨0, le_rfl, this⟩
  | succ j ih =>
    obtain ⟨b₁, hab, hb⟩ := h
    have := H ha
    rw [hab] at this
    obtain ⟨b₂, hb₂, h₂⟩ := this
    exact (ih hb₂ hb).of_reaches₁ h₂

/-! ### A program that runs for as long as its value -/

section Program

open ToPartrec

/-- Send m + 1 to the pair m + 1, m, and 0 to 0. Repeating this counts down to zero. -/
def countdownBody : Code := .case .zero' (.cons .succ (.comp .tail .zero'))

theorem countdown_haltsAfter (m : ℕ) :
    HaltsAfter ToPartrec.step m (stepNormal countdownBody (.fix countdownBody .halt) [m]) := by
  induction m with
  | zero => exact ⟨1, by omega, _, rfl, rfl⟩
  | succ m ih =>
    let k : Cont := .fix countdownBody .halt
    have h₁ : HaltsAfter ToPartrec.step (m + 1) (.ret (.cons₂ [m + 1] k) [m]) := ih.step rfl
    have h₂ : HaltsAfter ToPartrec.step (m + 1 + 1) (.ret (.comp .tail (.cons₂ [m + 1] k)) [0, m]) :=
      h₁.step rfl
    have h₃ : HaltsAfter ToPartrec.step (m + 1 + 1 + 1) (stepNormal countdownBody k [m + 1]) :=
      h₂.step rfl
    exact h₃.mono (by omega)

/-- What a program does on its own, it also does when a continuation awaits its result. -/
theorem reaches_then {a b : ToPartrec.Cfg} (k : Cont) (h : Reaches ToPartrec.step a b) :
    Reaches ToPartrec.step (a.then k) (b.then k) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    cases b with
    | halt v => cases hbc
    | ret k' v =>
      cases hbc
      exact ih.tail (congrArg some stepRet_then)

/-- Follow a program with a loop that counts its value down. -/
theorem haltsAfter_of_eval {c : Code} {n m : ℕ} (h : c.eval [n] = pure [m]) :
    HaltsAfter ToPartrec.step m
      (stepNormal (.comp (.fix countdownBody) c) .halt [n]) := by
  have value : ToPartrec.Cfg.halt [m] ∈ eval ToPartrec.step (stepNormal c .halt [n]) := by
    rw [stepNormal_eval, h]
    exact ⟨trivial, rfl⟩
  have run := reaches_then (.comp (.fix countdownBody) .halt) (mem_eval.mp value).1
  rw [← stepNormal_then] at run
  exact (countdown_haltsAfter m).of_reaches run

end Program

/-! ### From programs to machines on a two-symbol tape -/

section Compile

open PartrecToTM2

instance : Fintype K' := ⟨{.main, .rev, .aux, .stack}, fun k => by cases k <;> decide⟩

/-- The tape alphabet of Mathlib's one-tape machine for programs. It holds four stacks. -/
abbrev Symbol : Type := TM2to1.Γ' K' fun _ => PartrecToTM2.Γ'

/-- The number n as the initial tape of that machine. -/
def input (n : ℕ) : List Symbol := TM2to1.trInit .main (trList [n])

theorem trTape_mk₁ {w : ℕ} {enc : Symbol → List.Vector Bool w}
    (enc0 : enc default = List.Vector.replicate w false) (l : List Symbol) :
    TM1to1.trTape enc0 (Tape.mk₁ l) = Tape.mk₁ (l.flatMap fun a => (enc a).toList) := by
  rw [Tape.mk₁, Tape.mk₂, TM1to1.trTape_mk', TM1to1.trTape', ListBlank.flatMap_mk,
    ListBlank.flatMap_mk]
  rfl

attribute [-instance] Λ'.instInhabited in
/-- Every program compiles to a finite two-symbol machine. If the program halts on [n] after at least
k steps, so does the machine. Only the initial tape depends on n. -/
theorem exists_tm0 {w : ℕ} {enc : Symbol → List.Vector Bool w} {dec : List.Vector Bool w → Symbol}
    (enc0 : enc default = List.Vector.replicate w false) (encdec : ∀ a, dec (enc a) = a)
    (c : ToPartrec.Code) :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Bool Λ) (S : Finset Λ), TM0.Supports M S ∧
      ∀ n k, HaltsAfter ToPartrec.step k (ToPartrec.stepNormal c .halt [n]) →
        HaltsAfter (TM0.step M) k (TM0.init ((input n).flatMap fun a => (enc a).toList)) := by
  let _ : Inhabited PartrecToTM2.Λ' := ⟨trNormal c .halt⟩
  let M₁ := TM2to1.tr (K := K') (Γ := fun _ => PartrecToTM2.Γ') (σ := Option PartrecToTM2.Γ')
    PartrecToTM2.tr
  let M₂ := TM1to1.tr enc dec M₁
  have s₀ := PartrecToTM2.tr_supports c .halt
  have s₁ := TM2to1.tr_supports _ s₀
  have s₂ := TM1to1.tr_supports enc dec M₁ s₁
  refine ⟨_, _, TM1to0.tr M₂, _, TM1to0.tr_supports M₂ s₂, fun n k h => ?_⟩
  obtain ⟨b, hb, reach⟩ := tr_init c [n]
  have h₂ := ((h.simulate PartrecToTM2.tr_respects hb).of_reaches reach.to_reflTransGen)
  have start : init c [n] = TM2.init K'.main (trList [n]) := by
    unfold init TM2.init
    congr 1
    funext k
    cases k <;> rfl
  rw [start] at h₂
  have h₃ := h₂.simulate (TM2to1.tr_respects (K := K') (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.tr)
    (TM2to1.trCfg_init K'.main (trList [n]))
  have h₄ := (h₃.simulate (TM1to1.tr_respects dec M₁ encdec (enc0 := enc0)) rfl).simulate
    (TM1to0.tr_respects M₂) rfl
  rwa [TM1.init, TM1to1.trCfg, trTape_mk₁] at h₄

end Compile

end Googology.HaltingTime
