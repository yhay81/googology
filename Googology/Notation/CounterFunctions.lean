import Googology.Notation.OracleProgram
import Mathlib.Computability.Primrec.List

/-!
# Counter programs for primitive recursive functions

A program for a function reads its arguments from some registers and adds the value to another
register. It may use all registers from some number b on, provided that they hold zeros, and it
leaves zeros there. All other registers keep their values. This makes it easy to combine programs.
-/

namespace Googology.CounterFunctions

open OracleBeaver OracleProgram

variable {oracle : Oracle} {r r' r'' : ℕ → ℕ}

/-- The program c changes the registers from r to r', whatever the question is, and keeps the
question. -/
def Does (oracle : Oracle) (c : Cmd) (r r' : ℕ → ℕ) : Prop :=
  ∀ x, ∃ t, Exec oracle c t (r, x) (r', x)

theorem Does.seq {c d : Cmd} (h : Does oracle c r r') (h' : Does oracle d r' r'') :
    Does oracle (.seq c d) r r'' := fun x => by
  obtain ⟨t, h⟩ := h x
  obtain ⟨u, h'⟩ := h' x
  exact ⟨_, .seq h h'⟩

theorem Does.of_eq {c : Cmd} {s s' : ℕ → ℕ} (h : Does oracle c s s') (e : r = s) (e' : r' = s') :
    Does oracle c r r' := e ▸ e' ▸ h

theorem does_skip : Does oracle .skip r r := fun x => ⟨0, .skip (r, x)⟩

theorem does_inc (j : ℕ) : Does oracle (.inc j) r (Function.update r j (r j + 1)) :=
  fun x => ⟨1, .inc j r x⟩

/-- A loop runs through the stores S n, …, S 0 if S k is the store when register j is k. -/
theorem does_loop {j : ℕ} {c : Cmd} (S : ℕ → ℕ → ℕ) (n : ℕ) (hj : ∀ k ≤ n, S k j = k)
    (body : ∀ k < n, Does oracle c (Function.update (S (k + 1)) j k) (S k)) :
    Does oracle (.loop j c) (S n) (S 0) := fun x => by
  induction n with
  | zero => exact ⟨0, .done (hj 0 le_rfl)⟩
  | succ n ih =>
    obtain ⟨t, h⟩ := body n n.lt_succ_self x
    obtain ⟨u, h'⟩ := ih (fun k hk => hj k (by omega)) fun k hk => body k (by omega)
    exact ⟨_, .loop (hj _ le_rfl) h h'⟩

/-- Set a register to zero. -/
def clear (j : ℕ) : Cmd := .loop j .skip

theorem does_clear (j : ℕ) : Does oracle (clear j) r (Function.update r j 0) := by
  refine (does_loop (fun k => Function.update r j k) (r j) (by simp) fun k _ => ?_).of_eq
    (by simp) rfl
  exact does_skip.of_eq (by simp) rfl

/-- Add register i to register o. Register b is zero before and after. -/
def add (i o b : ℕ) : Cmd := .seq (.loop i (.inc b)) (.loop b (.seq (.inc i) (.inc o)))

theorem does_add {i o b : ℕ} (hio : i ≠ o) (hib : i ≠ b) (hob : o ≠ b) (hb : r b = 0) :
    Does oracle (add i o b) r (Function.update r o (r o + r i)) := by
  have first := does_loop (oracle := oracle) (j := i) (c := .inc b)
    (fun k => Function.update (Function.update r b (r i - k)) i k) (r i) (by simp) fun k hk =>
      (does_inc b).of_eq rfl (by grind)
  have second := does_loop (oracle := oracle) (j := b) (c := .seq (.inc i) (.inc o))
    (fun k => Function.update (Function.update (Function.update r i (r i - k)) o (r o + (r i - k))) b k)
    (r i) (by simp) fun k hk => ((does_inc i).seq (does_inc o)).of_eq rfl (by grind)
  exact (first.of_eq (by grind) rfl).seq (second.of_eq (by grind) (by grind))

/-- Set the n registers from b on to zero. -/
def clearFrom (b : ℕ) : ℕ → Cmd
  | 0 => .skip
  | n + 1 => .seq (clearFrom b n) (clear (b + n))

theorem does_clearFrom (b n : ℕ) :
    Does oracle (clearFrom b n) r (fun z => if b ≤ z ∧ z < b + n then 0 else r z) := by
  induction n with
  | zero => exact does_skip.of_eq rfl (by grind)
  | succ n ih => exact (ih.seq (does_clear _)).of_eq rfl (by grind)

/-! ### Primitive recursive functions -/

/-- For all argument registers x, every other register o and every b above them, some program adds
f(x) to register o and uses the registers from b on. -/
def Programmed {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (x : Fin n → ℕ) (o b : ℕ), (∀ i, x i < b) → o < b → (∀ i, x i ≠ o) →
    ∃ c : Cmd, ∀ (oracle : Oracle) (r : ℕ → ℕ), (∀ z ≥ b, r z = 0) →
      Does oracle c r (Function.update r o (r o + f (.ofFn (r ∘ x))))

theorem programmed_get {n : ℕ} (i : Fin n) : Programmed fun v => v.get i := by
  intro x o b hx ho hxo
  exact ⟨add (x i) o b, fun oracle r hr =>
    (does_add (hxo i) (hx i).ne ho.ne (hr b le_rfl)).of_eq rfl (by simp)⟩

/-- Compute the inner values in fresh registers, then the outer value, and clean up. -/
theorem programmed_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    (hf : Programmed f) (hg : ∀ i, Programmed (g i)) :
    Programmed fun v => f (.ofFn fun i => g i v) := by
  intro x o b hx ho hxo
  let W (r : ℕ → ℕ) (k z : ℕ) : ℕ :=
    if h : b ≤ z ∧ z < b + k ∧ z < b + n then g ⟨z - b, by omega⟩ (.ofFn (r ∘ x)) else r z
  have below (r : ℕ → ℕ) (k : ℕ) {z : ℕ} (hz : z < b) : W r k z = r z := dite_eq_right (by omega)
  have args (r : ℕ → ℕ) (k : ℕ) : W r k ∘ x = r ∘ x := funext fun i => below r k (hx i)
  have inner (k : ℕ) (hk : k ≤ n) : ∃ c, ∀ (oracle : Oracle) (r : ℕ → ℕ), (∀ z ≥ b, r z = 0) →
      Does oracle c r (W r k) := by
    induction k with
    | zero =>
      exact ⟨.skip, fun oracle r _ =>
        does_skip.of_eq rfl (funext fun z => dite_eq_right (by omega))⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      obtain ⟨d, hd⟩ := hg ⟨k, hk⟩ x (b + k) (b + n) (fun i => by have := hx i; omega) (by omega)
        (fun i => by have := hx i; omega)
      refine ⟨.seq c d, fun oracle r hr => (hc oracle r hr).seq ((hd oracle _ fun z hz => ?_).of_eq rfl ?_)⟩
      · rw [show W r k z = r z from dite_eq_right (by omega)]; exact hr z (by omega)
      · rw [args]
        funext z
        by_cases hz : z = b + k
        · subst hz
          have : W r k (b + k) = 0 := (dite_eq_right (by omega)).trans (hr _ (by omega))
          have new : W r (k + 1) (b + k) = g ⟨b + k - b, by omega⟩ (.ofFn (r ∘ x)) :=
            dite_eq_left (by omega)
          rw [Function.update_self, this, Nat.zero_add, new]
          simp
        · rw [Function.update_of_ne hz]
          have : (b ≤ z ∧ z < b + (k + 1) ∧ z < b + n) ↔ (b ≤ z ∧ z < b + k ∧ z < b + n) := by omega
          simp only [W, this]
  obtain ⟨c, hc⟩ := inner n le_rfl
  obtain ⟨d, hd⟩ := hf (fun i => b + i) o (b + n) (fun i => by omega) (by omega) (fun i => by omega)
  refine ⟨.seq c (.seq d (clearFrom b n)), fun oracle r hr => (hc oracle r hr).seq <|
    (hd oracle _ fun z hz => ?_).seq <| (does_clearFrom b n).of_eq rfl ?_⟩
  · rw [show W r n z = r z from dite_eq_right (by omega)]; exact hr z (by omega)
  · have values : W r n ∘ (fun i : Fin n => b + i) = fun i => g i (.ofFn (r ∘ x)) := by
      funext i; simp [W]
    rw [values, below r n ho]
    funext z
    by_cases hz : b ≤ z ∧ z < b + n
    · rw [ite_eq_left hz, Function.update_of_ne (by omega), hr z hz.1]
    · rw [ite_eq_right hz]
      have : W r n z = r z := dite_eq_right (by omega)
      simp only [Function.update_apply, this]

/-- Primitive recursion is a loop. Register b counts up, register b + 1 holds the value so far,
b + 2 receives the next value and b + 3 counts down. -/
theorem programmed_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Programmed f) (hg : Programmed g) : Programmed fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  intro x o b hx ho hxo
  obtain ⟨c, hc⟩ := hf (fun i => x i.succ) (b + 1) (b + 4)
    (fun i => by have := hx i.succ; omega) (by omega) (fun i => by have := hx i.succ; omega)
  obtain ⟨d, hd⟩ := hg (Fin.cons b (Fin.cons (b + 1) fun i => x i.succ)) (b + 2) (b + 4)
    (Fin.cases (by simp) (Fin.cases (by simp) fun i => by have := hx i.succ; simp; omega)) (by omega)
    (Fin.cases (by simp) (Fin.cases (by simp) fun i => by have := hx i.succ; simp; omega))
  refine ⟨.seq (add (x 0) (b + 3) (b + 4)) <| .seq c <|
    .seq (.loop (b + 3) <| .seq d <| .seq (clear (b + 1)) <| .seq (add (b + 2) (b + 1) (b + 4)) <|
      .seq (clear (b + 2)) (.inc b)) <|
    .seq (add (b + 1) o (b + 4)) (clearFrom b 2), fun oracle r hr => ?_⟩
  let rest : List.Vector ℕ n := .ofFn fun i => r (x i.succ)
  obtain ⟨value, start, next, result⟩ : ∃ value : ℕ → ℕ, value 0 = f rest ∧
      (∀ y, value (y + 1) = g (y ::ᵥ value y ::ᵥ rest)) ∧ value (r (x 0)) =
        (r (x 0)).rec (f rest) fun y IH => g (y ::ᵥ IH ::ᵥ rest) :=
    ⟨fun y => y.rec (f rest) fun y IH => g (y ::ᵥ IH ::ᵥ rest), rfl, fun _ => rfl, rfl⟩
  refine Does.of_eq (s' := Function.update r o (r o + value (r (x 0)))) ?_ rfl (by rw [result]; rfl)
  obtain ⟨N, hN⟩ : ∃ N, r (x 0) = N := ⟨_, rfl⟩
  rw [hN]
  -- The registers with given values in the first four fresh ones.
  let S (p q s t z : ℕ) : ℕ :=
    if z = b then p else if z = b + 1 then q else if z = b + 2 then s else if z = b + 3 then t else r z
  have high {p q s t z : ℕ} (hz : z ≥ b + 4) : S p q s t z = 0 := by have := hr z; grind
  have tail (p q s t : ℕ) (i : Fin n) : S p q s t (x i.succ) = r (x i.succ) := by
    have := hx i.succ; grind
  have round (k : ℕ) (hk : k < N) : Does oracle
      (.seq d <| .seq (clear (b + 1)) <| .seq (add (b + 2) (b + 1) (b + 4)) <|
        .seq (clear (b + 2)) (.inc b))
      (Function.update (S (N - (k + 1)) (value (N - (k + 1))) 0 (k + 1)) (b + 3) k)
      (S (N - k) (value (N - k)) 0 k) := by
    obtain ⟨y, hy, hy'⟩ : ∃ y, N - (k + 1) = y ∧ N - k = y + 1 := ⟨_, rfl, by omega⟩
    rw [hy, hy', next]
    generalize hv : g (y ::ᵥ value y ::ᵥ rest) = v
    have args : List.Vector.ofFn (S y (value y) 0 k ∘
        Fin.cons b (Fin.cons (b + 1) fun i => x i.succ)) = y ::ᵥ value y ::ᵥ rest := by
      simp only [List.Vector.ofFn, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, tail]
      simp [S, rest]
    have step := hd oracle (S y (value y) 0 k) fun z hz => high hz
    rw [args, hv] at step
    refine (step.of_eq (r' := S y (value y) v k) (by grind) (by grind)).seq <|
      ((does_clear _).of_eq (r' := S y 0 v k) rfl (by grind)).seq <|
      ((does_add (by omega) (by omega) (by omega) (high le_rfl)).of_eq (r' := S y v v k) rfl
        (by grind)).seq <|
      ((does_clear _).of_eq (r' := S y v 0 k) rfl (by grind)).seq <|
      (does_inc _).of_eq rfl (by grind)
  have args : List.Vector.ofFn (S 0 0 0 N ∘ fun i => x i.succ) = rest :=
    congrArg _ (funext fun i => tail 0 0 0 N i)
  have first := hc oracle (S 0 0 0 N) fun z hz => high hz
  rw [args, ← start] at first
  have := hx 0
  have setup : Does oracle (add (x 0) (b + 3) (b + 4)) r (S 0 0 0 N) := by
    refine (does_add (by omega) (by omega) (by omega) (hr _ (by omega))).of_eq rfl
      (funext fun z => ?_)
    have := hr z
    simp only [S, Function.update_apply, hN]
    split_ifs <;> grind
  have finish : Does oracle (.seq (add (b + 1) o (b + 4)) (clearFrom b 2)) (S N (value N) 0 0)
      (Function.update r o (r o + value N)) := by
    refine ((does_add (by omega) (by omega) (by omega) (high le_rfl)).seq
      (does_clearFrom b 2)).of_eq rfl (funext fun z => ?_)
    have := hr z
    simp only [S, Function.update_apply]
    split_ifs <;> omega
  refine setup.seq <| (first.of_eq (r' := S (N - N) (value (N - N)) 0 N) rfl (by grind)).seq <|
    (does_loop (fun k => S (N - k) (value (N - k)) 0 k) N (by grind) round).seq finish

/-- Every primitive recursive function has programs. -/
theorem programmed_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Programmed f := by
  induction hf with
  | zero => exact fun x o b _ _ _ => ⟨.skip, fun oracle r _ => does_skip.of_eq rfl (by simp)⟩
  | succ =>
    intro x o b hx ho hxo
    obtain ⟨c, hc⟩ := programmed_get (0 : Fin 1) x o b hx ho hxo
    exact ⟨.seq c (.inc o), fun oracle r hr => ((hc oracle r hr).seq (does_inc o)).of_eq rfl
      (by simp [Nat.add_assoc])⟩
  | get i => exact programmed_get i
  | comp g _ _ hf hg => exact programmed_comp hf hg
  | prec _ _ hf hg => exact programmed_prec hf hg

end Googology.CounterFunctions
