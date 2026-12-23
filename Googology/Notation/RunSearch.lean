import Mathlib.Data.List.Basic

/-!
# Searching for the longest word without nested blocks, by runs

Friedman's m(k) asks for the longest word on two letters in which no block from `i` through `2i`
with `i ≥ k` is a subsequence of a later block from `j` through `2j`. `WordSearch` looks at every
such word letter by letter. This file has a search that needs fewer and shorter steps. It rests on
four ideas.

* The letters before position `k` lie in no block, so only the word from position `k` on matters.
* A block has few runs of equal letters, so a block is stored as the list of its run lengths.
  Matching a run then takes one comparison of numbers instead of one step per letter.
* When a block `P` is matched against the part `s` of the next block that is already known, some
  letters of `P` remain. If two or fewer remain, they tell which continuations of the word are
  nested. If more remain, `P` cannot be nested before that many letters have been added.
  The search lets `P` sleep until then.
* If the remaining letters begin with a change of letter, `P` sleeps at least until the word changes
  its letter.

Sleeping only skips tests. A skipped test can make the search longer, but it cannot make it wrong.
The proof therefore says nothing about when a block wakes up. It only shows that every continuation
that the search gives up contains a nested block.

The functions that do most of the work are written with recursors, because it is the kernel that
evaluates them.
-/

namespace Googology.RunSearch

/-! ### Words and blocks -/

/-- The block of `w` from position `i` through position `2i`, counted from one. -/
def block {α : Type} (w : List α) (i : ℕ) : List α := (w.drop (i - 1)).take (i + 1)

/-- No block of `w` that starts at `k` or later is a subsequence of a later block. -/
def Good {α : Type} (k : ℕ) (w : List α) : Prop :=
  ∀ i j : ℕ, k ≤ i → i < j → 2 * j ≤ w.length → ¬ (block w i).Sublist (block w j)

/-- Renaming the letters keeps a word good. -/
theorem Good.map {α β : Type} {k : ℕ} {w : List α} (h : Good k w) (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) : Good k (w.map f) := by
  intro i j hi hij hj hs
  refine h i j hi hij (by simpa using hj) ?_
  have := hs.map g
  simpa [block, ← List.map_drop, ← List.map_take, Function.comp_def, hgf] using this

/-! ### Run lengths -/

/-- The lengths of the runs of a word. The letters of the runs alternate. The first run may be
empty, so that every word can be read as starting with a given letter. -/
inductive Runs
  | nil
  | cons (n : ℕ) (t : Runs)

/-- The word with the given run lengths whose first run has the letter `c`. -/
def spell (c : Bool) : Runs → List Bool
  | .nil => []
  | .cons n t => List.replicate n c ++ spell (!c) t

/-- The letter that a run after the runs `t` would have, if the first run has the letter `c`. -/
def after (c : Bool) : Runs → Bool
  | .nil => c
  | .cons _ t => after (!c) t

/-- Put one more letter into the first run. -/
def bump : Runs → Runs
  | .nil => .cons 1 .nil
  | .cons n t => .cons (n + 1) t

/-- The run lengths of a word, when its first run is to have the letter `c`. -/
def runs : List Bool → Bool → Runs
  | [], _ => .nil
  | x :: l, c => bif x == c then bump (runs l c) else .cons 0 (bump (runs l (!c)))

theorem spell_bump (c : Bool) : ∀ t : Runs, spell c (bump t) = c :: spell c t
  | .nil => rfl
  | .cons n t => by simp [bump, spell, List.replicate_succ]

theorem spell_runs : ∀ (l : List Bool) (c : Bool), spell c (runs l c) = l
  | [], _ => rfl
  | x :: l, c => by
    rw [runs]
    cases x <;> cases c <;> simp [spell, spell_bump, spell_runs l]

/-- Add letters at the end: `f` says what becomes of the length of the last run. -/
noncomputable def extend (s : Runs) (f : ℕ → Runs) : Runs :=
  Runs.rec (motive := fun _ => Runs) .nil (fun n t ih =>
    Runs.rec (motive := fun _ => Runs) (f n) (fun _ _ _ => .cons n ih) t) s

theorem spell_extend {f : ℕ → Runs} {v : List Bool} : ∀ {s : Runs} {c : Bool}, s ≠ .nil →
    (∀ n, spell (!after c s) (f n) = List.replicate n (!after c s) ++ v) →
    spell c (extend s f) = spell c s ++ v
  | .nil, _, h, _ => absurd rfl h
  | .cons n .nil, c, _, hf => by
    change spell c (f n) = _
    simpa [after, spell] using hf n
  | .cons n (.cons m t), c, _, hf => by
    change List.replicate n c ++ spell (!c) (extend (.cons m t) f) = _
    rw [spell_extend (s := .cons m t) (by simp) hf, ← List.append_assoc]
    rfl

/-- Put an empty run in front, or remove one if the first run is empty already. -/
noncomputable def shift (t : Runs) : Runs :=
  Runs.rec (motive := fun _ => Runs) .nil (fun n u _ =>
    Bool.rec (motive := fun _ => Runs) (.cons 0 t) u (Nat.beq n 0)) t

theorem spell_shift (c : Bool) : ∀ t : Runs, spell c (shift t) = spell (!c) t
  | .nil => rfl
  | .cons 0 u => by simp [spell, shift]
  | .cons (n + 1) u => by
    change spell c (.cons 0 (.cons (n + 1) u)) = _
    simp [spell]

/-- Remove the first letter. -/
noncomputable def behead (s : Runs) : Runs :=
  Runs.rec (motive := fun _ => Runs) .nil (fun n t ih =>
    Bool.rec (motive := fun _ => Runs) (.cons (Nat.sub n 1) t) (shift ih) (Nat.beq n 0)) s

theorem spell_behead : ∀ (s : Runs) (c : Bool), spell c (behead s) = (spell c s).tail
  | .nil, _ => rfl
  | .cons 0 t, c => by
    change spell c (shift (behead t)) = _
    rw [spell_shift, spell_behead t]
    simp [spell]
  | .cons (n + 1) t, c => by
    change spell c (.cons n t) = _
    simp [spell, List.replicate_succ]

/-! ### Matching one block -/

/-- Four bits say which two letters after `s` complete a nested block. With `l` the letter that
differs from the last letter of `s`, bit 1 stands for `!l, !l`, bit 2 for `!l, l`, bit 4 for `l, !l`
and bit 8 for `l, l`. -/
def Marks (l : Bool) (Hit : List Bool → Prop) (m : ℕ) : Prop :=
  (Nat.land m 1 ≠ 0 → Hit [!l, !l]) ∧ (Nat.land m 2 ≠ 0 → Hit [!l, l]) ∧
    (Nat.land m 4 ≠ 0 → Hit [l, !l]) ∧ (Nat.land m 8 ≠ 0 → Hit [l, l])

/-- What to do with a block of which the runs `a, R` remain and `a` is not zero, so that the next
letter it needs is `l`. If it needs at most two letters, `hit` gets the continuations that contain
them. Otherwise it sleeps until the word changes its letter. -/
noncomputable def settleNew (n a : ℕ) (asleep hit : ℕ → Bool) (R : Runs) : Bool :=
  Runs.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (asleep (Nat.add n (Nat.sub a 2)))
      (hit (Bool.rec (motive := fun _ => ℕ) 8 14 (Nat.beq a 1))) (Nat.ble a 2))
    (fun b R _ => Runs.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (asleep (Nat.add n (Nat.sub (Nat.add a b) 2))) (hit 4)
        (Nat.beq (Nat.mul a b) 1))
      (fun d _ _ => asleep (Nat.add n (Nat.sub (Nat.add a (Nat.add b d)) 2))) R) R

/-- The same when the runs `R` remain and the next letter needed is `!l`, the last letter of the
word. Then the block stays awake while the run goes on. -/
noncomputable def settleOld (n : ℕ) (awake hit : ℕ → Bool) (R : Runs) : Bool :=
  Runs.rec (motive := fun _ => Bool) true (fun a R _ =>
    Runs.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (awake (Nat.add n (Nat.sub a 2)))
        (hit (Bool.rec (motive := fun _ => ℕ) 1 7 (Nat.beq a 1))) (Nat.ble a 2))
      (fun b R _ => Runs.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (awake (Nat.add n (Nat.sub (Nat.add a b) 2))) (hit 2)
          (Nat.beq (Nat.mul a b) 1))
        (fun d _ _ => awake (Nat.add n (Nat.sub (Nat.add a (Nat.add b d)) 2))) R) R) R

/-- Match the runs `P` against the runs `s`, each letter at its first possible place. If all of `P`
is used up, `s` contains the block, and nothing is left to check. -/
noncomputable def matchRuns (n : ℕ) (awake asleep hit : ℕ → Bool) (s : Runs) : Runs → Bool :=
  Runs.rec (motive := fun _ => Runs → Bool)
    (fun P => Runs.rec (motive := fun _ => Bool) true (fun a R _ =>
      Bool.rec (motive := fun _ => Bool) (settleNew n a asleep hit R) (settleOld n awake hit R)
        (Nat.beq a 0)) P)
    (fun t _ ih P => Runs.rec (motive := fun _ => Bool) true (fun p P' _ =>
      Bool.rec (motive := fun _ => Bool) (ih (.cons 0 (.cons (Nat.sub p t) P'))) (ih P')
        (Nat.ble p t)) P) s

/-! ### The search -/

/-- Blocks as run lengths. Each has a length `w` of the word, before which it need not be tested. -/
inductive Blocks
  | nil
  | cons (w : ℕ) (P : Runs) (t : Blocks)

/-- Go on with the marks `m`, unless all four continuations are nested. -/
noncomputable def unlessAll (go : ℕ → Bool) (m : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (go m) true (Nat.beq m 15)

/-- Test the blocks `F` against `s`. `m` collects the marks, `Z` collects the blocks that sleep
until the letter changes. `next` goes on when `F` is done, and `go` gets the marks, the blocks that
are awake, and `Z`. -/
noncomputable def scan (n : ℕ) (s : Runs)
    (next : ℕ → Blocks → (ℕ → Blocks → Blocks → Bool) → Bool) (F : Blocks) :
    ℕ → Blocks → (ℕ → Blocks → Blocks → Bool) → Bool :=
  Blocks.rec (motive := fun _ => ℕ → Blocks → (ℕ → Blocks → Blocks → Bool) → Bool) next
    (fun w P _ ih m Z go => Bool.rec (motive := fun _ => Bool)
      (ih m Z (fun m A => go m (.cons w P A)))
      (matchRuns n (fun w => ih m Z (fun m A => go m (.cons w P A)))
        (fun w => ih m (.cons w P Z) go)
        (fun m' => unlessAll (fun m => ih m Z (fun m A => go m (.cons n P A))) (Nat.lor m m')) s P)
      (Nat.ble w n)) F

/-- Check the continuation with the given bit by `r` if it is not marked in `m`, then check
`rest`. -/
noncomputable def child (m bit : ℕ) (r rest : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) rest (Bool.rec (motive := fun _ => Bool) false rest r)
    (Nat.beq (Nat.land m bit) 0)

/-- Every way to add letters to a word of length `n` runs into a nested pair of blocks before `fuel`
pairs of letters are added. Here `s` is the last half of the word, the blocks in `A` and `B` are
tested now, and those in `Z` when the letter changes. -/
noncomputable def closed (fuel : ℕ) : ℕ → Blocks → Blocks → Blocks → Runs → Bool :=
  Nat.rec (motive := fun _ => ℕ → Blocks → Blocks → Blocks → Runs → Bool) (fun _ _ _ _ _ => false)
    (fun _ ih n A B Z s =>
      scan n s (scan n s (fun m Z go => go m .nil Z) B) A 0 Z (fun m A Z =>
        child m 1 ((fun P => ih (Nat.add n 2) A (.cons n P .nil) Z (behead P))
          (extend s (fun t => .cons (Nat.add t 2) .nil)))
        ((fun new : Runs → Bool =>
          child m 2 (new (extend s (fun t => .cons (Nat.add t 1) (.cons 1 .nil))))
          (child m 4 (new (extend s (fun t => .cons t (.cons 1 (.cons 1 .nil)))))
          (child m 8 (new (extend s (fun t => .cons t (.cons 2 .nil)))) true)))
          (fun P => ih (Nat.add n 2) A (.cons n P Z) .nil (behead P))))) fuel

/-! ### The search finds every good word -/

theorem eq_one_of_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 :=
  ⟨Nat.dvd_one.mp ⟨b, h.symm⟩, Nat.dvd_one.mp ⟨a, by rw [Nat.mul_comm, h]⟩⟩

/-- What a check of one block has shown when it returns `true`: the block lies in the known part of
the word, or one of the functions that go on with the search has returned `true`. -/
def Outcome (l : Bool) (Hit : List Bool → Prop) (awake asleep hit : ℕ → Bool) : Prop :=
  (∀ v, Hit v) ∨ (∃ w, awake w = true) ∨ (∃ w, asleep w = true) ∨
    ∃ m, hit m = true ∧ Marks l Hit m

section
variable {n : ℕ} {awake asleep hit : ℕ → Bool} {l : Bool} {Hit : List Bool → Prop}

theorem settleNew_sound {a : ℕ} {R : Runs} (hH : ∀ v, (spell l (.cons a R)).Sublist v → Hit v)
    (h : settleNew n a asleep hit R = true) : Outcome l Hit awake asleep hit := by
  match a, R, hH, h with
  | 0, .nil, hH, h =>
    exact .inr (.inr (.inr ⟨8, h, absurd rfl, absurd rfl, absurd rfl,
      fun _ => hH _ (by simp [spell])⟩))
  | 1, .nil, hH, h =>
    exact .inr (.inr (.inr ⟨14, h, absurd rfl, fun _ => hH _ (by simp [spell]),
      fun _ => hH _ (by simp [spell]), fun _ => hH _ (by simp [spell])⟩))
  | 2, .nil, hH, h =>
    exact .inr (.inr (.inr ⟨8, h, absurd rfl, absurd rfl, absurd rfl,
      fun _ => hH _ (by simp [spell, List.replicate_succ])⟩))
  | a + 3, .nil, _, h => exact .inr (.inr (.inl ⟨_, h⟩))
  | a, .cons b .nil, hH, h =>
    change Bool.rec _ _ (Nat.beq (a * b) 1) = true at h
    cases hab : Nat.beq (a * b) 1 <;> rw [hab] at h
    · exact .inr (.inr (.inl ⟨_, h⟩))
    · obtain ⟨rfl, rfl⟩ := eq_one_of_mul_eq_one (Nat.eq_of_beq_eq_true hab)
      exact .inr (.inr (.inr ⟨4, h, absurd rfl, absurd rfl, fun _ => hH _ (by simp [spell]),
        absurd rfl⟩))
  | _, .cons _ (.cons _ _), _, h => exact .inr (.inr (.inl ⟨_, h⟩))

theorem settleOld_sound {R : Runs} (hH : ∀ v, (spell (!l) R).Sublist v → Hit v)
    (h : settleOld n awake hit R = true) : Outcome l Hit awake asleep hit := by
  match R, hH, h with
  | .nil, hH, _ => exact .inl fun v => hH v (by simp [spell])
  | .cons 0 .nil, hH, h =>
    exact .inr (.inr (.inr ⟨1, h, fun _ => hH _ (by simp [spell]), absurd rfl, absurd rfl,
      absurd rfl⟩))
  | .cons 1 .nil, hH, h =>
    exact .inr (.inr (.inr ⟨7, h, fun _ => hH _ (by simp [spell]), fun _ => hH _ (by simp [spell]),
      fun _ => hH _ (by simp [spell]), absurd rfl⟩))
  | .cons 2 .nil, hH, h =>
    exact .inr (.inr (.inr ⟨1, h, fun _ => hH _ (by simp [spell, List.replicate_succ]), absurd rfl,
      absurd rfl, absurd rfl⟩))
  | .cons (a + 3) .nil, _, h => exact .inr (.inl ⟨_, h⟩)
  | .cons a (.cons b .nil), hH, h =>
    change Bool.rec _ _ (Nat.beq (a * b) 1) = true at h
    cases hab : Nat.beq (a * b) 1 <;> rw [hab] at h
    · exact .inr (.inl ⟨_, h⟩)
    · obtain ⟨rfl, rfl⟩ := eq_one_of_mul_eq_one (Nat.eq_of_beq_eq_true hab)
      exact .inr (.inr (.inr ⟨2, h, absurd rfl, fun _ => hH _ (by simp [spell]), absurd rfl,
        absurd rfl⟩))
  | .cons _ (.cons _ (.cons _ _)), _, h => exact .inr (.inl ⟨_, h⟩)

theorem matchRuns_sound : ∀ {s P : Runs} {c : Bool}, after c s = l →
    (∀ v, (spell c P).Sublist (spell c s ++ v) → Hit v) →
    matchRuns n awake asleep hit s P = true → Outcome l Hit awake asleep hit
  | _, .nil, _, _, hH, _ => .inl fun v => hH v (by simp [spell])
  | .nil, .cons 0 R, c, hc, hH, h => by
    subst hc
    exact settleOld_sound (fun v hv => hH v (by simpa [spell, after] using hv)) h
  | .nil, .cons (a + 1) R, c, hc, hH, h => by
    subst hc
    exact settleNew_sound (fun v hv => hH v (by simpa [spell, after] using hv)) h
  | .cons t s, .cons p P, c, hc, hH, h => by
    change Bool.rec (matchRuns n awake asleep hit s (.cons 0 (.cons (p - t) P)))
      (matchRuns n awake asleep hit s P) (Nat.ble p t) = true at h
    cases hpt : Nat.ble p t <;> rw [hpt] at h
    · have hle : t ≤ p := by
        have := Nat.ble_eq (x := p) (y := t)
        rw [hpt] at this
        simp at this
        omega
      refine matchRuns_sound (s := s) hc (fun v hv => hH v ?_) h
      have e : List.replicate p c = List.replicate t c ++ List.replicate (p - t) c := by
        rw [← List.replicate_add]
        congr 1
        omega
      simp only [spell, List.replicate_zero, List.nil_append, Bool.not_not] at hv
      simp only [spell, e, List.append_assoc]
      exact hv.append_left _
    · refine matchRuns_sound (s := s) hc (fun v hv => hH v ?_) h
      simp only [spell, List.append_assoc]
      exact (List.replicate_sublist_replicate c |>.mpr (Nat.le_of_ble_eq_true hpt)).append hv

theorem Marks.lor {m m' : ℕ} (h : Marks l Hit m) (h' : Marks l Hit m') :
    Marks l Hit (Nat.lor m m') := by
  have split {b : ℕ} (hb : Nat.land (Nat.lor m m') b ≠ 0) :
      Nat.land m b ≠ 0 ∨ Nat.land m' b ≠ 0 := by
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    refine hb ((Nat.and_or_distrib_right m m' b).trans ?_)
    change Nat.land m b ||| Nat.land m' b = 0
    rw [hn.1, hn.2]
    rfl
  exact ⟨fun hb => (split hb).elim h.1 h'.1, fun hb => (split hb).elim h.2.1 h'.2.1,
    fun hb => (split hb).elim h.2.2.1 h'.2.2.1, fun hb => (split hb).elim h.2.2.2 h'.2.2.2⟩

/-- Every block in the list has the property `D`. -/
def Blocks.All (D : Runs → Prop) : Blocks → Prop
  | .nil => True
  | .cons _ P t => D P ∧ t.All D

/-- Going on with `next` is justified: when it returns `true`, all four continuations are nested, or
the search has gone on with correct marks and with blocks that have the property `D`. -/
def Sound (l : Bool) (Hit : List Bool → Prop) (D : Runs → Prop)
    (next : ℕ → Blocks → (ℕ → Blocks → Blocks → Bool) → Bool) : Prop :=
  ∀ m Z go, Marks l Hit m → Z.All D → next m Z go = true → (∀ x y, Hit [x, y]) ∨
    ∃ m' A Z', Marks l Hit m' ∧ A.All D ∧ Z'.All D ∧ go m' A Z' = true

theorem scan_sound {s : Runs} {D : Runs → Prop}
    {next : ℕ → Blocks → (ℕ → Blocks → Blocks → Bool) → Bool} (hl : after true s = l)
    (hD : ∀ P, D P → ∀ v, (spell true P).Sublist (spell true s ++ v) → Hit v)
    (hnext : Sound l Hit D next) : ∀ {F : Blocks}, F.All D → Sound l Hit D (scan n s next F)
  | .nil, _ => hnext
  | .cons w P F, hF => by
    intro m Z go hm hZ h
    have ih := scan_sound hl hD hnext hF.2
    -- The block `P` stays awake.
    have keep : ∀ {m' w'}, Marks l Hit m' →
        scan n s next F m' Z (fun m A => go m (.cons w' P A)) = true → (∀ x y, Hit [x, y]) ∨
          ∃ m' A Z', Marks l Hit m' ∧ A.All D ∧ Z'.All D ∧ go m' A Z' = true := by
      intro m' w' hm' h'
      rcases ih _ _ _ hm' hZ h' with h' | ⟨m', A, Z', h1, h2, h3, h4⟩
      · exact .inl h'
      · exact .inr ⟨m', .cons w' P A, Z', h1, ⟨hF.1, h2⟩, h3, h4⟩
    change Bool.rec (scan n s next F m Z (fun m A => go m (.cons w P A)))
      (matchRuns n (fun w => scan n s next F m Z (fun m A => go m (.cons w P A)))
        (fun w => scan n s next F m (.cons w P Z) go)
        (fun m' => unlessAll (fun m => scan n s next F m Z (fun m A => go m (.cons n P A)))
          (Nat.lor m m')) s P) (Nat.ble w n) = true at h
    cases hw : Nat.ble w n <;> rw [hw] at h
    · exact keep hm h
    rcases matchRuns_sound hl (hD P hF.1) h with h | ⟨w', h⟩ | ⟨w', h⟩ | ⟨m', h, hm'⟩
    · exact .inl fun x y => h _
    · exact keep hm h
    · exact ih _ (.cons w' P Z) _ hm ⟨hF.1, hZ⟩ h
    · have hmm := hm.lor hm'
      change Bool.rec (scan n s next F (Nat.lor m m') Z (fun m A => go m (.cons n P A))) true
        (Nat.beq (Nat.lor m m') 15) = true at h
      cases h15 : Nat.beq (Nat.lor m m') 15 <;> rw [h15] at h
      · exact keep hmm h
      · rw [Nat.eq_of_beq_eq_true h15] at hmm
        obtain ⟨h1, h2, h3, h4⟩ := hmm
        left
        intro x y
        cases l <;> cases x <;> cases y
        exacts [h4 (by decide), h3 (by decide), h2 (by decide), h1 (by decide), h1 (by decide),
          h2 (by decide), h3 (by decide), h4 (by decide)]

theorem child_sound {m bit : ℕ} {r rest : Bool} (h : child m bit r rest = true) :
    (Nat.land m bit ≠ 0 ∨ r = true) ∧ rest = true := by
  change Bool.rec rest (Bool.rec false rest r) (Nat.beq (Nat.land m bit) 0) = true at h
  cases hb : Nat.beq (Nat.land m bit) 0 <;> rw [hb] at h
  · exact ⟨.inl (Nat.ne_of_beq_eq_false hb), h⟩
  · cases r
    · cases h
    · exact ⟨.inr rfl, h⟩

end

/-- `P` is one of the blocks of `w` that start at a position from `k` through `j`. -/
def Old (k : ℕ) (w : List Bool) (j : ℕ) (P : Runs) : Prop :=
  ∃ i, k ≤ i ∧ i ≤ j ∧ spell true P = block w i

theorem Blocks.All.mono {D E : Runs → Prop} (h : ∀ P, D P → E P) : ∀ {F : Blocks}, F.All D → F.All E
  | .nil, _ => trivial
  | .cons _ _ _, hF => ⟨h _ hF.1, hF.2.mono h⟩

/-- When the search closes, it bounds the length of every good word that it started from. -/
theorem length_lt_of_closed {k : ℕ} {w : List Bool} (hk : 1 ≤ k) (hw : Good k w) :
    ∀ {fuel j : ℕ} {A B Z : Blocks} {s : Runs}, k ≤ j → 2 * j ≤ w.length → A.All (Old k w j) →
      B.All (Old k w j) → Z.All (Old k w j) → spell true s = (w.drop j).take j →
      closed fuel (2 * j) A B Z s = true → w.length < 2 * (j + fuel)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, j, A, B, Z, s, hkj, hj, hA, hB, hZ, hs, h => by
    by_contra hlen
    -- The word goes on with two letters `x`, `y`.
    obtain ⟨x, y, hxy⟩ : ∃ x y, ((w.drop j).drop j).take 2 = [x, y] :=
      List.length_eq_two.mp (by simp; omega)
    have hnew : block w (j + 1) = spell true s ++ [x, y] := by
      rw [hs, ← hxy, ← List.take_add]
      rfl
    have hne : s ≠ .nil := by
      rintro rfl
      have := congrArg List.length hs
      simp [spell] at this
      omega
    let Hit (v : List Bool) : Prop := ∃ i, k ≤ i ∧ i ≤ j ∧ (block w i).Sublist (spell true s ++ v)
    have hD : ∀ P, Old k w j P → ∀ v, (spell true P).Sublist (spell true s ++ v) → Hit v :=
      fun P ⟨i, h1, h2, h3⟩ v hv => ⟨i, h1, h2, h3 ▸ hv⟩
    have noHit : ¬ Hit [x, y] := fun ⟨i, h1, h2, h3⟩ =>
      hw i (j + 1) h1 (by omega) (by omega) (hnew ▸ h3)
    have older : ∀ P, Old k w j P → Old k w (j + 1) P :=
      fun P ⟨i, h1, h2, h3⟩ => ⟨i, h1, by omega, h3⟩
    have step : ∀ {f : ℕ → Runs} {A B Z : Blocks},
        (∀ n, spell (!after true s) (f n) = List.replicate n (!after true s) ++ [x, y]) →
        A.All (Old k w (j + 1)) → (Old k w (j + 1) (extend s f) → B.All (Old k w (j + 1))) →
        Z.All (Old k w (j + 1)) →
        closed fuel (2 * (j + 1)) A B Z (behead (extend s f)) = true → False := by
      intro f A B Z hf hA hB hZ h
      have hP : spell true (extend s f) = block w (j + 1) := by rw [spell_extend hne hf, hnew]
      have := length_lt_of_closed hk hw (by omega) (by omega) hA
        (hB ⟨j + 1, by omega, Nat.le_refl _, hP⟩) hZ
        (by rw [spell_behead, hP, block, ← List.drop_one, List.drop_take, List.drop_drop]; rfl) h
      omega
    have hnil : Sound (after true s) Hit (Old k w j) (fun m Z go => go m .nil Z) :=
      fun m Z go hm hZ h => .inr ⟨m, .nil, Z, hm, trivial, hZ, h⟩
    rcases scan_sound rfl hD (scan_sound rfl hD hnil hB) hA 0 Z _
      ⟨absurd rfl, absurd rfl, absurd rfl, absurd rfl⟩ hZ h with h | ⟨m, A', Z', hm, hA', hZ', h⟩
    · exact noHit (h x y)
    have hA' := hA'.mono older
    have hZ' := hZ'.mono older
    obtain ⟨h1, h⟩ := child_sound h
    obtain ⟨h2, h⟩ := child_sound h
    obtain ⟨h4, h⟩ := child_sound h
    obtain ⟨h8, -⟩ := child_sound h
    obtain ⟨m1, m2, m4, m8⟩ := hm
    have two : ∀ a l : Bool, a = l ∨ a = !l := by decide
    rcases two x (after true s) with hx | hx <;> rcases two y (after true s) with hy | hy <;>
      rw [hx, hy] at noHit step
    · exact h8.elim (fun hb => noHit (m8 hb)) (step (fun n => by simp [spell, List.replicate_succ])
        hA' (fun hP => ⟨hP, hZ'⟩) trivial)
    · exact h4.elim (fun hb => noHit (m4 hb)) (step (fun n => by simp [spell])
        hA' (fun hP => ⟨hP, hZ'⟩) trivial)
    · exact h2.elim (fun hb => noHit (m2 hb)) (step (fun n => by simp [spell, List.replicate_add])
        hA' (fun hP => ⟨hP, hZ'⟩) trivial)
    · exact h1.elim (fun hb => noHit (m1 hb)) (step (fun n => by simp [spell, List.replicate_add])
        hA' (fun hP => ⟨hP, trivial⟩) hZ')

/-! ### Dividing the search -/

/-- The block from position `i` through `2i` of a word that has the letters `p` from position `k`
on. -/
def blockOf (k : ℕ) (p : List Bool) (i : ℕ) : List Bool := (p.drop (i - k)).take (i + 1)

theorem blockOf_eq {k i : ℕ} {p w : List Bool} (hk : 1 ≤ k) (hi : k ≤ i)
    (hp : p <+: w.drop (k - 1)) (hl : i - k + (i + 1) ≤ p.length) : blockOf k p i = block w i := by
  obtain ⟨t, ht⟩ := hp
  have : w.drop (i - 1) = p.drop (i - k) ++ t := by
    rw [← List.drop_append_of_le_length (by omega), ht, List.drop_drop]
    congr 1
    omega
  rw [block, this, List.take_append_of_le_length (by simp; omega), blockOf]

/-- The `m` blocks that start at `i`, `i + 1`, … in a word with the letters `p` from position `k`
on. -/
def blocksOf (k : ℕ) (p : List Bool) (i : ℕ) : ℕ → Blocks
  | 0 => .nil
  | m + 1 => .cons 0 (runs (blockOf k p i) true) (blocksOf k p (i + 1) m)

/-- The search for words that have the letters `p` from position `k` on and end before position
`2N`. -/
noncomputable def search (k N : ℕ) (p : List Bool) : Bool :=
  let j := (p.length + k - 1) / 2
  Nat.ble k j && Nat.beq (2 * j) (p.length + k - 1) &&
    closed (N - j) (2 * j) (blocksOf k p k (j + 1 - k)) .nil .nil
      (runs ((p.drop (j + 1 - k)).take j) true)

/-- Every good word with the letters `p` from position `k` on has a length less than `2N`. -/
def Ends (k N : ℕ) (p : List Bool) : Prop :=
  ∀ w : List Bool, Good k w → p <+: w.drop (k - 1) → w.length < 2 * N

theorem ends_of_search {k N : ℕ} {p : List Bool} (hk : 1 ≤ k) (h : search k N p = true) :
    Ends k N p := by
  intro w hw hp
  rw [search] at h
  generalize hj : (p.length + k - 1) / 2 = j at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hkj, hpj⟩, h⟩ := h
  have hkj := Nat.le_of_ble_eq_true hkj
  have hpj := Nat.eq_of_beq_eq_true hpj
  have hwl := hp.length_le
  rw [List.length_drop] at hwl
  have old : ∀ m i, k ≤ i → i + m = j + 1 → (blocksOf k p i m).All (Old k w j) := by
    intro m
    induction m with
    | zero => exact fun _ _ _ => trivial
    | succ m ih =>
      intro i hi him
      exact ⟨⟨i, hi, by omega, by rw [spell_runs, blockOf_eq hk hi hp (by omega)]⟩,
        ih (i + 1) (by omega) (by omega)⟩
  have hs : (p.drop (j + 1 - k)).take j = (w.drop j).take j := by
    obtain ⟨t, ht⟩ := hp
    have : w.drop j = p.drop (j + 1 - k) ++ t := by
      rw [← List.drop_append_of_le_length (by omega), ht, List.drop_drop]
      congr 1
      omega
    rw [this, List.take_append_of_le_length (by simp; omega)]
  have := length_lt_of_closed hk hw hkj (by omega) (old _ k (Nat.le_refl _) (by omega))
    (B := .nil) (Z := .nil) trivial trivial
    ((spell_runs _ _).trans hs) h
  have hN : j < N := by
    by_contra hN
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    cases h
  omega

/-- The last block of `p` contains an earlier one. -/
def nested (k : ℕ) (p : List Bool) : Bool :=
  let j := (p.length + k - 1) / 2
  2 * j == p.length + k - 1 &&
    (List.range' k (j - k)).any fun i => (blockOf k p i).isSublist (blockOf k p j)

theorem not_nested {k : ℕ} {p w : List Bool} (hk : 1 ≤ k) (hw : Good k w)
    (hp : p <+: w.drop (k - 1)) : nested k p = false := by
  rw [← Bool.not_eq_true, nested]
  generalize hj : (p.length + k - 1) / 2 = j
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range'_1,
    List.isSublist_iff_sublist, not_and, not_exists]
  intro hpj i hi hs
  have hwl := hp.length_le
  rw [List.length_drop] at hwl
  rw [blockOf_eq hk hi.1 hp (by omega), blockOf_eq hk (by omega) hp (by omega)] at hs
  exact hw i j hi.1 (by omega) (by omega) hs

/-- However the letters `p` go on, the word soon has a nested pair of blocks or begins with one of
the words in `parts`. -/
def covered (k N : ℕ) (parts : List (List Bool)) : ℕ → List Bool → Bool
  | 0, _ => false
  | fuel + 1, p => parts.contains p || nested k p || (Nat.ble (p.length + k) (2 * N) &&
      (covered k N parts fuel (p ++ [true]) && covered k N parts fuel (p ++ [false])))

theorem ends_of_covered {k N : ℕ} {parts : List (List Bool)} (hk : 1 ≤ k)
    (hparts : ∀ p ∈ parts, Ends k N p) : ∀ {fuel : ℕ} {p : List Bool},
    covered k N parts fuel p = true → Ends k N p
  | 0, _, h => by cases h
  | fuel + 1, p, h => by
    intro w hw hp
    simp only [covered, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
      not_nested hk hw hp, Bool.false_eq_true, or_false] at h
    rcases h with h | ⟨hl, h1, h2⟩
    · exact hparts p h w hw hp
    have hl := Nat.le_of_ble_eq_true hl
    obtain ⟨t, ht⟩ := hp
    match t, ht with
    | [], ht =>
      have := congrArg List.length ht
      simp at this
      omega
    | true :: t, ht => exact ends_of_covered hk hparts h1 w hw ⟨t, by simpa using ht⟩
    | false :: t, ht => exact ends_of_covered hk hparts h2 w hw ⟨t, by simpa using ht⟩

/-! ### Checking one word -/

/-- `true` shows that the word `P` is not a subsequence of the word `T`. As in `matchRuns`, each
letter is matched at its first possible place. An empty run inside `P` would spoil this, and then
the answer is `false`. -/
def apart : Runs → Runs → Bool
  | P, .nil => match P with
    | .cons (_ + 1) _ => true
    | .cons 0 (.cons (_ + 1) _) => true
    | _ => false
  | P, .cons t T => match P with
    | .nil => false
    | .cons p P => match Nat.ble p t, P with
      | false, P => apart (.cons 0 (.cons (p - t) P)) T
      | true, .cons q P => Nat.ble 1 q && apart (.cons q P) T
      | true, .nil => false

/-- A word that begins with another letter cannot use the first run. -/
theorem sublist_of_ne {c : Bool} {x y : List Bool} : ∀ {n : ℕ},
    ((!c) :: x).Sublist (List.replicate n c ++ y) → ((!c) :: x).Sublist y
  | 0, h => h
  | n + 1, h => by
    rw [List.replicate_succ, List.cons_append, List.sublist_cons_iff] at h
    rcases h with h | ⟨r, hr, -⟩
    · exact sublist_of_ne h
    · simp at hr

theorem not_sublist_of_apart : ∀ {T P : Runs} {c : Bool}, apart P T = true →
    ¬ (spell c P).Sublist (spell c T)
  | .nil, .cons (_ + 1) _, _, _, hs => by simp [spell, List.replicate_succ] at hs
  | .nil, .cons 0 (.cons (_ + 1) _), _, _, hs => by simp [spell, List.replicate_succ] at hs
  | .cons t T, .cons p P, c, h, hs => by
    simp only [apart] at h
    split at h
    · next hpt =>
      have hle : t ≤ p := by
        by_contra hn
        rw [Nat.ble_eq_true_of_le (by omega)] at hpt
        cases hpt
      have e : List.replicate p c = List.replicate t c ++ List.replicate (p - t) c := by
        rw [← List.replicate_add]
        congr 1
        omega
      simp only [spell, e, List.append_assoc] at hs
      exact not_sublist_of_apart (c := !c) h
        (by simpa [spell] using (List.append_sublist_append_left _).mp hs)
    · next q P _ =>
      rw [Bool.and_eq_true] at h
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_ble_eq_true h.1)
      have := (List.sublist_append_right _ _).trans hs
      exact not_sublist_of_apart (c := !c) h.2
        (sublist_of_ne (x := List.replicate q (!c) ++ spell (!!c) P) (n := t)
          (by simpa [spell, List.replicate_succ] using this))
    · cases h

/-- No run length list in `L` is a subsequence of a later one. -/
def allApart : List Runs → Bool
  | [] => true
  | P :: L => L.all (apart P) && allApart L

theorem pairwise_of_allApart : ∀ {L : List Runs}, allApart L = true →
    L.Pairwise fun P T => ¬ (spell true P).Sublist (spell true T)
  | [], _ => .nil
  | P :: L, h => by
    rw [allApart, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons (fun T hT => not_sublist_of_apart (h.1 T hT)) (pairwise_of_allApart h.2)

/-- To check that a word is good, compare the run lengths of its blocks. -/
theorem good_of_allApart {k : ℕ} {w : List Bool}
    (h : allApart ((List.range' k (w.length / 2 + 1 - k)).map fun i => runs (block w i) true) =
      true) : Good k w := by
  intro i j hi hij hj
  have := List.pairwise_iff_getElem.mp (pairwise_of_allApart h) (i - k) (j - k) (by simp; omega)
    (by simp; omega) (by omega)
  simpa [spell_runs, show k + (i - k) = i by omega, show k + (j - k) = j by omega] using this

end Googology.RunSearch
