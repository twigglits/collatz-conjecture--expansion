/-
  The first local law of the survivor walk: Lemma 7, part 1, of
  docs/SURVIVOR-DECAY-EVERY-LENGTH.md, in integers.

  A completion from the state (s, k) is a word c such that, after each of
  its letters, the length s' and the number of ones k' reached satisfy
  2^s' < 3^k' (`Comp`; `comp_iff` gives the description by prefixes).
  `N s k n a` is the number of completions from (s, k) with n letters, a of
  them ones. The file proves the recursion by the first letter (`N_base`,
  `N_succ_zero`, `N_succ_succ`) and that, from a state with n = a + z
  letters left, a >= 1 of them ones, the completions that begin with a one
  number at least a/n of all (`one_probability`). So under the uniform
  measure on completions the next letter is a one with probability at
  least a/n: `N_begin_one` identifies the count on the right of
  `one_probability` as the number of completions that begin with a one.

  The proof compares two states at the same time, the second with one more
  one (`ratio_adjacent`), by induction on the number of letters left. The
  note argues by an injection instead.

  Everything is kernel proved: no `sorry`, no native evaluation. The file
  uses core Lean only. Part 2 of Lemma 7 and the other lemmas of the note
  are not formalised, and nothing here is a statement about Collatz
  trajectories.
-/
namespace SurvivorLocalLaw

/-- The number of ones of a word. -/
def lones : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + lones t

/-- `c` is a completion from the state `(s, k)`: after each letter of `c`, the
    length `s'` and the number of ones `k'` reached satisfy `2^s' < 3^k'`. -/
def Comp : Nat → Nat → List Bool → Prop
  | _, _, [] => True
  | s, k, b :: t =>
    2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧ Comp (s + 1) (k + (if b then 1 else 0)) t

instance decComp : (s k : Nat) → (c : List Bool) → Decidable (Comp s k c)
  | _, _, [] => isTrue trivial
  | s, k, b :: t =>
    have := decComp (s + 1) (k + (if b then 1 else 0)) t
    inferInstanceAs (Decidable (2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧
      Comp (s + 1) (k + (if b then 1 else 0)) t))

/-- The description of completions by prefixes: the prefix of length `i + 1`
    of `c`, with `m` ones, has `2^(s+i+1) < 3^(k+m)`. -/
theorem comp_iff (c : List Bool) : ∀ (s k : Nat),
    Comp s k c ↔ ∀ i, i < c.length → 2 ^ (s + i + 1) < 3 ^ (k + lones (c.take (i + 1))) := by
  induction c with
  | nil =>
    intro s k
    simp [Comp]
  | cons b t ih =>
    intro s k
    simp only [Comp, List.length_cons]
    rw [ih (s + 1) (k + (if b then 1 else 0))]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa [lones] using h0
      | succ i =>
        have h' := h i (by omega)
        simp only [List.take_succ_cons, lones]
        have e1 : s + (i + 1) + 1 = s + 1 + i + 1 := by omega
        have e2 : k + ((if b then 1 else 0) + lones (List.take (i + 1) t)) =
            k + (if b then 1 else 0) + lones (List.take (i + 1) t) := by omega
        rw [e1, e2]
        exact h'
    · intro h
      constructor
      · have h0 := h 0 (by omega)
        simpa [lones] using h0
      · intro i hi
        have h' := h (i + 1) (by omega)
        simp only [List.take_succ_cons, lones] at h'
        have e1 : s + (i + 1) + 1 = s + 1 + i + 1 := by omega
        have e2 : k + ((if b then 1 else 0) + lones (List.take (i + 1) t)) =
            k + (if b then 1 else 0) + lones (List.take (i + 1) t) := by omega
        rw [e1, e2] at h'
        exact h'

/-- All words of length `n` with `a` ones. -/
def wordsK : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (wordsK n 0).map (fun t => false :: t)
  | n + 1, a + 1 =>
    (wordsK n a).map (fun t => true :: t) ++ (wordsK n (a + 1)).map (fun t => false :: t)

theorem wordsK_nil_of_lt : ∀ (n a : Nat), n < a → wordsK n a = []
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, a + 1, h => by
    simp only [wordsK]
    rw [wordsK_nil_of_lt n a (by omega), wordsK_nil_of_lt n (a + 1) (by omega)]
    rfl

/-- The number of completions from `(s, k)` with `n` letters, `a` of them ones. -/
def N (s k n a : Nat) : Nat := (wordsK n a).countP (fun c => decide (Comp s k c))

theorem N_zero_of_lt (s k n a : Nat) (h : n < a) : N s k n a = 0 := by
  unfold N
  rw [wordsK_nil_of_lt n a h]
  rfl

theorem countP_and (P : Prop) [Decidable P] (Q : List Bool → Prop) [DecidablePred Q]
    (L : List (List Bool)) :
    L.countP (fun c => decide (P ∧ Q c)) = if P then L.countP (fun c => decide (Q c)) else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h]

theorem N_base (s k : Nat) : N s k 0 0 = 1 := rfl

/-- The recursion for the completion counts, by the first letter. -/
theorem N_succ_zero (s k n : Nat) :
    N s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then N (s + 1) k n 0 else 0 := by
  unfold N
  simp only [wordsK, List.countP_map]
  have e : ((fun c => decide (Comp s k c)) ∘ fun t => false :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ k ∧ Comp (s + 1) k c) := by
    funext c
    simp [Comp]
  rw [e, countP_and]

theorem N_succ_succ (s k n a : Nat) :
    N s k (n + 1) (a + 1) =
      (if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) n a else 0) +
        (if 2 ^ (s + 1) < 3 ^ k then N (s + 1) k n (a + 1) else 0) := by
  unfold N
  simp only [wordsK, List.countP_append, List.countP_map]
  have e1 : ((fun c => decide (Comp s k c)) ∘ fun t => true :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ (k + 1) ∧ Comp (s + 1) (k + 1) c) := by
    funext c
    simp [Comp]
  have e0 : ((fun c => decide (Comp s k c)) ∘ fun t => false :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ k ∧ Comp (s + 1) k c) := by
    funext c
    simp [Comp]
  rw [e1, e0, countP_and, countP_and]

theorem pow3_lt_succ (x k : Nat) (h : x < 3 ^ k) : x < 3 ^ (k + 1) := by
  have h3 : 3 ^ k ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Two states at the same time, the second with one more one: if the first
    has `a' + 1` ones and `z` zeros left, then
    `(a' + 1) * N(first) ≤ (z + 1) * N(second)`. -/
theorem ratio_adjacent : ∀ (n a' z s k : Nat), a' + 1 + z = n →
    (a' + 1) * N s k n (a' + 1) ≤ (z + 1) * N s (k + 1) n a' := by
  intro n
  induction n with
  | zero => intro a' z s k h; omega
  | succ n ih =>
    intro a' z s k h
    rw [N_succ_succ s k n a']
    -- the three conditions, each implying the next
    have i01 : 2 ^ (s + 1) < 3 ^ k → 2 ^ (s + 1) < 3 ^ (k + 1) := pow3_lt_succ _ _
    have i12 : 2 ^ (s + 1) < 3 ^ (k + 1) → 2 ^ (s + 1) < 3 ^ (k + 1 + 1) := pow3_lt_succ _ _
    -- B = N (s+1) k n (a'+1): zero unless z ≥ 1, and then bounded by the hypothesis
    have hB : (a' + 1) * N (s + 1) k n (a' + 1) ≤ z * N (s + 1) (k + 1) n a' := by
      cases z with
      | zero =>
        rw [N_zero_of_lt (s + 1) k n (a' + 1) (by omega)]
        simp
      | succ z => exact ih a' z (s + 1) k (by omega)
    cases a' with
    | zero =>
      rw [N_succ_zero s (k + 1) n]
      by_cases v1 : 2 ^ (s + 1) < 3 ^ (k + 1)
      · by_cases v0 : 2 ^ (s + 1) < 3 ^ k
        · simp only [v1, v0, if_true]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.zero_add] at hB ⊢
          omega
        · simp only [v1, v0, if_true, if_false]
          simp only [Nat.add_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
          omega
      · have v0 : ¬ 2 ^ (s + 1) < 3 ^ k := fun h0 => v1 (i01 h0)
        simp [v1, v0]
    | succ a'' =>
      rw [N_succ_succ s (k + 1) n a'']
      -- C = N (s+1) (k+2) n a'' against A = N (s+1) (k+1) n (a''+1)
      have hC : (a'' + 1) * N (s + 1) (k + 1) n (a'' + 1) ≤
          (z + 1) * N (s + 1) (k + 1 + 1) n a'' := ih a'' z (s + 1) (k + 1) (by omega)
      by_cases v1 : 2 ^ (s + 1) < 3 ^ (k + 1)
      · have v2 := i12 v1
        by_cases v0 : 2 ^ (s + 1) < 3 ^ k
        · simp only [v1, v2, v0, if_true]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at hB hC ⊢
          omega
        · simp only [v1, v2, v0, if_true, if_false]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.add_zero] at hC ⊢
          omega
      · have v0 : ¬ 2 ^ (s + 1) < 3 ^ k := fun h0 => v1 (i01 h0)
        simp [v1, v0]

/-- The completions that begin with a one are counted by the first term of
    `N_succ_succ`. -/
theorem N_begin_one (s k n a : Nat) :
    (wordsK (n + 1) (a + 1)).countP (fun c => decide (Comp s k c ∧ c.head? = some true)) =
      if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) n a else 0 := by
  unfold N
  simp only [wordsK, List.countP_append, List.countP_map]
  have e1 : ((fun c => decide (Comp s k c ∧ c.head? = some true)) ∘ fun t => true :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ (k + 1) ∧ Comp (s + 1) (k + 1) c) := by
    funext c
    simp [Comp]
  have e0 : ((fun c => decide (Comp s k c ∧ c.head? = some true)) ∘ fun t => false :: t) =
      fun _ => false := by
    funext c
    simp
  rw [e1, e0, countP_and]
  simp

/-- **The next letter is a one with probability at least `a / n`.** From a
    state `(s, k)` with `n = a + z` letters left, `a = a' + 1` of them ones, the
    completions that begin with a one number at least `a / n` of all. -/
theorem one_probability (s k a' z : Nat) :
    (a' + 1) * N s k (a' + 1 + z) (a' + 1) ≤
      (a' + 1 + z) * (if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) (a' + z) a' else 0) := by
  have e : a' + 1 + z = (a' + z) + 1 := by omega
  rw [e, N_succ_succ s k (a' + z) a']
  have i01 : 2 ^ (s + 1) < 3 ^ k → 2 ^ (s + 1) < 3 ^ (k + 1) := pow3_lt_succ _ _
  have hB : (a' + 1) * N (s + 1) k (a' + z) (a' + 1) ≤ z * N (s + 1) (k + 1) (a' + z) a' := by
    cases z with
    | zero =>
      rw [N_zero_of_lt (s + 1) k (a' + 0) (a' + 1) (by omega)]
      simp
    | succ z => exact ratio_adjacent (a' + (z + 1)) a' z (s + 1) k (by omega)
  by_cases v1 : 2 ^ (s + 1) < 3 ^ (k + 1)
  · by_cases v0 : 2 ^ (s + 1) < 3 ^ k
    · simp only [v1, v0, if_true]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at hB ⊢
      omega
    · simp only [v1, v0, if_true, if_false]
      simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero]
      omega
  · have v0 : ¬ 2 ^ (s + 1) < 3 ^ k := fun h0 => v1 (i01 h0)
    simp [v1, v0]

end SurvivorLocalLaw

#print axioms SurvivorLocalLaw.comp_iff
#print axioms SurvivorLocalLaw.N_base
#print axioms SurvivorLocalLaw.N_succ_zero
#print axioms SurvivorLocalLaw.N_succ_succ
#print axioms SurvivorLocalLaw.ratio_adjacent
#print axioms SurvivorLocalLaw.N_begin_one
#print axioms SurvivorLocalLaw.one_probability
