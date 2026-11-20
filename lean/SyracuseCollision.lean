/-
  Arithmetic for the affine-pair recurrence in PROFINITE-ERGODICITY.md.
  These are kernel proofs about normalized integer coefficients, not
  proofs of a collision bound or of the Collatz conjecture.
-/
namespace SyracuseCollision

/-- The relation is `2^p * v = 2^q * u + c`. -/
structure State where
  p : Nat
  q : Nat
  c : Int
  deriving DecidableEq

def Normalized (s : State) : Prop := s.p = 0 ∨ s.q = 0

def Identity (s : State) : Prop := s.p = 0 ∧ s.q = 0 ∧ s.c = 0

def Separated (s : State) : Prop :=
  Normalized s ∧ s.c % 2 = 0 ∧ ¬ Identity s

/-- Divide the new pair of coefficients by their common power of two.
    The guard `3*d = 2^q+c-2^p` is imposed separately. -/
def advance (s : State) (a b : Nat) (d : Int) : State :=
  let h := min (s.p + a) (s.q + b)
  ⟨s.p + a - h, s.q + b - h, (2 : Int) ^ (a + b - h) * d⟩

theorem power_two_even {k : Nat} (hk : 0 < k) : (2 : Int) ^ k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k => simp [Int.pow_succ]

theorem exponent_margin (s : State) (a b : Nat)
    (hs : Normalized s) (ha : 0 < a) (hb : 0 < b) :
    0 < a + b - min (s.p + a) (s.q + b) := by
  rcases hs with hp | hq <;> omega

theorem advance_normalized (s : State) (a b : Nat) (d : Int) :
    Normalized (advance s a b d) := by
  simp only [Normalized, advance]
  omega

theorem advance_even (s : State) (a b : Nat) (d : Int)
    (hs : Normalized s) (ha : 0 < a) (hb : 0 < b) :
    (advance s a b d).c % 2 = 0 := by
  have he := power_two_even (exponent_margin s a b hs ha hb)
  change ((2 : Int) ^ (a + b - min (s.p + a) (s.q + b)) * d) % 2 = 0
  rw [Int.mul_emod, he]
  simp

theorem power_split {h k : Nat} (hh : h ≤ k) :
    (2 : Int) ^ h * 2 ^ (k - h) = 2 ^ k := by
  rw [← Int.pow_add]
  congr 1
  omega

/-- Clearing the normalization and the division by three recovers the
    exact coefficients obtained by substituting both Syracuse branches. -/
theorem advance_coefficients (s : State) (a b : Nat) (d : Int)
    (hs : Normalized s) (ha : 0 < a) (hb : 0 < b)
    (hd : 3 * d = (2 : Int) ^ s.q + s.c - (2 : Int) ^ s.p) :
    let h := min (s.p + a) (s.q + b)
    (2 : Int) ^ h * 2 ^ (advance s a b d).p = 2 ^ (s.p + a) ∧
    (2 : Int) ^ h * 2 ^ (advance s a b d).q = 2 ^ (s.q + b) ∧
    3 * (2 ^ h * (advance s a b d).c) =
      2 ^ (a + b) * (2 ^ s.q + s.c - 2 ^ s.p) := by
  dsimp only [advance]
  refine ⟨power_split (by omega), power_split (by omega), ?_⟩
  have hm := exponent_margin s a b hs ha hb
  calc
    3 * (2 ^ min (s.p + a) (s.q + b) *
        (2 ^ (a + b - min (s.p + a) (s.q + b)) * d)) =
        (2 ^ min (s.p + a) (s.q + b) *
          2 ^ (a + b - min (s.p + a) (s.q + b))) * (3 * d) := by ac_rfl
    _ = _ := by rw [power_split (by omega), hd]

theorem normalized_cancellation (s : State) (hs : Normalized s)
    (hc : s.c % 2 = 0)
    (hz : (2 : Int) ^ s.q + s.c - (2 : Int) ^ s.p = 0) :
    Identity s := by
  rcases hs with hp | hq
  · have hq : s.q = 0 := by
      by_cases hn : s.q = 0
      · exact hn
      · have he := power_two_even (k := s.q) (by omega)
        simp only [hp, Int.pow_zero] at hz
        omega
    simp only [hp, hq, Int.pow_zero] at hz
    exact ⟨hp, hq, by omega⟩
  · have hp : s.p = 0 := by
      by_cases hn : s.p = 0
      · exact hn
      · have he := power_two_even (k := s.p) (by omega)
        simp only [hq, Int.pow_zero] at hz
        omega
    simp only [hp, hq, Int.pow_zero] at hz
    exact ⟨hp, hq, by omega⟩

theorem advance_identity_predecessor (s : State) (a b : Nat) (d : Int)
    (hs : Normalized s) (hc : s.c % 2 = 0)
    (hd : 3 * d = (2 : Int) ^ s.q + s.c - (2 : Int) ^ s.p)
    (hi : Identity (advance s a b d)) : Identity s := by
  have hz : (advance s a b d).c = 0 := hi.2.2
  simp only [advance] at hz
  have hp : (2 : Int) ^ (a + b - min (s.p + a) (s.q + b)) ≠ 0 := by
    exact Int.ne_of_gt (Int.pow_pos (by decide))
  have hd0 : d = 0 := (Int.mul_eq_zero.mp hz).resolve_left hp
  apply normalized_cancellation s hs hc
  omega

theorem advance_separated (s : State) (a b : Nat) (d : Int)
    (hs : Separated s) (ha : 0 < a) (hb : 0 < b)
    (hd : 3 * d = (2 : Int) ^ s.q + s.c - (2 : Int) ^ s.p) :
    Separated (advance s a b d) := by
  refine ⟨advance_normalized s a b d, advance_even s a b d hs.1 ha hb, ?_⟩
  intro hi
  exact hs.2.2 (advance_identity_predecessor s a b d hs.1 hs.2.1 hd hi)

inductive Reach : State → State → Prop where
  | refl (s : State) : Reach s s
  | next {s t : State} (h : Reach s t) (a b : Nat) (d : Int)
      (ha : 0 < a) (hb : 0 < b)
      (hd : 3 * d = (2 : Int) ^ t.q + t.c - (2 : Int) ^ t.p) :
      Reach s (advance t a b d)

theorem reach_separated {s t : State} (h : Reach s t) (hs : Separated s) :
    Separated t := by
  induction h with
  | refl => exact hs
  | next h a b d ha hb hd ih => exact advance_separated _ a b d ih ha hb hd

def rotationState (e : Nat) : State := ⟨0, 2 * e, 0⟩

theorem rotation_separated {e : Nat} (he : 0 < e) :
    Separated (rotationState e) := by
  refine ⟨Or.inl rfl, by rfl, ?_⟩
  intro hi
  have hq := hi.2.1
  change 2 * e = 0 at hq
  omega

theorem rotation_never_identity {e : Nat} (he : 0 < e) {t : State}
    (h : Reach (rotationState e) t) : ¬ Identity t :=
  (reach_separated h (rotation_separated he)).2.2

/-- These separated states agree modulo `3^k` with the resonant relation
    `v=2*u-1`, even though their offsets are even. -/
def aliasState (k : Nat) : State := ⟨0, 1, (3 : Int) ^ k - 1⟩

theorem alias_separated (k : Nat) : Separated (aliasState k) := by
  have hp : (3 : Int) ^ k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ, Int.mul_emod, ih]
      decide
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · change ((3 : Int) ^ k - 1) % 2 = 0
    omega
  · intro hi
    have hq := hi.2.1
    change 1 = 0 at hq
    omega

theorem alias_congruence (k : Nat) (u : Int) :
    (2 * u + (aliasState k).c) % (3 : Int) ^ k =
      (2 * u - 1) % (3 : Int) ^ k := by
  simp only [aliasState]
  have he : 2 * u + ((3 : Int) ^ k - 1) = (2 * u - 1) + (3 : Int) ^ k := by omega
  rw [he, Int.add_emod]
  simp

theorem cube_lift (x m z : Int) (h : x + 1 = 3 * m * z) :
    x ^ 3 + 1 = 9 * m * (z * (3 * m * m * z * z - 3 * m * z + 1)) := by
  grind

theorem power_three_minus_one (n : Nat) :
    ∃ z : Int, (2 : Int) ^ (3 ^ n) + 1 = 3 ^ (n + 1) * z := by
  induction n with
  | zero => exact ⟨1, by decide⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * (3 * (3 : Int)^n * 3^n * z * z - 3 * 3^n * z + 1), ?_⟩
    rw [Nat.pow_succ, Int.pow_mul]
    have hs : (3 : Int)^(n+1) = 3 * 3^n := by rw [Int.pow_succ]; omega
    rw [hs] at hz
    have hn : (3 : Int)^(n+1+1) = 9 * 3^n := by
      rw [Int.pow_succ, hs]
      omega
    rw [hn]
    exact cube_lift _ _ _ hz

theorem rotation_alias_step (b : Nat) :
    advance (rotationState 1) (b + 1) b 1 = ⟨0, 1, (2 : Int) ^ b⟩ := by
  have hm : min (b + 1) (2 + b) = b + 1 := by omega
  have he : b + 1 + b - (b + 1) = b := by omega
  have hq : 2 + b - (b + 1) = 1 := by omega
  simp [advance, rotationState, hm, he, hq]

/-- The large aliases are reachable in one transition from the fixed
    target rotation, not merely from an enlarged auxiliary state space. -/
theorem rotation_reaches_alias (n : Nat) :
    Reach (rotationState 1) ⟨0, 1, (2 : Int) ^ (3 ^ n)⟩ := by
  have hb : 0 < (3 : Nat) ^ n := Nat.pow_pos (by decide)
  have h := Reach.next (Reach.refl (rotationState 1)) (3 ^ n + 1) (3 ^ n) 1
    (by omega) hb (by decide)
  rw [rotation_alias_step] at h
  exact h

theorem reachable_alias_congruence (n : Nat) (u : Int) :
    (2 * u + (2 : Int) ^ (3 ^ n)) % (3 : Int) ^ (n + 1) =
      (2 * u - 1) % (3 : Int) ^ (n + 1) := by
  obtain ⟨z, hz⟩ := power_three_minus_one n
  have he : 2 * u + (2 : Int) ^ (3 ^ n) =
      (2 * u - 1) + (3 : Int) ^ (n + 1) * z := by omega
  rw [he, Int.add_emod, Int.mul_emod]
  simp

end SyracuseCollision
