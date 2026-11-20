/-
  Exact arithmetic behind the profinite ergodicity note
  (docs/PROFINITE-ERGODICITY.md).  Standalone core Lean, no Mathlib,
  no native evaluation.

  The file checks the finite identities used by the written argument:
  residue-class transport of the shortcut map, the horizon bound, the
  quotient identity for low binary digits, the exact inverse branches, invariance of basins and predecessor sets, the
  translation produced by the two branch maps, and the critical
  second-moment identity.  The measure-theoretic statements (absolute continuity of
  the Syracuse law, the Liouville property, ergodicity) are written
  mathematics with an external analytic input and are NOT proved here.
-/

namespace ProfiniteErgodicity

/-- Shortcut Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterates of the shortcut map. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => iter t (T n)

/-- Number of odd inputs among the first `t` shortcut steps. -/
def odds : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, n => n % 2 + odds t (T n)

/-! ### One-step transport between residue classes -/

/-- An even class `c mod 2M` is carried bijectively, `k ↦ k`, onto the
    class `T c mod M`. -/
theorem even_class (M c k : Nat) (hc : c % 2 = 0) :
    T (c + 2 * M * k) = T c + M * k := by
  have h : 2 * M * k = 2 * (M * k) := by ac_rfl
  rw [h]
  generalize M * k = p
  unfold T
  repeat' split
  all_goals omega

/-- An odd class `c mod 2M` is carried bijectively, `k ↦ k`, onto the
    class `T c mod 3M`. -/
theorem odd_class (M c k : Nat) (hc : c % 2 = 1) :
    T (c + 2 * M * k) = T c + 3 * M * k := by
  have h : 2 * M * k = 2 * (M * k) := by ac_rfl
  have h3 : 3 * M * k = 3 * (M * k) := by ac_rfl
  rw [h, h3]
  generalize M * k = p
  unfold T
  repeat' split
  all_goals omega

theorem parity_class (M c k : Nat) : (c + 2 * M * k) % 2 = c % 2 := by
  have h : 2 * M * k = 2 * (M * k) := by ac_rfl
  rw [h]
  omega

/-! ### Inverse branches: every `m` has the even preimage `2m`; it has an
    odd preimage exactly when `m ≡ 2 (mod 3)`. -/

theorem even_preimage (m : Nat) : T (2 * m) = m := by
  unfold T
  split <;> omega

theorem odd_preimage (m : Nat) (hm : m % 3 = 2) :
    T ((2 * m - 1) / 3) = m ∧ ((2 * m - 1) / 3) % 2 = 1 := by
  have hp : ((2 * m - 1) / 3) % 2 = 1 := by omega
  refine ⟨?_, hp⟩
  unfold T
  split <;> omega

theorem preimage_classification (n m : Nat) (h : T n = m) :
    n = 2 * m ∨ (m % 3 = 2 ∧ n = (2 * m - 1) / 3) := by
  unfold T at h
  split at h <;> omega

/-! ### Multi-step transport

  A class modulo `2^t * M` is carried, with the same parameter `k`, onto a
  class modulo `3^j * M`, where `j` counts the odd steps of the base point.
  This is the exact identity behind the equality of relative densities of
  an invariant set in the two classes. -/

theorem iter_class (t : Nat) : ∀ M n k : Nat,
    iter t (n + 2 ^ t * M * k) = iter t n + 3 ^ odds t n * M * k ∧
    odds t (n + 2 ^ t * M * k) = odds t n := by
  induction t with
  | zero =>
    intro M n k
    simp [iter, odds]
  | succ t ih =>
    intro M n k
    have hs : 2 ^ (t + 1) * M * k = 2 * (2 ^ t * M) * k := by
      rw [Nat.pow_succ]; ac_rfl
    have hpar : (n + 2 ^ (t + 1) * M * k) % 2 = n % 2 := by
      rw [hs]; exact parity_class (2 ^ t * M) n k
    by_cases hn : n % 2 = 0
    · have hT : T (n + 2 ^ (t + 1) * M * k) = T n + 2 ^ t * M * k := by
        rw [hs]; exact even_class (2 ^ t * M) n k hn
      have h := ih M (T n) k
      constructor
      · simp only [iter, odds, hT, h.1, hn, Nat.zero_add]
      · simp only [odds, hT, h.2, hpar]
    · have hn1 : n % 2 = 1 := by omega
      have hT : T (n + 2 ^ (t + 1) * M * k) = T n + 2 ^ t * (3 * M) * k := by
        rw [hs, odd_class (2 ^ t * M) n k hn1]
        have : 3 * (2 ^ t * M) * k = 2 ^ t * (3 * M) * k := by ac_rfl
        rw [this]
      have h := ih (3 * M) (T n) k
      have hp : 3 ^ odds t (T n) * (3 * M) * k
          = 3 ^ (1 + odds t (T n)) * M * k := by
        rw [Nat.add_comm 1, Nat.pow_succ]; ac_rfl
      constructor
      · simp only [iter, odds, hT, h.1, hn1, hp]
      · simp only [odds, hT, h.2, hpar]

/-- After `t` steps the residue modulo `3^j` no longer depends on the
    digits of the start above `2^t`: the three-adic contraction. -/
theorem iter_residue (t n q : Nat) :
    iter t (n + 2 ^ t * q) % 3 ^ odds t n = iter t n % 3 ^ odds t n := by
  have h := (iter_class t 1 n q).1
  simp only [Nat.mul_one] at h
  rw [h, Nat.add_mul_mod_self_left]

/-! ### The horizon -/

/-- A start below `2^t * B` lands below `3^j * B` after `t` steps, where
    `j` is the number of odd steps. -/
theorem iter_bound (t : Nat) : ∀ n B : Nat,
    n < 2 ^ t * B → iter t n < 3 ^ odds t n * B := by
  induction t with
  | zero =>
    intro n B h
    simpa [iter, odds] using h
  | succ t ih =>
    intro n B h
    have hs : 2 ^ (t + 1) * B = 2 * (2 ^ t * B) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hs] at h
    by_cases hn : n % 2 = 0
    · have hT : T n < 2 ^ t * B := by
        unfold T
        rw [if_pos hn]
        omega
      have h1 := ih (T n) B hT
      simp only [iter, odds, hn, Nat.zero_add]
      exact h1
    · have hn1 : n % 2 = 1 := by omega
      have hT : T n < 2 ^ t * (3 * B) := by
        have h3 : 2 ^ t * (3 * B) = 3 * (2 ^ t * B) := by ac_rfl
        rw [h3]
        unfold T
        rw [if_neg hn]
        omega
      have h1 := ih (T n) (3 * B) hT
      have hp : 3 ^ odds t (T n) * (3 * B) = 3 ^ (1 + odds t (T n)) * B := by
        rw [Nat.add_comm 1, Nat.pow_succ]; ac_rfl
      simp only [iter, odds, hn1]
      rw [← hp]
      exact h1

/-- The horizon bound: a start below `2^t` lands below `3^j`. -/
theorem iter_horizon (t n : Nat) (h : n < 2 ^ t) :
    iter t n < 3 ^ odds t n := by
  have h1 := iter_bound t n 1 (by simpa using h)
  simpa using h1

/-- At the horizon the iterate of the small representative is the least
    non-negative residue, modulo `3^j`, of the iterate of every member of
    its class modulo `2^t`. -/
theorem iter_least_residue (t n q : Nat) (h : n < 2 ^ t) :
    iter t (n + 2 ^ t * q) % 3 ^ odds t n = iter t n := by
  rw [iter_residue]
  exact Nat.mod_eq_of_lt (iter_horizon t n h)

/-- Low binary digits of a least residue are read from a quotient: if
    `2^L * z = r + q * c` with `r < q`, then `c` is the quotient of
    `2^L * z` by `q`, and `r + q * c` vanishes modulo `2^L`. -/
theorem low_digits_from_quotient (L z r q c : Nat) (hr : r < q)
    (h : 2 ^ L * z = r + q * c) :
    2 ^ L * z / q = c ∧ (r + q * c) % 2 ^ L = 0 := by
  constructor
  · rw [h, Nat.add_mul_div_left r c (by omega : 0 < q), Nat.div_eq_of_lt hr,
      Nat.zero_add]
  · rw [← h]
    exact Nat.mul_mod_right _ _

/-- Successive Syracuse preimages differ by the map `x ↦ 4 * x + 1`:
    if `2^a * y = 3 * x + 1`, then `2^(a+2) * y = 3 * (4 * x + 1) + 1`. -/
theorem syracuse_preimage_shift (a y x : Nat) (h : 2 ^ a * y = 3 * x + 1) :
    2 ^ (a + 2) * y = 3 * (4 * x + 1) + 1 := by
  have hp : 2 ^ (a + 2) * y = 4 * (2 ^ a * y) := by
    rw [Nat.pow_add]
    have h4 : (2 : Nat) ^ 2 = 4 := by decide
    rw [h4]
    ac_rfl
  rw [hp, h]
  omega

/-! ### Invariant predicates -/

theorem invariant_iter (E : Nat → Prop) (hE : ∀ n, E (T n) ↔ E n) :
    ∀ t n, E (iter t n) ↔ E n := by
  intro t
  induction t with
  | zero => intro n; simp [iter]
  | succ t ih => intro n; simp only [iter]; rw [ih (T n), hE n]

/-- Membership of a `T`-invariant predicate is transported pointwise
    between a class modulo `2^t * M` and its image class modulo
    `3^j * M`.  Counting `k` in an initial segment on both sides gives the
    exact finite counting identity used in the density argument. -/
theorem invariant_transport (E : Nat → Prop) (hE : ∀ n, E (T n) ↔ E n)
    (t M n k : Nat) :
    E (n + 2 ^ t * M * k) ↔ E (iter t n + 3 ^ odds t n * M * k) := by
  rw [← (iter_class t M n k).1]
  exact (invariant_iter E hE t _).symm

/-- The set of starts reaching one is invariant in both directions. -/
theorem basin_invariant (n : Nat) :
    (∃ s, iter s (T n) = 1) ↔ (∃ s, iter s n = 1) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s + 1, by simpa [iter] using hs⟩
  · rintro ⟨s, hs⟩
    cases s with
    | zero =>
      have h1 : n = 1 := by simpa [iter] using hs
      refine ⟨1, ?_⟩
      subst h1
      decide
    | succ s => exact ⟨s, by simpa [iter] using hs⟩

theorem basin_transport (t M n k : Nat) :
    (∃ s, iter s (n + 2 ^ t * M * k) = 1) ↔
    (∃ s, iter s (iter t n + 3 ^ odds t n * M * k) = 1) :=
  invariant_transport (fun x => ∃ s, iter s x = 1) basin_invariant t M n k

/-- A predecessor set is invariant except at its own target. -/
theorem predecessor_invariant (a n : Nat) (hn : n ≠ a) :
    (∃ s, iter s (T n) = a) ↔ (∃ s, iter s n = a) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s + 1, by simpa [iter] using hs⟩
  · rintro ⟨s, hs⟩
    cases s with
    | zero => exact absurd (by simpa [iter] using hs) hn
    | succ s => exact ⟨s, by simpa [iter] using hs⟩

/-! ### The translation generated by the two branches

  With `A0 y = y/2` and `A1 y = (3y+1)/2`, one has
  `A1 (A0 y) = A0 (A1 y) + 1/4`.  The integer shadow and the form modulo
  an odd modulus (with `h` an inverse of two) are both exact. -/

theorem branch_translation_integer (a : Nat) :
    iter 2 (4 * a + 2) = iter 2 (4 * a + 1) + 1 := by
  have h0 : T (4 * a + 2) = 2 * a + 1 := by unfold T; split <;> omega
  have h1 : T (2 * a + 1) = 3 * a + 2 := by unfold T; split <;> omega
  have h2 : T (4 * a + 1) = 6 * a + 2 := by unfold T; split <;> omega
  have h3 : T (6 * a + 2) = 3 * a + 1 := by unfold T; split <;> omega
  simp only [iter, h0, h1, h2, h3]

/-- Modulo `M`, with `2h = 1 + M q`: the composite `A1 ∘ A0` equals
    `A0 ∘ A1` followed by translation by `h * h` (that is, by `1/4`),
    up to the explicit multiple `M * (q * h)` of the modulus. -/
theorem branch_translation_modular (M h q y : Nat) (hh : 2 * h = 1 + M * q) :
    h * (h * (3 * y + 1)) + h * h = h * (3 * (h * y) + 1) + M * (q * h) := by
  have e : h * h + h * h = h + M * (q * h) := by
    have e1 : h * h + h * h = h * (2 * h) := by
      rw [Nat.two_mul, Nat.mul_add]
    rw [e1, hh, Nat.mul_add, Nat.mul_one]
    have e2 : h * (M * q) = M * (q * h) := by ac_rfl
    rw [e2]
  have l : h * (h * (3 * y + 1)) = h * (h * (3 * y)) + h * h := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have r : h * (3 * (h * y) + 1) = h * (h * (3 * y)) + h := by
    rw [Nat.mul_add, Nat.mul_one]
    have : h * (3 * (h * y)) = h * (h * (3 * y)) := by ac_rfl
    rw [this]
  rw [l, r]
  omega

/-! ### The critical second-moment identity

  Summing `3^(number of odd letters)` over all parity words of length `t`
  gives exactly `4^t`.  Equivalently the diagonal part of the squared
  `L^2` norm of the time-`t` density equals one for every `t`. -/

def words : Nat → List (List Bool)
  | 0 => [[]]
  | t + 1 => (words t).map (fun w => false :: w) ++ (words t).map (fun w => true :: w)

def weight (w : List Bool) : Nat := 3 ^ w.count true

def weightSum (t : Nat) : Nat := ((words t).map weight).sum

theorem sum_map_mul (c : Nat) (f : List Bool → Nat) :
    ∀ l : List (List Bool), (l.map (fun w => c * f w)).sum = c * (l.map f).sum
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul c f l, Nat.mul_add]

theorem weight_false (w : List Bool) : weight (false :: w) = weight w := by
  simp [weight]

theorem weight_true (w : List Bool) : weight (true :: w) = 3 * weight w := by
  simp [weight, Nat.pow_succ, Nat.mul_comm]

theorem words_length (t : Nat) : (words t).length = 2 ^ t := by
  induction t with
  | zero => simp [words]
  | succ t ih =>
    simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem weightSum_eq (t : Nat) : weightSum t = 4 ^ t := by
  induction t with
  | zero => simp [weightSum, words, weight]
  | succ t ih =>
    have hf : ((words t).map (fun w => false :: w)).map weight
        = (words t).map weight := by
      rw [List.map_map]
      apply List.map_congr_left
      intro w _
      exact weight_false w
    have ht : ((words t).map (fun w => true :: w)).map weight
        = (words t).map (fun w => 3 * weight w) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro w _
      exact weight_true w
    unfold weightSum at ih ⊢
    simp only [words, List.map_append, List.sum_append, hf, ht,
      sum_map_mul 3 weight, ih, Nat.pow_succ]
    omega

end ProfiniteErgodicity
