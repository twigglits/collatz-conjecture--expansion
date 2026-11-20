/-
  First coefficient drops and actual descent. Generic soundness is kernel
  proved. The two explicit finite certificates use native evaluation,
  separately trusting Lean's compiler/runtime. No universal convergence
  or assertion that every source has a coefficient drop is made.
-/
import CollatzAffine

namespace CoefficientStopping
open CollatzAffine

def GoodBefore (k n : Nat) : Prop :=
  ∀ i, i < k → 2 ^ i ≤ 3 ^ wt i n

theorem orbit_snoc (k n : Nat) : orbit (k + 1) n = U (orbit k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simpa only [orbit] using ih (U n)

theorem weight_snoc (k n : Nat) : wt (k + 1) n = wt k n + orbit k n % 2 := by
  induction k generalizing n with
  | zero => simp [wt, orbit]
  | succ k ih =>
    change n % 2 + wt (k + 1) (U n) =
      (n % 2 + wt k (U n)) + orbit k (U n) % 2
    rw [ih, Nat.add_assoc]

theorem weight_le (k n : Nat) : wt k n ≤ k := by
  induction k generalizing n with
  | zero => simp [wt]
  | succ k ih => have h := ih (U n); simp only [wt]; omega

theorem shortcut_exact (x : Nat) : 2 * U x = 3 ^ (x % 2) * x + x % 2 := by
  by_cases h : x % 2 = 1
  · simp only [U, h, if_true, Nat.pow_one]; omega
  · have he : x % 2 = 0 := by omega
    simp only [U, he, Nat.zero_ne_one, if_false, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    omega

theorem numerator_snoc (k n : Nat) :
    numerator (k + 1) n = 3 ^ (orbit k n % 2) * numerator k n +
      2 ^ k * (orbit k n % 2) := by
  have h := orbit_equation (k + 1) n
  have h0 := orbit_equation k n
  have hs := shortcut_exact (orbit k n)
  have hh : 2 ^ (k + 1) * orbit (k + 1) n =
      3 ^ wt (k + 1) n * n +
        (3 ^ (orbit k n % 2) * numerator k n + 2 ^ k * (orbit k n % 2)) := by
    rw [orbit_snoc, Nat.pow_succ, Nat.mul_assoc, hs, Nat.mul_add]
    rw [Nat.mul_left_comm (2 ^ k) (3 ^ (orbit k n % 2)), h0,
      Nat.mul_add, weight_snoc, Nat.pow_add]
    ac_rfl
  omega

/-- Each odd increment contributes at most one third to B/3^j before
    the first coefficient drop. This is an all-prefix theorem. -/
theorem first_drop_numerator (k n : Nat) (hg : GoodBefore k n) :
    3 * numerator k n ≤ wt k n * 3 ^ wt k n := by
  induction k with
  | zero => simp [numerator, wt, orbit]
  | succ k ih =>
    have hb := ih (by intro i hi; exact hg i (by omega))
    have hc := hg k (by omega)
    by_cases hp : orbit k n % 2 = 0
    · simpa only [numerator_snoc, weight_snoc, hp, Nat.pow_zero,
        Nat.one_mul, Nat.mul_zero, Nat.add_zero] using hb
    · have hp1 : orbit k n % 2 = 1 := by omega
      rw [numerator_snoc, weight_snoc, hp1, Nat.pow_one, Nat.mul_one,
        Nat.pow_succ, Nat.add_mul, Nat.one_mul]
      have hm := Nat.mul_le_mul_left 3 hb
      have he : (wt k n * 3 ^ wt k n) * 3 = wt k n * (3 ^ wt k n * 3) := by ac_rfl
      omega

/-- A failure of actual descent at the first coefficient drop has a
    bounded starting value. No assumption about later iterates is used. -/
theorem first_drop_obstruction (k n : Nat) (hg : GoodBefore k n)
    (_hd : 3 ^ wt k n < 2 ^ k) (hn : n ≤ orbit k n) :
    3 * (2 ^ k - 3 ^ wt k n) * n ≤ wt k n * 3 ^ wt k n := by
  have he := orbit_equation k n
  have hb := first_drop_numerator k n hg
  have hm := Nat.mul_le_mul_left (2 ^ k) hn
  have hdif : (2 ^ k - 3 ^ wt k n) * n ≤ numerator k n := by
    rw [Nat.sub_mul]; omega
  have h3 := Nat.mul_le_mul_left 3 hdif
  simpa only [Nat.mul_assoc] using Nat.le_trans h3 hb

theorem failure_small (C k n : Nat) (hg : GoodBefore k n)
    (hd : 3 ^ wt k n < 2 ^ k) (hn : n ≤ orbit k n)
    (hc : wt k n * 3 ^ wt k n < 3 * (C + 1) * (2 ^ k - 3 ^ wt k n)) :
    n ≤ C := by
  have h := Nat.lt_of_le_of_lt (first_drop_obstruction k n hg hd hn) hc
  have he : 3 * (C + 1) * (2 ^ k - 3 ^ wt k n) =
      3 * (2 ^ k - 3 ^ wt k n) * (C + 1) := by ac_rfl
  rw [he] at h
  have hh := Nat.lt_of_mul_lt_mul_left h
  omega

/-! A linear-time sweep through the nearest smaller power of three. -/

def cutoffScan (C : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, p, q, j =>
      (j * q < 3 * (C + 1) * (p - q)) &&
        if 3 * q < 2 * p then cutoffScan C fuel (2 * p) (3 * q) (j + 1)
        else cutoffScan C fuel (2 * p) q j

theorem current_cutoff (C p j a : Nat) (hp : p ≤ 3 ^ (j + 1))
    (ha : 3 ^ a < p)
    (hc : j * 3 ^ j < 3 * (C + 1) * (p - 3 ^ j)) :
    a * 3 ^ a < 3 * (C + 1) * (p - 3 ^ a) := by
  have haj : a ≤ j := by
    by_cases h : a ≤ j
    · exact h
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j + 1 ≤ a)
      omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) haj
  have hm := Nat.mul_le_mul haj hpow
  have he := Nat.mul_le_mul_left (3 * (C + 1)) (by omega : p - 3 ^ j ≤ p - 3 ^ a)
  exact Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le hc he)

theorem cutoffScan_sound (C fuel p q j : Nat)
    (hq : q = 3 ^ j) (hlo : q < p) (hhi : p ≤ 3 * q)
    (hc : cutoffScan C fuel p q j = true) :
    ∀ i, i < fuel → ∀ a, 3 ^ a < 2 ^ i * p →
      a * 3 ^ a < 3 * (C + 1) * (2 ^ i * p - 3 ^ a) := by
  induction fuel generalizing p q j with
  | zero => intro i hi; omega
  | succ fuel ih =>
    simp only [cutoffScan, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro i hi a ha
    cases i with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at ha ⊢
      exact current_cutoff C p j a
        (by simpa only [Nat.pow_succ, hq, Nat.mul_comm] using hhi) ha
        (by simpa only [hq] using hc.1)
    | succ i =>
      have hi' : i < fuel := by omega
      have hp : 2 ^ (i + 1) * p = 2 ^ i * (2 * p) := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hp] at ha ⊢
      by_cases hb : 3 * q < 2 * p
      · have hc' := hc.2
        rw [if_pos hb] at hc'
        apply ih (2 * p) (3 * q) (j + 1) _ hb (by omega) hc' i hi' a ha
        rw [hq, Nat.pow_succ, Nat.mul_comm]
      · have hc' := hc.2
        rw [if_neg hb] at hc'
        exact ih (2 * p) q j hq (by omega) (by omega) hc' i hi' a ha

theorem cutoff_all (C H : Nat) (hc : cutoffScan C H 2 1 0 = true)
    (k a : Nat) (hk : k ≤ H) (ha : 3 ^ a < 2 ^ k) :
    a * 3 ^ a < 3 * (C + 1) * (2 ^ k - 3 ^ a) := by
  cases k with
  | zero => simp at ha
  | succ k =>
    have h := cutoffScan_sound C H 2 1 0 rfl (by decide) (by decide) hc k (by omega) a
    simpa only [Nat.pow_succ] using h (by simpa only [Nat.pow_succ] using ha)

/-! A finite first-drop check. A zero fuel return is failure, never success. -/

def scanCST (base : Nat) (x p q : Nat) : Nat → Bool
  | 0 => if p < q then decide (x < base) else false
  | fuel + 1 =>
      if p < q then decide (x < base)
      else scanCST base (U x) (p * 3 ^ (x % 2)) (2 * q) fuel

theorem scanCST_sound (base x p q fuel k : Nat)
    (hc : scanCST base x p q fuel = true) (hk : k ≤ fuel)
    (hg : ∀ i, i < k → q * 2 ^ i ≤ p * 3 ^ wt i x)
    (hd : p * 3 ^ wt k x < q * 2 ^ k) : orbit k x < base := by
  induction k generalizing x p q fuel with
  | zero =>
    simp only [wt, Nat.pow_zero, Nat.mul_one] at hd
    cases fuel <;> simpa only [scanCST, if_pos hd, decide_eq_true_eq, orbit] using hc
  | succ k ih =>
    have hqp := hg 0 (by omega)
    simp only [wt, Nat.pow_zero, Nat.mul_one] at hqp
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [scanCST, if_neg (by omega : ¬p < q)] at hc
      apply ih (U x) (p * 3 ^ (x % 2)) (2 * q) fuel hc (by omega)
      · intro i hi
        have h := hg (i + 1) (by omega)
        simpa only [wt, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using h
      · simpa only [wt, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using hd

def rangeCST (fuel : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | start, count + 1 => scanCST start start 1 1 fuel && rangeCST fuel (start + 1) count

theorem rangeCST_at (fuel start count n : Nat)
    (hc : rangeCST fuel start count = true) (hlo : start ≤ n) (hhi : n < start + count) :
    scanCST n n 1 1 fuel = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [rangeCST, Bool.and_eq_true] at hc
    by_cases h : n = start
    · simpa only [h] using hc.1
    · exact ih (start + 1) hc.2 (by omega) (by omega)

/-- A successful first-drop scan can be used with any larger horizon:
    after its certified first drop there can be no different first drop. -/
theorem scanCST_first (base x p q fuel : Nat)
    (hc : scanCST base x p q fuel = true) :
    ∃ k, k ≤ fuel ∧ p * 3 ^ wt k x < q * 2 ^ k ∧
      (∀ i, i < k → q * 2 ^ i ≤ p * 3 ^ wt i x) := by
  induction fuel generalizing x p q with
  | zero =>
    simp only [scanCST] at hc
    split at hc
    · rename_i hd; exact ⟨0, by omega, by simpa [wt] using hd, by intro i hi; omega⟩
    · contradiction
  | succ fuel ih =>
    simp only [scanCST] at hc
    split at hc
    · rename_i hd; exact ⟨0, by omega, by simpa [wt] using hd, by intro i hi; omega⟩
    · rename_i hn
      obtain ⟨k, hk, hd, hg⟩ := ih (U x) (p * 3 ^ (x % 2)) (2 * q) hc
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · simpa only [wt, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using hd
      · intro i hi
        cases i with
        | zero => simpa only [wt, Nat.pow_zero, Nat.mul_one] using Nat.le_of_not_gt hn
        | succ i =>
          have h := hg i (by omega)
          simpa only [wt, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc,
            Nat.mul_comm, Nat.mul_left_comm] using h

theorem checked_first_drop (n fuel k : Nat) (hc : scanCST n n 1 1 fuel = true)
    (hg : GoodBefore k n) (hd : 3 ^ wt k n < 2 ^ k) : orbit k n < n := by
  obtain ⟨r, hr, hrd, hrg⟩ := scanCST_first n n 1 1 fuel hc
  simp only [Nat.one_mul] at hrd hrg
  have heq : r = k := by
    have h1 := hg r
    have h2 := hrg k
    omega
  subst r
  exact scanCST_sound n n 1 1 fuel k hc hr
    (by simpa only [Nat.one_mul, GoodBefore] using hg) (by simpa only [Nat.one_mul] using hd)

theorem bounded_CST (C H fuel : Nat)
    (hcut : cutoffScan C H 2 1 0 = true)
    (hsmall : rangeCST fuel 2 (C - 1) = true)
    (n k : Nat) (hn : 1 < n) (hk : k ≤ H)
    (hg : GoodBefore k n) (hd : 3 ^ wt k n < 2 ^ k) : orbit k n < n := by
  by_cases h : n ≤ C
  · have hc := rangeCST_at fuel 2 (C - 1) n hsmall (by omega) (by omega)
    exact checked_first_drop n fuel k hc hg hd
  · by_cases hf : orbit k n < n
    · exact hf
    · have hc := cutoff_all C H hcut k (wt k n) hk hd
      have hs := failure_small C k n hg hd (by omega) hc
      omega

theorem survival_equivalence (C H fuel : Nat)
    (hcut : cutoffScan C H 2 1 0 = true)
    (hsmall : rangeCST fuel 2 (C - 1) = true)
    (n s : Nat) (hn : 1 < n) (hs : s ≤ H) :
    (∀ i, i ≤ s → n ≤ orbit i n) ↔ (∀ i, i ≤ s → 2 ^ i ≤ 3 ^ wt i n) := by
  constructor
  · intro ha
    have hh : ∀ k, k ≤ s → 2 ^ k ≤ 3 ^ wt k n := by
      intro k hk
      induction k using Nat.strongRecOn with
      | ind k ih =>
        by_cases hd : 2 ^ k ≤ 3 ^ wt k n
        · exact hd
        · have hg : GoodBefore k n := by intro i hi; exact ih i hi (by omega)
          have h := bounded_CST C H fuel hcut hsmall n k hn (by omega) hg (by omega)
          have h0 := ha k hk
          omega
    exact hh
  · intro hc i hi
    by_cases hd : n ≤ orbit i n
    · exact hd
    · have h := descent_requires_slope_drop (by omega : orbit i n < n)
      have h0 := hc i hi
      omega

/- The finite computations below are not kernel-only proofs. -/
set_option maxRecDepth 1000000 in
theorem cutoff_19456 : cutoffScan 13814799 19456 2 1 0 = true := by native_decide

set_option maxRecDepth 1000000 in
theorem small_13814799 : rangeCST 1024 2 13814798 = true := by native_decide

theorem CST_through_19456 (n k : Nat) (hn : 1 < n) (hk : k ≤ 19456)
    (hg : GoodBefore k n) (hd : 3 ^ wt k n < 2 ^ k) : orbit k n < n :=
  bounded_CST 13814799 19456 1024 cutoff_19456 small_13814799 n k hn hk hg hd

theorem survivors_through_19456 (n s : Nat) (hn : 1 < n) (hs : s ≤ 19456) :
    (∀ i, i ≤ s → n ≤ orbit i n) ↔ (∀ i, i ≤ s → 2 ^ i ≤ 3 ^ wt i n) :=
  survival_equivalence 13814799 19456 1024 cutoff_19456 small_13814799 n s hn hs

end CoefficientStopping
