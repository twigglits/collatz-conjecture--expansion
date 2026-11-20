/-
  Finite arithmetic for the conditioned Fourier obstruction.
  The probability estimates and complex characteristic functions remain
  written mathematics. No infinite Collatz convergence claim is made.
-/
import SyracuseEnergy

namespace ConditionalFourier

def falling (a : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => falling a r * (a - r)

theorem tail_factor_cross (k D r : Nat) (hk : k ≤ D) (_hr : r ≤ k) :
    (k - r) * D ≤ k * (D - r) := by
  have h3 := Nat.mul_le_mul_left r hk
  rw [Nat.mul_comm r k] at h3
  rw [Nat.sub_mul, Nat.mul_sub]
  omega

/-- Sampling the excess without replacement has no larger joint tails
    than the geometric comparison: cleared denominators. -/
theorem falling_ratio (k D r : Nat) (hk : k ≤ D) (hr : r ≤ k + 1) :
    falling k r * D ^ r ≤ falling D r * k ^ r := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    have hir := ih (by omega)
    have hc := tail_factor_cross k D r hk (by omega)
    have hm := Nat.mul_le_mul hir hc
    simpa only [falling, Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using hm

theorem total_ge_length (w : List Nat) (hw : SyracuseEnergy.Positive w) :
    w.length ≤ SyracuseEnergy.total w := by
  induction w with
  | nil => simp [SyracuseEnergy.total]
  | cons a w ih =>
    have ha := hw a (by simp)
    have hp : SyracuseEnergy.Positive w := by
      intro x hx; exact hw x (by simp [hx])
    have ht := ih hp
    simp only [SyracuseEnergy.total, List.length_cons]
    omega

/-- The real normalized affine numerator is at least 1-(2/3)^n. -/
theorem numerator_baseline (w : List Nat) (hw : SyracuseEnergy.Positive w) :
    3 ^ w.length ≤ SyracuseEnergy.numerator w + 2 ^ w.length := by
  induction w with
  | nil => simp [SyracuseEnergy.numerator]
  | cons a w ih =>
    have ha := hw a (by simp)
    have hp : SyracuseEnergy.Positive w := by
      intro x hx; exact hw x (by simp [hx])
    have hb := ih hp
    have hpow : 2 ≤ 2 ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hm := Nat.mul_le_mul_right (SyracuseEnergy.numerator w) hpow
    simp only [List.length_cons, SyracuseEnergy.numerator, Nat.pow_succ]
    omega

/-- The character at the primitive frequency 2^t reads the integer B. -/
theorem phase_congruence (q t x y B : Nat)
    (h : 2 ^ t * y = q * x + B) :
    (2 ^ t * y) % q = B % q := by
  rw [h, Nat.add_mod]
  simp

/-- A multiplier at least one prevents descent at the corresponding
    odd endpoint; the affine correction is nonnegative. -/
theorem endpoint_not_below (n t x y B : Nat)
    (ha : 2 ^ t * y = 3 ^ n * x + B) (hc : 2 ^ t ≤ 3 ^ n) :
    x ≤ y := by
  have hm := Nat.mul_le_mul_right x hc
  have hxy : 2 ^ t * x ≤ 2 ^ t * y := by omega
  exact Nat.le_of_mul_le_mul_left hxy (Nat.pow_pos (by decide : 0 < 2))

theorem small_excess_denominator (n k : Nat) (hn : 16 ≤ n)
    (hk : 128 * k ≤ n - 1) :
    0 < n - 3 * k - 1 ∧ 125 * k ≤ n - 3 * k - 1 := by omega

theorem baseline_tail (n : Nat) (hn : 16 ≤ n) :
    512 * 2 ^ n < 3 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb : 512 * 2 ^ 16 < 3 ^ 16 := by decide
  have hm := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ r)
  have hp : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  have hq := Nat.mul_le_mul_left (3 ^ 16) hp
  have hh := Nat.lt_of_lt_of_le hm hq
  simpa only [Nat.pow_add, Nat.mul_assoc] using hh

/-- Common denominator 125*512: surviving mass exceeds 5 times the
    Lipschitz phase error, yielding a Fourier modulus above 4/5. -/
theorem probability_margin :
    0 < 125 * 512 - 18 * 512 - 6 * 125 ∧
    5 * 7 * (2 * 512 + 2 * 125) < 125 * 512 - 18 * 512 - 6 * 125 := by
  decide

end ConditionalFourier
