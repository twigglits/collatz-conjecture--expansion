/-
  Finite arithmetic for correction tails on coefficient-record words.
  Probability, square roots, exponential moments, mixing and Lp limits
  are written arguments in docs/RECORD-CORRECTION-TAIL.md.
  This module does not prove the Collatz conjecture.
-/
namespace RecordCorrectionTail

/-- Denominator-cleared bound for the rational envelope of a square root. -/
theorem square_root_envelope (n t : Nat) :
    48 ^ n * 49 ^ t ≤ 49 ^ n * 50 ^ t := by
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) n)
    (Nat.pow_le_pow_left (by decide) t)

theorem geometric_letter_mass :
    (7 / 4 : Rat) * (5 / 14) / (1 - 5 / 14) = 35 / 36 := by grind

theorem lyapunov_factor (v : Rat) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    (1 + v / 71) * (1 + v) ≤ 1 + (73 / 71) * v := by
  have hs := Rat.mul_le_mul_of_nonneg_left h1 hv
  grind

theorem lyapunov_budget (v : Rat) (hv : 0 ≤ v) :
    (73 / 71 : Rat) * (35 / 36) * v ≤ v := by grind

def branchMass (xs : List (Rat × Rat × Rat)) : Rat :=
  (xs.map (fun b => b.1)).sum
def branchPotential (xs : List (Rat × Rat × Rat)) : Rat :=
  (xs.map (fun b => b.1 * b.2.1)).sum
def branchValue (xs : List (Rat × Rat × Rat)) : Rat :=
  (xs.map (fun b => b.1 * b.2.2)).sum

theorem branch_pointwise (xs : List (Rat × Rat × Rat))
    (h : ∀ b ∈ xs, 0 ≤ b.1 ∧ b.2.2 ≤ 1 + (73 / 71) * b.2.1) :
    branchValue xs ≤ branchMass xs + (73 / 71) * branchPotential xs := by
  induction xs with
  | nil => simp [branchValue, branchMass, branchPotential]; grind
  | cons b bs ih =>
    have hb := h b (by simp)
    have hh := Rat.mul_le_mul_of_nonneg_left hb.2 hb.1
    have ht := ih (by intro c hc; exact h c (by simp [hc]))
    simp only [branchValue, branchMass, branchPotential,
      List.map_cons, List.sum_cons] at *
    grind

theorem branch_budget (xs : List (Rat × Rat × Rat)) (v : Rat)
    (hv : 0 ≤ v) (hm : branchMass xs ≤ 1)
    (hp : branchPotential xs ≤ (35 / 36) * v)
    (h : ∀ b ∈ xs, 0 ≤ b.1 ∧ b.2.2 ≤ 1 + (73 / 71) * b.2.1) :
    branchValue xs ≤ 1 + v := by
  have h1 := branch_pointwise xs h
  have h2 := Rat.mul_le_mul_of_nonneg_left hp (by grind : (0 : Rat) ≤ 73 / 71)
  have h3 := lyapunov_budget v hv
  grind

def iterate (K : (Nat → Rat) → Nat → Rat) (f : Nat → Rat) : Nat → Nat → Rat
  | 0 => f
  | n + 1 => K (iterate K f n)

/-- Finite expectation iteration: the hypotheses expose the monotonicity
    and one-step bound which the written probability argument supplies. -/
theorem supersolution_iteration (K : (Nat → Rat) → Nat → Rat)
    (f V : Nat → Rat)
    (hm : ∀ g h, (∀ x, g x ≤ h x) → ∀ x, K g x ≤ K h x)
    (hf : ∀ x, f x ≤ V x) (hs : ∀ x, K V x ≤ V x) (n x : Nat) :
    iterate K f n x ≤ V x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact Rat.le_trans (hm _ _ ih x) (hs x)

def geometricPrefix (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geometricPrefix q n + q ^ (n + 1)

theorem geometric_prefix_identity (q : Rat) (n : Nat) :
    (1 - q) * geometricPrefix q n = q - q ^ (n + 1) := by
  induction n with
  | zero => simp [geometricPrefix]; grind
  | succ n ih =>
    simp only [geometricPrefix, Rat.pow_succ]
    simp only [Rat.pow_succ] at ih
    grind

theorem tail_constant : (35 / 36 : Rat) / (1 - 35 / 36) = 35 := by grind

theorem positive_seed : 245 * 5 ^ 16 < 2 * 7 ^ 16 := by decide

theorem ranked_low_cap (f : Nat → Nat) (M Q B : Nat)
    (hr : ∀ i, i < M → i * Q ≤ f i)
    (hb : ∀ i, i < M → f i ≤ B) : Q * M ≤ Q + B := by
  cases M with
  | zero => simp
  | succ M =>
    have h1 := hr M (by omega)
    have h2 := hb M (by omega)
    rw [Nat.mul_comm M Q] at h1
    rw [Nat.mul_succ]
    omega

/-- An exact affine chain descends strictly once its additive correction
    is smaller than the contraction margin times the endpoint. -/
theorem strict_record_from_margin (p q x y b : Nat)
    (_hp : 0 < p) (hpq : p < q) (h : q * y = p * x + b)
    (hb : b < (q - p) * y) : y < x := by
  have he : q * y = p * y + (q - p) * y := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have hh : p * y < p * x := by omega
  exact Nat.lt_of_mul_lt_mul_left hh

theorem small_prefix_margin (p q P : Nat) (hP : 1 ≤ P)
    (hp : p ≤ P) (hpq : p < q) :
    q ≤ 2 * P * (q - p) := by
  by_cases h : q ≤ 2 * p
  · have hh := Nat.mul_le_mul_left (2 * P) (show 1 ≤ q - p by omega)
    simp only [Nat.mul_one] at hh
    omega
  · have hh := Nat.mul_le_mul_right (q - p) (show 2 ≤ 2 * P by omega)
    exact Nat.le_trans (by omega : q ≤ 2 * (q - p)) hh

theorem large_gap_margin (p q : Nat) (h : 2 * p ≤ q) :
    q ≤ 2 * (q - p) := by omega

theorem record_from_coarse_bounds (p q x y b n L : Nat)
    (hp : 0 < p) (hpq : p < q) (h : q * y = p * x + b)
    (hmargin : q ≤ L * (q - p)) (hc : b ≤ n * q) (hy : n * L < y) :
    y < x := by
  have h1 := Nat.mul_le_mul_left n hmargin
  have h2 := Nat.mul_lt_mul_of_pos_right hy (show 0 < q - p by omega)
  have hb : b < (q - p) * y := by
    have he1 : n * (L * (q - p)) = (n * L) * (q - p) := by ac_rfl
    have he2 : y * (q - p) = (q - p) * y := by ac_rfl
    rw [he1] at h1
    rw [he2] at h2
    omega
  exact strict_record_from_margin p q x y b hp hpq h hb

end RecordCorrectionTail
