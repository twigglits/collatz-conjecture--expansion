/-
  Actual finite-prefix descent and arithmetic for a record-endpoint
  waiting-time law. The probability, mixing and limits remain written.
  No universal occurrence of a next record is proved.
-/
import CollatzAffine

namespace RecordWaitingLaw
open CollatzAffine

theorem weight_bound (t y : Nat) : wt t y ≤ t := by
  induction t generalizing y with
  | zero => simp [wt]
  | succ t ih =>
    have hh := ih (U y)
    simp only [wt]
    omega

theorem shortcut_identity (y : Nat) :
    2 * U y = 3 ^ (y % 2) * y + y % 2 := by
  by_cases h : y % 2 = 1
  · simp only [U, h, if_true, Nat.pow_one]; omega
  · have he : y % 2 = 0 := by omega
    simp only [U, he, Nat.zero_ne_one, if_false, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    omega

theorem numerator_head (t y : Nat) :
    numerator (t + 1) y = 2 * numerator t (U y) +
      (y % 2) * 3 ^ wt t (U y) := by
  have h := orbit_equation (t + 1) y
  have ht := orbit_equation t (U y)
  have hs := shortcut_identity y
  simp only [orbit, wt, Nat.pow_add, Nat.pow_succ] at h
  have he := congrArg (fun x => 3 ^ wt t (U y) * x) hs
  grind

/-- The all-odd word bounds the additive numerator for every actual word. -/
theorem numerator_bound (t y : Nat) : numerator t y + 2 ^ t ≤ 3 ^ t := by
  induction t generalizing y with
  | zero => simp [numerator, wt, orbit]
  | succ t ih =>
    have h := ih (U y)
    have hp : 3 ^ wt t (U y) ≤ 3 ^ t :=
      Nat.pow_le_pow_right (by decide) (weight_bound t (U y))
    have hb : y % 2 ≤ 1 := by omega
    have hm := Nat.mul_le_mul_right (3 ^ wt t (U y)) hb
    simp only [numerator_head, Nat.pow_succ]
    simp only [Nat.one_mul] at hm
    omega

theorem large_start_descent_iff (H t y : Nat) (ht : t ≤ H) (hy : 3 ^ H < y) :
    orbit t y < y ↔ 3 ^ wt t y < 2 ^ t := by
  constructor
  · exact descent_requires_slope_drop
  · intro hd
    have hp : 3 ^ t ≤ 3 ^ H := Nat.pow_le_pow_right (by decide) ht
    have hn := numerator_bound t y
    have hnum : numerator t y ≤ 3 ^ t :=
      Nat.le_trans (Nat.le_add_right _ _) hn
    have hsmall : numerator t y < y := Nat.lt_of_le_of_lt (Nat.le_trans hnum hp) hy
    have hgap : 1 ≤ 2 ^ t - 3 ^ wt t y := by omega
    have hm := Nat.mul_le_mul_right y hgap
    simp only [Nat.one_mul] at hm
    exact (scaled_descent_iff (Nat.pow_pos (by decide)) (by omega)
      (orbit_equation t y)).mpr (by omega)

def firstHit (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | H + 1 => match firstHit test H with
      | some t => some t
      | none => if test (H + 1) then some (H + 1) else none

theorem first_hit_congr (f g : Nat → Bool) (H : Nat)
    (h : ∀ t, t ≤ H → f t = g t) : firstHit f H = firstHit g H := by
  induction H with
  | zero => simp only [firstHit, h 0 (by omega)]
  | succ H ih =>
    have hh := ih (by intro t ht; exact h t (by omega))
    simp only [firstHit, hh, h (H + 1) (by omega)]

theorem truncated_wait_agreement (H y : Nat) (hy : 3 ^ H < y) :
    firstHit (fun t => decide (orbit t y < y)) H =
      firstHit (fun t => decide (3 ^ wt t y < 2 ^ t)) H := by
  apply first_hit_congr
  intro t ht
  simp only [large_start_descent_iff H t y ht hy]

theorem block_drop (b k : Nat) (hb : 0 < b) (hk : k ≤ 5 * b) :
    3 ^ k < 2 ^ (8 * b) := by
  have h1 : 3 ^ k ≤ 3 ^ (5 * b) := Nat.pow_le_pow_right (by decide) hk
  have h2 : (3 ^ 5) ^ b < (2 ^ 8) ^ b :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  exact Nat.lt_of_le_of_lt h1 h2

theorem surviving_count (b k : Nat) (hb : 0 < b)
    (h : 2 ^ (8 * b) ≤ 3 ^ (1 + k)) : 5 * b ≤ k := by
  by_cases hk : 5 * b ≤ k
  · exact hk
  · have hh := block_drop b (1 + k) hb (by omega)
    omega

theorem chernoff_base : 9 * 4 ^ 8 < 7 * 3 ^ 3 * 5 ^ 5 := by decide

theorem expectation_tail_constant :
    (8 : Rat) * (3 / 4) / (1 - 7 / 9) = 27 := by grind

/-- If a tail is merged into one censoring symbol, the additional
    variation after restoring it is at most the comparison tail mass. -/
theorem uncensor_bound (head tail a b d : Rat)
    (ht : tail ≤ a + b) (hd : a - b ≤ d) :
    (head + tail) / 2 ≤ (head + d) / 2 + b := by grind

end RecordWaitingLaw
