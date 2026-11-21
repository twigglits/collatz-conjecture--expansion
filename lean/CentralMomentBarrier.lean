/-
  Finite arithmetic supporting the written sharp transfer-exponent
  obstruction in docs/CENTRAL-MOMENT-BARRIER.md. The real moment,
  distribution-function and counting arguments remain written.
  Standalone Lean core. No native evaluation or added axioms.
-/
namespace CentralMomentBarrier

/-- These margins put all relevant central-total ratios in the range
    where log(1-z) >= -2z applies, and bound the total exponent by two. -/
theorem scale_margins (B m n : Nat) (hB : 2 ≤ B) (hm : 2 ≤ m)
    (hn : (B * m) * (B * m) ≤ n) :
    2 * (B * m + 1) ≤ n - m ∧
      (B * m) * (B * m) + 3 * (B * m) ≤ 2 * (n - m) := by
  have hd : 4 ≤ B * m := Nat.mul_le_mul hB hm
  have h2m : 2 * m ≤ B * m := Nat.mul_le_mul_right m hB
  have hsq : 4 * (B * m) ≤ (B * m) * (B * m) := Nat.mul_le_mul_right _ hd
  omega

/-- A prefix whose length is a small fixed fraction of the total depth
    still has every central-total ratio in the logarithmic range. -/
theorem linear_scale_margin (B m n : Nat) (hm : 1 ≤ m)
    (hn : (4 * B + 4) * m ≤ n) :
    2 * (B * m + 1) ≤ n - m := by
  have h : (4 * B + 4) * m = 4 * (B * m) + 4 * m := by
    simp [Nat.add_mul, Nat.mul_assoc]
  rw [h] at hn
  omega

/-- Cleared forward ratio for the negative-binomial probabilities. -/
theorem forward_ratio_identity (r h : Int) :
    r * (2 * r + h) - (r - h - 2) * (2 * r + 2 * h + 2) =
      r * h + 2 * r + 2 * h * h + 6 * h + 4 := by
  grind

/-- Cleared backward ratio; the right side is nonnegative for 1<=r,
    0<=h<=r. The proof uses the identity with these hypotheses. -/
theorem backward_ratio_identity (r h : Int) :
    r * (2 * (r - h)) - (r - h - 2) * (2 * r - h - 1) =
      (r - h) * (h + 3) + 2 * r - 2 := by
  grind

theorem fourth_root_two_upper : 2 * 100 ^ 4 < 119 ^ 4 := by decide

theorem fourth_root_three_lower : 131 ^ 4 < 3 * 100 ^ 4 := by decide

/-- With p=9/4 and gaps restricted to 1,2,3, the real moment
    multiplier exceeds 33/32. Root extraction remains written. -/
theorem quarter_moment_gain :
    33 * 100 * 119 ^ 3 <
      32 * 393 * (25 * 119 ^ 2 + 25 ^ 2 * 119 + 25 ^ 3) := by
  decide

theorem layer_constant : 10 ^ 4 < 3 ^ 9 := by decide

theorem explicit_source_scale :
    9 * 4096 ^ 2 + 4096 = 150999040 ∧
      2 * 150999040 + 1 = 301998081 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 20000 in
/-- This integer comparison certifies the quantitative moment margin.
    It is not itself a formal probability or target-set existence proof. -/
theorem explicit_polynomial_failure :
    32 ^ 16384 * (27 * (4 * 150999040 + 2) * 150999040) ^ 9 <
      33 ^ 16384 := by
  decide

end CentralMomentBarrier
