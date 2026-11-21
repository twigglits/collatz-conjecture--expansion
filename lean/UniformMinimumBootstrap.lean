/-
  Finite rational arithmetic for a uniform minimum-tail bootstrap.
  The passage-law estimate, real powers and analytic assembly remain
  written arguments. This module does not prove Collatz convergence.
-/
namespace UniformMinimumBootstrap

def partialSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => partialSum f n + f n

theorem geometric_identity (q : Rat) (n : Nat) :
    (1 - q) * partialSum (fun j => q ^ j) n = 1 - q ^ n := by
  induction n with
  | zero => simp only [partialSum, Rat.mul_zero, Rat.pow_zero]; grind
  | succ n ih => simp only [partialSum, Rat.pow_succ]; grind

theorem geometric_cap (q : Rat) (hq : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    partialSum (fun j => q ^ j) n ≤ 1 / (1 - q) := by
  have hi := geometric_identity q n
  have hp := Rat.pow_nonneg (n := n) hq
  have hd : 0 < 1 - q := by grind
  have he := Rat.div_mul_cancel (a := (1 : Rat))
    (show 1 - q ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_right (c := 1 - q) _ hd
  grind

theorem sum_scaled (a : Rat) (f : Nat → Rat) (n : Nat) :
    partialSum (fun j => a * f j) n = a * partialSum f n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, ih]; grind

theorem recursion_telescope (p e : Nat → Rat)
    (h : ∀ j, p (j + 1) ≤ p j + e j) (n : Nat) :
    p n ≤ p 0 + partialSum e n := by
  induction n with
  | zero => simp only [partialSum]; grind
  | succ n ih => have hs := h n; simp only [partialSum]; grind

theorem geometric_recursion (p : Nat → Rat) (e q : Rat)
    (he : 0 ≤ e) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, p (j + 1) ≤ p j + e * q ^ j) (n : Nat) :
    p n ≤ p 0 + e / (1 - q) := by
  have ht := recursion_telescope p (fun j => e * q ^ j) h n
  rw [sum_scaled] at ht
  have hc := Rat.mul_le_mul_of_nonneg_left (geometric_cap q hq hq1 n) he
  have hd : 1 - q ≠ 0 := by grind
  have h1 := Rat.div_mul_cancel (a := (1 : Rat)) hd
  have h2 := Rat.div_mul_cancel (a := e) hd
  have hh : e * (1 / (1 - q)) = e / (1 - q) := by grind
  rw [hh] at hc
  grind

theorem base_and_error (p : Nat → Rat) (A u e q : Rat)
    (he : 0 ≤ e) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbase : p 0 ≤ A * u)
    (h : ∀ j, p (j + 1) ≤ p j + e * q ^ j) (n : Nat) :
    p n ≤ A * u + e / (1 - q) := by
  have ht := geometric_recursion p e q he hq hq1 h n
  grind

theorem rate_balance (r k c : Rat) (hd : 0 < k + c) :
    k * (r / (k + c)) + r * c / (k + c) = r ∧
    c * (r / (k + c)) = r * c / (k + c) := by
  have hn : k + c ≠ 0 := by grind
  have h1 := Rat.div_mul_cancel (a := r) hn
  have h2 := Rat.div_mul_cancel (a := r * c) hn
  constructor <;> grind

theorem rate_positive (r k c : Rat) (hr : 0 < r) (hc : 0 < c)
    (hd : 0 < k + c) : 0 < r * c / (k + c) := by
  have hp := Rat.mul_pos hr hc
  have he := Rat.div_mul_cancel (a := r * c)
    (show k + c ≠ 0 by grind)
  apply (Rat.mul_pos_iff_of_pos_right hd).mp
  rw [he]
  exact hp

theorem rate_optimal (r k c b d : Rat) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hd : 0 < k + c) (hbase : d ≤ r - k * b) (herr : d ≤ c * b) :
    d ≤ r * c / (k + c) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hbase hc
  have h2 := Rat.mul_le_mul_of_nonneg_left herr hk
  have he := Rat.div_mul_cancel (a := r * c)
    (show k + c ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_right (c := k + c) _ hd
  grind

theorem combine_errors (f A B a b u : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ≤ u) (hb : b ≤ u) (hf : f ≤ A * a + B * b) :
    f ≤ (A + B) * u := by
  have h1 := Rat.mul_le_mul_of_nonneg_left ha hA
  have h2 := Rat.mul_le_mul_of_nonneg_left hb hB
  grind

theorem explicit_rate (r : Rat) :
    r * (1 / 40) / (2 + 1 / 40) = r / 81 := by grind

end UniformMinimumBootstrap
