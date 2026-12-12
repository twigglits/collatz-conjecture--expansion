/-
  Integer parts of docs/FULL-MASK-EXCLUSION.md. Standalone Lean 4.
  This file does not formalize the entropy, real approximation, logarithm
  estimates, or the all-period conclusion.
-/
namespace MaskStencilBounds

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- Signed endpoints and forcings along a common sequence of clocks. -/
structure Column where
  value : Nat → Int
  force : Nat → Int

def Follows (b : Nat → Nat) (length : Nat) (y : Column) : Prop :=
  ∀ i, i < length →
    2 ^ b i * y.value (i + 1) = 3 * y.value i + y.force i

def combine : List (Int × Column) → Column
  | [] => ⟨fun _ => 0, fun _ => 0⟩
  | (c, y) :: rest =>
    ⟨fun i => c * y.value i + (combine rest).value i,
     fun i => c * y.force i + (combine rest).force i⟩

theorem combine_follows (b : Nat → Nat) (length : Nat)
    (terms : List (Int × Column))
    (h : ∀ term ∈ terms, Follows b length term.2) :
    Follows b length (combine terms) := by
  induction terms with
  | nil =>
    intro i _
    simp [combine]
  | cons term rest ih =>
    obtain ⟨c, y⟩ := term
    have first : Follows b length y := h (c, y) (by simp)
    have last := ih (fun term ht => h term (by simp [ht]))
    intro i hi
    simp only [combine, Int.mul_add]
    rw [Int.mul_left_comm _ c, first i hi, last i hi]
    simp only [Int.mul_add, Int.mul_left_comm c 3]
    omega

/-- A common forcing word fixes the endpoint modulo 3^length.
    There is no sign condition or divisibility assumption on the inputs. -/
theorem endpoint_congruence {b : Nat → Nat} {length : Nat} {y z : Column}
    (hy : Follows b length y) (hz : Follows b length z)
    (hf : ∀ i, i < length → y.force i = z.force i) :
    (3 : Int) ^ length ∣ y.value length - z.value length := by
  have step (i : Nat) (hi : i ≤ length) :
      (3 : Int) ^ i ∣ y.value i - z.value i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hl : i < length := hi
      have eq : (2 : Int) ^ b i * (y.value (i+1) - z.value (i+1)) =
          3 * (y.value i - z.value i) := by
        rw [Int.mul_sub, hy i hl, hz i hl, hf i hl, Int.mul_sub]
        omega
      have hd : (3 : Int) ^ (i+1) ∣
          (2 : Int) ^ b i * (y.value (i+1) - z.value (i+1)) := by
        rw [eq, Int.pow_succ']
        exact Int.mul_dvd_mul_left 3 (ih (by omega))
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_mul,
        Int.natAbs_pow] at hd
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
      exact ((show Nat.Coprime 3 2 by decide).pow (i+1) (b i)).dvd_of_dvd_mul_left hd
  exact step length (Nat.le_refl length)

theorem endpoint_unique {b : Nat → Nat} {length : Nat} {y z : Column}
    (hy : Follows b length y) (hz : Follows b length z)
    (hf : ∀ i, i < length → y.force i = z.force i)
    (hs : (y.value length - z.value length).natAbs < 3 ^ length) :
    y.value length = z.value length := by
  apply Int.sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (endpoint_congruence hy hz hf)
  rw [Int.natAbs_pow]
  exact hs

/-- A fixed clock preserves the order of two distinct lifted integers. -/
theorem same_rank_order (y z y' z' a c b : Nat)
    (ha : a ≤ 1) (hc : c ≤ 1) (hlt : y < z)
    (hy : 2^b * y' + a = 3*y + 2) (hz : 2^b * z' + c = 3*z + 2) :
    y' < z' := by
  apply Classical.byContradiction
  intro h
  have := Nat.mul_le_mul_left (2^b) (show z' ≤ y' by omega)
  omega

/-- Exact slope and odd-extrema comparisons. -/
theorem power_inputs :
    (2 : Nat)^832 < 3^525 ∧ 2^11 < 3^7 ∧ 3^5 < 2^8 ∧
    (667 * 8192)^125 < 2^177 * (250 * 8191)^125 ∧
    2^24 < 17087915 ∧ 2^33 < 10^10 := by decide

private def D : Nat := 1024
private def w : Nat := 2^24
private def denom : Nat := (D-1)^2 * (D-2)
private def pairTerms : Nat := 2*D*(D-1)*(D-2) + 4*D^2*(D-2)
private def allTerms : Nat := pairTerms + 6*D^2*(D-1)

/-- Variance caps 44/25 and 163/50 after clearing the denominators
    for sampling without replacement and padding each interval. -/
theorem variance_caps :
    3*D < w ∧
    25 * ((w-3*D)*denom + w*pairTerms) < 4*44*(w-3*D)*denom ∧
    50 * ((w-3*D)*denom + w*allTerms) < 4*163*(w-3*D)*denom := by decide

/-- For the Gaussian entropy estimate use π < 22/7 and e < 2719/1000.
    The two variances including the uniform jitter are 553/300 and 1003/300. -/
theorem entropy_inputs :
    (2*22*2719*553 : Nat) < 2^5 * (7*1000*300) ∧
    (2*22*2719*1003)^25 < 2^146 * (7*1000*300)^25 := by decide

/-- Upper bounds on the numbers of choices at successive decoding levels. -/
theorem list_sizes :
    (1 : Nat) + 2*2048 + 13*2 ≤ 2^13 ∧
    1 + 2*2048^2 + 13*2^2 ≤ 2^24 ∧
    1 + 2*2048^3 + 13*2^3 ≤ 2^35 ∧
    1 + 13*2^4 ≤ 2^8 ∧ 13+24+35+8 = 80 := by decide

/-- Homogeneous comparisons with z representing p times t. -/
theorem three_margin (t z : Nat) (lo : 18*t ≤ 5*z) (hi : 5*z ≤ 22*t) :
    18*t + 105*z ≤ 160 * min (3*t) (z-t) := by omega

theorem four_margin (t z scale : Nat) (lo : 22*t ≤ 5*z)
    (hi : 5*z ≤ 26*t + 20*scale) :
    142*t + 7665*z ≤ 10000 * min (4*t) (z-t) + 40000*scale := by omega

theorem tail_cutoff :
    9 * 13000 < (2 : Nat)^17 ∧ (4*17 + 97)*10000 < 142*13000 := by decide

/-- Endpoints of the two linear bounds on the number of clock cells,
    and the resulting coefficients in the odd-extrema argument. -/
theorem bootstrap_cutoffs :
    (100*(100*(23+5)+158) : Nat) ≤ 82*23*158 ∧
    100*(100*(23+14)+158) ≤ 110*23*158 ∧
    (2*82*23+100)^25 < 100^25 * 2^(6*23) ∧
    (2*110*23+100)^50 < 100^50 * 2^(13*23) ∧
    24*100+92*82 < 10000 ∧ 26*100+52*110 < 10000 := by decide

#print axioms combine_follows
#print axioms endpoint_congruence
#print axioms endpoint_unique
#print axioms same_rank_order
#print axioms power_inputs
#print axioms variance_caps
#print axioms entropy_inputs
#print axioms list_sizes
#print axioms three_margin
#print axioms four_margin
#print axioms tail_cutoff
#print axioms bootstrap_cutoffs
end MaskStencilBounds
