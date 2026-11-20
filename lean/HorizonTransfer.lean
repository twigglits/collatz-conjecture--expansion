/-
  Arithmetic for the canonical-residue and integer-counting transfers in Section 8 of
  docs/PROFINITE-ERGODICITY.md. No probability, analytic mixing estimate,
  or Collatz convergence theorem is formalized here.
-/
namespace HorizonTransfer

def oddLift (q r : Nat) : Nat := if r % 2 = 1 then r else r + q

theorem odd_lift_properties (q r : Nat) (hq : q % 2 = 1) (hr : r < q) :
    oddLift q r % 2 = 1 ∧ oddLift q r < 2 * q ∧ oddLift q r % q = r := by
  unfold oddLift
  split <;> constructor
  · assumption
  · constructor
    · omega
    · exact Nat.mod_eq_of_lt hr
  · omega
  · constructor
    · omega
    · rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt hr]

theorem odd_lift_unique (q x y : Nat) (hq : q % 2 = 1)
    (hx : x < 2 * q) (hy : y < 2 * q)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) (hr : x % q = y % q) : x = y := by
  have hp : 0 < q := by omega
  have hdx : x / q < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have hdy : y / q < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have hxq := Nat.mod_add_div x q
  have hyq := Nat.mod_add_div y q
  have hsmall (t : Nat) (ht : t < 2) : t = 0 ∨ t = 1 := by omega
  have hcaseX := hsmall (x / q) hdx
  have hcaseY := hsmall (y / q) hdy
  rcases hcaseX with h0 | h1
  · rcases hcaseY with k0 | k1
    · simp only [h0, k0, Nat.mul_zero, Nat.add_zero] at hxq hyq; omega
    · simp only [h0, k1, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hxq hyq; omega
  · rcases hcaseY with k0 | k1
    · simp only [h1, k0, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hxq hyq; omega
    · simp only [h1, k1, Nat.mul_one] at hxq hyq; omega

theorem odd_progression (u v y k : Nat) (hy : y < 2 * u)
    (hyo : y % 2 = 1) (hk : k < v) :
    y + 2 * u * k < 2 * (u * v) ∧
    (y + 2 * u * k) % 2 = 1 ∧
    (y + 2 * u * k) % u = y % u := by
  have hmul : 2 * u * (k + 1) ≤ 2 * u * v := Nat.mul_le_mul_left _ (by omega)
  have he : 2 * u * (k + 1) = 2 * u * k + 2 * u := by grind
  have hsame : 2 * (u * v) = 2 * u * v := by ac_rfl
  refine ⟨by omega, ?_, ?_⟩
  · have heven : 2 * u * k = 2 * (u * k) := by ac_rfl
    rw [heven]; omega
  · have hfactor : 2 * u * k = u * (2 * k) := by ac_rfl
    rw [hfactor, Nat.add_mul_mod_self_left]

/-- Every odd integer below the fine cutoff belongs to a unique coarse
    progression, with a bounded quotient. -/
theorem progression_decomposition (u v x : Nat) (hu : 0 < u)
    (hx : x < 2 * (u * v)) (hxo : x % 2 = 1) :
    x % (2 * u) < 2 * u ∧ x / (2 * u) < v ∧
    x = x % (2 * u) + 2 * u * (x / (2 * u)) ∧
    x % (2 * u) % 2 = 1 := by
  have hp : 0 < 2 * u := by omega
  have hd : x / (2 * u) < v :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hx)
  have he := Nat.mod_add_div x (2 * u)
  refine ⟨Nat.mod_lt _ hp, hd, he.symm, ?_⟩
  have hmul : 2 * u * (x / (2 * u)) = 2 * (u * (x / (2 * u))) := by ac_rfl
  rw [hmul] at he
  omega

theorem coprime_powers (L m : Nat) : Int.gcd ((2 : Int)^L) ((3 : Int)^m) = 1 :=
  Int.pow_gcd_pow_of_gcd_eq_one (by decide : Int.gcd 2 3 = 1)

/-- Multiplication by 3^m and translation permute residues modulo 2^L. -/
theorem progression_residue_cancel (L m : Nat) (a x y : Int)
    (h : (a + 3^m * x) % 2^L = (a + 3^m * y) % 2^L) :
    x % 2^L = y % 2^L := by
  have hd0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  have he : (a + 3^m * x) - (a + 3^m * y) = 3^m * (x-y) := by grind
  rw [he] at hd0
  have hd : (2 : Int)^L ∣ 3^m * (x-y) := Int.dvd_of_emod_eq_zero hd0
  have hc := (Int.dvd_gcd_mul_iff_dvd_mul (k := (2 : Int)^L)
    (n := (3 : Int)^m) (m := x-y)).mpr hd
  rw [coprime_powers] at hc
  simp only [Int.natCast_one, Int.one_mul] at hc
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hc)

/-- A complete block of M indices contains each index residue once;
    a final partial block of r indices adds one to precisely r classes. -/
theorem quotient_remainder_count (d M r j : Nat) (hM : 0 < M)
    (hr : r < M) (hj : j < M) :
    (d * M + r + M - 1 - j) / M = d + if j < r then 1 else 0 := by
  have hsum : d * M + r + M - 1 - j = (r + M - 1 - j) + M * d := by
    have hprod : d * M = M * d := by ac_rfl
    omega
  rw [hsum, Nat.add_mul_div_left _ _ hM]
  split
  · have hd : (r + M - 1 - j) / M = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have hd : (r + M - 1 - j) / M = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem total_variation_numerator (d M r : Int) :
    r * ((d+1)*M - (d*M+r)) + (M-r) * ((d*M+r) - d*M) =
      2*r*(M-r) := by grind

theorem remainder_quadratic_bound (M r : Int) :
    4*r*(M-r) ≤ M*M := by
  have h := Int.sq_nonneg (M - 2*r)
  grind

def onesNumerator : Nat → Nat
  | 0 => 0
  | n+1 => 3 * onesNumerator n + 2^n

theorem ones_numerator_identity (n : Nat) :
    onesNumerator n + 2^n = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [onesNumerator, Nat.pow_succ]; omega

theorem ones_numerator_congruence (n : Nat) :
    (onesNumerator n + 2^n) % 3^n = 0 := by
  rw [ones_numerator_identity]; simp

/-- Cleared denominators in 2^-m-K*3^-m >= 2^(-m-1). -/
theorem spike_lower_bound (m K : Nat) (h : 2 * (K * 2^m) ≤ 3^m) :
    3^m ≤ 2 * (3^m - K * 2^m) := by omega

theorem binary_class_partition (s t : Nat) (ht : t < s) :
    2^(s-t-1) * 2^(t+1) = 2^s ∧
    2^(s-t-1) * 2^t = 2^(s-1) := by
  constructor
  · rw [← Nat.pow_add]; congr 1; omega
  · rw [← Nat.pow_add]; congr 1; omega

/-- There are exactly K translates of a positive representative below M*K. -/
theorem translated_class_cutoff (a M K k : Nat) (ha : a < M) :
    a + M*k < M*K ↔ k < K := by
  constructor
  · intro h
    by_cases hk : k < K
    · exact hk
    · have hm := Nat.mul_le_mul_left M (show K ≤ k by omega)
      omega
  · intro hk
    have hm := Nat.mul_le_mul_left M (show k+1 ≤ K by omega)
    rw [Nat.mul_succ] at hm
    omega

end HorizonTransfer
