/-
  Arithmetic supporting central-total Syracuse density estimates.
  The probability table's binomial identities, the mixing premise,
  real interpolation and analytic limits remain written arguments.
  This module does not prove the Collatz conjecture.
-/
namespace CentralBridgeDensity

/-- Generating function of the tilted first numerator moment. Its
    identification with a weighted word sum is a written finite count. -/
def tiltedMoment (g h : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => g * tiltedMoment g h n + g * h ^ n / 3

theorem geometric_letter_relation (z g h : Rat)
    (hg : (4 - z) * g = 3 * z) (hh : (2 - z) * h = z) :
    2 * (1 - z) * g = 3 * (2 - z) * (g - h) := by grind

theorem tilted_moment_transform (z g h : Rat)
    (hrel : 2 * (1 - z) * g = 3 * (2 - z) * (g - h)) (n : Nat) :
    (1 - z) * (g ^ n + 2 * tiltedMoment g h n) =
      (3 - 2 * z) * g ^ n - (2 - z) * h ^ n := by
  induction n with
  | zero => simp only [tiltedMoment, Rat.pow_zero]; grind
  | succ n ih =>
    have hm := congrArg (fun v => v * h ^ n) hrel
    simp only [tiltedMoment, Rat.pow_succ]
    grind

theorem coefficient_identity (D Dprev G P : Rat)
    (h : D = Dprev + G - P) : G + 2 * D - Dprev = D + 2 * G - P := by grind

theorem uniform_coefficient_bound (D G P : Rat)
    (hD : D ≤ 1) (hG : G ≤ 1) (hP : 0 ≤ P) : D + 2 * G - P ≤ 3 := by grind

theorem segment_mono (f : Nat → Rat) (lo hi : Nat) (hl : lo ≤ hi)
    (hs : ∀ j, lo ≤ j → j < hi → f j ≤ f (j + 1)) : f lo ≤ f hi := by
  induction hi with
  | zero =>
    have he : lo = 0 := by omega
    subst lo
    exact Rat.le_refl
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · exact Rat.le_trans (ih h (by intro j h1 h2; exact hs j h1 (by omega)))
        (hs hi h (by omega))
    · have he : lo = hi + 1 := by omega
      rw [he]
      exact Rat.le_refl

theorem ratio_rise (r s : Nat) (_hr : 1 ≤ r) (hs : r ≤ s)
    (hm : s + 2 ≤ 2 * r) (a b : Rat) (ha : 0 ≤ a)
    (he : 2 * ((s : Rat) + 1 - r) * b = (s : Rat) * a) : a ≤ b := by
  have hsr := Rat.natCast_le_natCast.mpr hs
  have hmr := Rat.natCast_le_natCast.mpr hm
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hmr
  have hd : 0 < 2 * ((s : Rat) + 1 - r) := by grind
  have hc : 2 * ((s : Rat) + 1 - r) ≤ s := by grind
  have hx := Rat.mul_le_mul_of_nonneg_right hc ha
  apply Rat.le_of_mul_le_mul_left (c := 2 * ((s : Rat) + 1 - r)) _ hd
  grind

theorem ratio_fall (r s : Nat) (hs : r ≤ s) (hm : 2 * r ≤ s + 2)
    (a b : Rat) (ha : 0 ≤ a)
    (he : 2 * ((s : Rat) + 1 - r) * b = (s : Rat) * a) : b ≤ a := by
  have hsr := Rat.natCast_le_natCast.mpr hs
  have hmr := Rat.natCast_le_natCast.mpr hm
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hmr
  have hd : 0 < 2 * ((s : Rat) + 1 - r) := by grind
  have hc : (s : Rat) ≤ 2 * ((s : Rat) + 1 - r) := by grind
  have hx := Rat.mul_le_mul_of_nonneg_right hc ha
  apply Rat.le_of_mul_le_mul_left (c := 2 * ((s : Rat) + 1 - r)) _ hd
  grind

theorem probability_mode (r : Nat) (hr : 1 ≤ r) (p : Nat → Rat)
    (hp : ∀ s, 0 ≤ p s) (hz : ∀ s, s < r → p s = 0)
    (hrec : ∀ s, r ≤ s →
      2 * ((s : Rat) + 1 - r) * p (s + 1) = (s : Rat) * p s)
    (s : Nat) : p s ≤ p (2 * r - 1) := by
  by_cases hsr : s < r
  · rw [hz s hsr]; exact hp _
  · have hsr' : r ≤ s := by omega
    by_cases hm : s ≤ 2 * r - 1
    · apply segment_mono p s (2 * r - 1) hm
      intro j hj hjm
      exact ratio_rise r j hr (by omega) (by omega) _ _ (hp j) (hrec j (by omega))
    · have hneg : -p (2 * r - 1) ≤ -p s := by
        apply segment_mono (fun j => -p j) (2 * r - 1) s (by omega)
        intro j hj hjs
        have hh := ratio_fall r j (by omega) (by omega) _ _ (hp j) (hrec j (by omega))
        grind
      grind

theorem mode_to_central (r : Nat) (hr : 1 ≤ r) (a b : Rat)
    (hb : 0 ≤ b) (he : (2 * r : Rat) * b = (2 * r - 1 : Rat) * a) :
    a ≤ 2 * b := by
  have hr' : (1 : Rat) ≤ r := Rat.natCast_le_natCast.mpr hr
  have hd : 0 < (2 * r - 1 : Rat) := by grind
  have hc : (2 * r : Rat) ≤ 2 * (2 * r - 1 : Rat) := by grind
  have hh := Rat.mul_le_mul_of_nonneg_right hc hb
  apply Rat.le_of_mul_le_mul_left (c := (2 * r - 1 : Rat)) _ hd
  grind

theorem central_scaled_step (n : Nat) (a b : Rat) (ha : 0 ≤ a)
    (he : (2 * n + 2 : Rat) * b = (2 * n + 1 : Rat) * a) :
    (n : Rat) * a ≤ (n + 1 : Rat) * b := by grind

theorem central_scaled_mono (c : Nat → Rat) (hc : ∀ j, 0 ≤ c j)
    (hrec : ∀ j : Nat, 1 ≤ j →
      (2 * j + 2 : Rat) * c (j + 1) = (2 * j + 1 : Rat) * c j)
    (l n : Nat) (hl : 1 ≤ l) (hln : l ≤ n) :
    (l : Rat) * c l ≤ (n : Rat) * c n := by
  apply segment_mono (fun j => (j : Rat) * c j) l n hln
  intro j hj hjn
  have h := central_scaled_step j (c j) (c (j + 1)) (hc j) (hrec j (by omega))
  simpa only [Rat.natCast_add, Rat.natCast_ofNat] using h

theorem central_doubling_bound (l n : Nat) (hl : 1 ≤ l) (hn : n ≤ 2 * l)
    (a b : Rat) (hb : 0 ≤ b) (he : (l : Rat) * a ≤ (n : Rat) * b) :
    a ≤ 2 * b := by
  have hl' : (0 : Rat) < l := Rat.natCast_lt_natCast.mpr (show 0 < l by omega)
  have hn' := Rat.natCast_le_natCast.mpr hn
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at hn'
  have hh := Rat.mul_le_mul_of_nonneg_right hn' hb
  apply Rat.le_of_mul_le_mul_left (c := (l : Rat)) _ hl'
  grind

theorem central_lower_bound (n : Nat) (hn : 1 ≤ n) (c : Nat → Rat)
    (hc : ∀ j, 0 ≤ c j) (hfirst : c 1 = 1 / 4)
    (hrec : ∀ j : Nat, 1 ≤ j →
      (2 * j + 2 : Rat) * c (j + 1) = (2 * j + 1 : Rat) * c j) :
    1 ≤ 4 * (n : Rat) * c n := by
  have h := central_scaled_mono c hc hrec 1 n (by omega) hn
  rw [hfirst] at h
  grind

theorem prefix_ratio_cap (a b c : Rat) (hb : 0 < b)
    (ha : a ≤ 2 * c) (hc : c ≤ 2 * b) : a / b ≤ 4 := by
  have he := Rat.div_mul_cancel (a := a) (show b ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_right (c := b) _ hb
  grind

theorem prefix_log_coefficient (k : Rat) :
    -1 - (k - 2) * (k - 1) / 2 + k * (k + 1) / 4 =
      (-k * k + 7 * k - 8) / 4 := by grind

theorem even_bias_constant :
    (-(80 / 27 : Rat) + 7 * (8 / 9) - 8 * (1 / 3)) / 4 = 4 / 27 := by
  grind

theorem geometric_tail_rate : (2 : Rat) * (3 / 4) ^ 4 = 81 / 128 ∧
    (81 / 128 : Rat) < 1 := by
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind

end CentralBridgeDensity
