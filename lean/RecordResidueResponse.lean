/- Finite arithmetic for central record residue response.
   Probability limits, derivatives of measures and asymptotics remain written. -/
import RecordFairTransfer
import CentralBridgeDensity

namespace RecordResidueResponse

private theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by grind
    have hh := Rat.mul_nonneg hn hn
    grind

theorem peak_ratio_local (k : Rat) (hk : 0 ≤ k) :
    4*k*k*(k-1) ≤ k*(2*k-1)*(2*k-1) := by grind

theorem peak_ratio_step (a t x y : Rat) (ht : 1 ≤ t)
    (hrel : (2*t-1)*y = 2*t*x) (hx : a*x*x ≤ t-1) :
    a*y*y ≤ t := by
  have hp := square_nonneg (2*t)
  have hm := Rat.mul_le_mul_of_nonneg_right hx hp
  have hs := congrArg (fun u : Rat => a*u*u) hrel
  have hl := peak_ratio_local t (by grind)
  have hd : 0 < (2*t-1)*(2*t-1) := Rat.mul_pos (by grind) (by grind)
  by_cases hg : a*y*y ≤ t
  · exact hg
  · have hc := Rat.mul_lt_mul_of_pos_right (show t < a*y*y by grind) hd
    grind

theorem excess_from_square (x n d : Rat) (hx : 1 ≤ x) (hd : 0 < d)
    (hs : d*x*x ≤ n) : 2*d*(x-1) ≤ n-d := by
  have hp := Rat.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ x-1 by grind)
  have hm := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ d by grind)
  grind

theorem half_prefix_peak_budget (n j : Rat) (hn : 4 ≤ n) (hj : 2*j ≤ n) :
    n ≤ 4*(n-j-1) := by grind

theorem logarithmic_exit_budget (j n : Rat) (hj : 0 ≤ j)
    (_hn : 0 < n) (hhalf : 2*j ≤ n) :
    j*j*n+4*j*j*j ≤ 3*j*j*n := by
  have hs := Rat.mul_nonneg hj hj
  have hm := Rat.mul_le_mul_of_nonneg_left hhalf hs
  grind

theorem general_score_budget (j s : Rat) (hj : 1 ≤ j) (hjs : j ≤ s) :
    -s*s ≤ RecordFairTransfer.score j (s-2*j) ∧
    RecordFairTransfer.score j (s-2*j) ≤ s*s := by
  have hs : 1 ≤ s := by grind
  have hs0 : 0 ≤ s := by grind
  have hj0 : 0 ≤ j := by grind
  have hp := Rat.mul_nonneg hj0 (show 0 ≤ s-j by grind)
  have hd := square_nonneg (s-2*j)
  have hm := Rat.mul_le_mul_of_nonneg_left hs hs0
  simp only [RecordFairTransfer.score]
  grind

theorem prefix_remainder_budget (s : Nat) (hs : 1 ≤ s) :
    2*s^3+3*s^4 ≤ 8*s^4 := by
  have hm := Nat.mul_le_mul_left (s^3) hs
  have he : s^4 = s^3*s := by rw [Nat.pow_succ]
  omega

theorem fourth_gap_moment (m : Rat) :
    150*m+316*m*(m-1)+144*m*(m-1)*(m-2)+16*m*(m-1)*(m-2)*(m-3)
      = 16*m^4+48*m^3+60*m^2+26*m := by grind

theorem tilted_second_moment (m : Rat) :
    6*m+(3*m)^2 = 9*m^2+6*m := by grind

theorem tilted_envelope_algebra (p : Rat) :
    28*(1-(1-p)*5/7) = 8+20*p ∧
    28*((7/4)*(p*5/7)) = 35*p := by grind

theorem tilted_envelope_budget (p : Rat) (hp : 15/32 ≤ p) (hP : p ≤ 17/32) :
    0 < 8+20*p ∧ 596*35*p ≤ 595*(8+20*p) := by grind

theorem weight_derivative_identity (j s w : Rat) :
    RecordFairTransfer.score j (s-2*j)*w =
      -(4*((s-2*j)^2-s)*w)/16-(-2*(s-2*j)*w)/4 := by
  simp only [RecordFairTransfer.score]
  grind

theorem normalized_expansion_identity (q a c b t u v gamma : Rat)
    (hu : (q+t*c)*u = a+t*b) (hv : q*v = a)
    (hg : q*q*gamma = b*q-a*c) :
    q*q*(q+t*c)*(u-v-t*gamma) = -t*t*c*(b*q-a*c) := by grind

theorem zero_mass_correction (q c sa sb sg : Rat)
    (ha : sa = q) (hb : sb = c) (hg : q*q*sg = q*sb-c*sa)
    (hq : q ≠ 0) : sg = 0 := by
  have hsq : q*q ≠ 0 := by
    intro h
    exact (Rat.mul_eq_zero.mp h).elim hq hq
  have he : q*q*sg = 0 := by grind
  exact (Rat.mul_eq_zero.mp he).resolve_left hsq

theorem determinant_shift (a b c d t : Rat) :
    (a-t*b)*d-(c-t*d)*b = a*d-c*b := by grind

theorem residual_upper_budget (a b c d t e : Rat) (hb : 0 ≤ b) (hd : d ≤ 0)
    (ha : a-t*b ≤ e) (hc : c-t*d ≤ e) :
    a*(-d)+c*b ≤ e*(b-d) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ -d by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right hc hb
  grind

theorem obstruction_constant : ((19/100 : Rat)/256) < 3/4000 := by grind

theorem explicit_coarse_instance :
    1000*35^256 < 36^256 ∧
    4*((65/4543 : Rat)+78/4608+36*18433/10^27+1/2^128) < 1/8 := by
  refine ⟨by decide, ?_⟩
  grind

theorem pair_13_descent (x y : Nat) (hx : 0 < x) (h : 16*y = 9*x+5) :
    y < x := by omega

theorem gap_three_not_one (x y : Nat) (h : 3*x+1 = 8*y) : y ≠ 1 := by omega

theorem gap_two_above_one (x y : Nat) (hy : 1 < y) (h : 4*y = 3*x+1) :
    y < x := by omega

end RecordResidueResponse
