/- Supporting finite arithmetic for exponential fair-record transfer and
   the written central record-probability expansion. No probability
   limit or complete Collatz assertion is formalized by this module. -/
import RecordTiltSingularity

namespace RecordFairTransfer

theorem fair_clock_mgf :
    ((4/3 : Rat)/2)/(1-(4/3)/2) = 2 ∧
    (2 : Rat)/(4/3)^4 = 81/128 := by grind

theorem exponential_block_constants :
    8*35^35 < 3*36^35 ∧ 8*81^36 < 3*128^36 ∧
    8*3^35 < 3*4^36 ∧ (1/3 : Rat) < 3/8 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  grind

theorem fair_polynomial_budget (n : Nat) (hn : 36 ≤ n) :
    6*(n+1)+4*n*n*(n+1)+219 ≤ 6*(n+1)^3 := by
  have hsq : 1296 ≤ n*n := Nat.mul_le_mul hn hn
  have he : 6*(n+1)^3 =
      6*(n+1)+4*n*n*(n+1)+2*n^3+14*n*n+12*n := by grind
  omega

theorem central_polynomial_budget (n : Nat) (hn : 36 ≤ n) :
    3*(n+1)+n*(n+1)+216 ≤ 3*(n+1)^2 := by
  have hprod : 1332 ≤ n*(n+1) :=
    Nat.mul_le_mul hn (show 37 ≤ n+1 by omega)
  have he : 3*(n+1)^2 = 3*(n+1)+n*(n+1)+2*(n*(n+1)) := by grind
  omega

theorem normalization_budget (n : Nat) (hn : 36 ≤ n) :
    8*(n+1)^3+144 ≤ 12*(n+1)^3 := by
  have hpow : 37^3 ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  omega

theorem explicit_depth_budget :
    (4608 : Nat)/36 = 128 ∧ 12*4609^3*3^128 < 2^256 := by decide

theorem gap_three_actual_descent (x y : Nat) (hy : 0 < y)
    (h : 8*y = 3*x+1) : y < x := by omega

theorem first_exit_arithmetic (p q a : Nat) (hp : 0 < p)
    (hpq : p ≤ q) (ha : 1 ≤ a) (hexit : 2^a*q ≤ 3*p) :
    a = 1 ∧ 2^a*q ≤ 3*p ∧ 3*p < 2*(2^a*q) := by
  have h1 : a = 1 := by
    by_cases hh : a = 1
    · exact hh
    · have haa : 2 ≤ a := by omega
      have hpow : 4 ≤ 2^a :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) haa
      have hmul := Nat.mul_le_mul_right q hpow
      omega
  subst a
  refine ⟨rfl, hexit, ?_⟩
  simp only [Nat.pow_one]
  omega

def score (j d : Rat) : Rat := (2*j+3*d-d*d)/4

theorem central_linear_coefficient (j s : Rat) :
    s*(s+1)/4-j*(j+1)/2-(s-j)*(s-j-1)/2 = score j (s-2*j) := by
  simp only [score]
  grind

theorem score_step (j d e : Rat) :
    score (j+1) (d+e) = score j d + 1/2 + (3-2*d)*e/4-e*e/4 := by
  simp only [score]
  grind

def mass (xs : List (Rat × Rat)) : Rat := (xs.map (fun x => x.1)).sum
def first (xs : List (Rat × Rat)) : Rat := (xs.map (fun x => x.1*x.2)).sum
def second (xs : List (Rat × Rat)) : Rat := (xs.map (fun x => x.1*x.2*x.2)).sum
def nextScore (xs : List (Rat × Rat)) (j d : Rat) : Rat :=
  (xs.map (fun x => x.1*score (j+1) (d+x.2))).sum

theorem weighted_score_identity (xs : List (Rat × Rat)) (j d : Rat) :
    nextScore xs j d = (score j d+1/2)*mass xs +
      ((3-2*d)/4)*first xs-second xs/4 := by
  induction xs with
  | nil => simp [nextScore, mass, first, second]; grind
  | cons x xs ih =>
    simp only [nextScore, mass, first, second, List.map_cons, List.sum_cons] at *
    rw [score_step]
    grind

theorem score_martingale (xs : List (Rat × Rat)) (j d : Rat)
    (hm : mass xs = 1) (h1 : first xs = 0) (h2 : second xs = 2) :
    nextScore xs j d = score j d := by
  rw [weighted_score_identity, hm, h1, h2]
  grind

theorem score_absolute_budget (j d : Rat) (hj : 1 ≤ j)
    (hd : 0 ≤ d) (hdj : d ≤ j) :
    -j*j ≤ score j (-d) ∧ score j (-d) ≤ j*j := by
  have hj0 : 0 ≤ j := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hdj hd
  have h2 := Rat.mul_le_mul_of_nonneg_right hdj hj0
  have h3 := Rat.mul_le_mul_of_nonneg_left hj hj0
  have h4 := Rat.mul_le_mul_of_nonneg_left hd hd
  simp only [score]
  grind

theorem negative_boundary_score (j d : Nat) (hj : 3 ≤ j)
    (h : 2*j < 5*d) : 2*j < d*d+3*d := by
  have hd : 2 ≤ d := by omega
  have hs := Nat.mul_le_mul_right d hd
  omega

theorem first_boundary_scores : score 1 (-1) = -1/2 ∧ score 2 (-1) = 0 := by
  simp only [score]
  grind

theorem exponential_remainder_budget (j : Nat) (hj : 1 ≤ j) :
    4*j^3+3*j^4 ≤ 8*j^4 := by
  have hpow := Nat.mul_le_mul_left (j^3) hj
  have he : j^4 = j^3*j := by rw [Nat.pow_succ]
  omega

theorem exponential_series_constant : (1 : Rat)/(1-1/8) = 8/7 ∧
    (8/7 : Rat) < 3/2 := by grind

theorem geometric_moment_recurrences :
    (36 : Rat) = 1+(35/36)*36 ∧
    (1260 : Rat) = (35/36)*(1260+36) ∧
    (89460 : Rat) = (35/36)*(89460+2*1260+36) ∧
    (9526860 : Rat) = (35/36)*(9526860+3*89460+3*1260+36) ∧
    (1352724660 : Rat) =
      (35/36)*(1352724660+4*9526860+6*89460+4*1260+36) := by grind

theorem fair_centred_moments :
    (2 : Rat) = 1+(1/2)*2 ∧ (2 : Rat) = (1/2)*(2+2) ∧
    (6 : Rat) = (1/2)*(6+2*2+2) ∧
    (2-2*1 : Rat) = 0 ∧ (6-4*2+4*1 : Rat) = 2 := by grind

end RecordFairTransfer
