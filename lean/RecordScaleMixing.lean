/- Finite arithmetic and stopped fair-tree identities supporting the
   written record-scale mixing argument. No infinite measure is formalized. -/
import RecordHeightTransport

namespace RecordScaleMixing

theorem odd_step_cannot_first_drop (p d : Nat) (hd : d ≤ p) :
    ¬ 3*p < 2*d := by omega

theorem dyadic_clock_unique (p s t : Nat) (hs : 0 < s) (ht : 0 < t)
    (hsp : 2^(s-1) ≤ p ∧ p < 2^s)
    (htp : 2^(t-1) ≤ p ∧ p < 2^t) : s = t := by
  by_cases h : s = t
  · exact h
  · by_cases hst : s < t
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ t-1 by omega)
      omega
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ s-1 by omega)
      omega

theorem shift_basis (a k : Int) : (a-2*k)+2*k = a := by omega

theorem shape_mixture_masses :
    (1/2 : Rat) - (1/4)*(1/2) = 3/8 ∧
    (1/8 : Rat) - (1/4)*(1/2) = 0 := by grind

inductive StopTree where
  | stop
  | branch (left right : StopTree)

def endMean : StopTree → Rat → Rat
  | .stop, x => x
  | .branch l r, x => (endMean l (x-1)+endMean r (x+1))/2

def endSquare : StopTree → Rat → Rat
  | .stop, x => x*x
  | .branch l r, x => (endSquare l (x-1)+endSquare r (x+1))/2

def clockMean : StopTree → Rat
  | .stop => 0
  | .branch l r => 1+(clockMean l+clockMean r)/2

theorem stopped_mean (tree : StopTree) (x : Rat) : endMean tree x = x := by
  induction tree generalizing x with
  | stop => rfl
  | branch l r ihl ihr =>
    simp only [endMean, ihl, ihr]
    grind

theorem stopped_square (tree : StopTree) (x : Rat) :
    endSquare tree x = x*x+clockMean tree := by
  induction tree generalizing x with
  | stop => change x*x = x*x+0; grind
  | branch l r ihl ihr =>
    simp only [endSquare, clockMean, ihl, ihr]
    grind

theorem binomial_peak_step (u c d : Rat) (hu : 1 ≤ u)
    (hrel : d*(u+1) = c*u) (hc : u*c*c ≤ 1) :
    (u+2)*d*d ≤ 1 := by
  have hp : 0 ≤ u*(u+2) := Rat.mul_nonneg (by grind) (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_right hc hp
  have hden : 0 < (u+1)*(u+1) := Rat.mul_pos (by grind) (by grind)
  have hsquare := congrArg (fun x : Rat => x*x*(u+2)) hrel
  by_cases hg : (u+2)*d*d ≤ 1
  · exact hg
  · have hh := Rat.mul_lt_mul_of_pos_right (show 1 < (u+2)*d*d by grind) hden
    grind

theorem negative_binomial_mode (n t : Nat) :
    n+t ≤ 2*(t+1) ↔ n ≤ t+2 := by omega

theorem smoothing_numeric_budget :
    7+232 < 18^2 ∧ 4*7*232 < (18^2-7-232)^2 := by decide

theorem shorter_record_clock_budget :
    1000*1312*256^8 < 999*1275*257^8 := by decide

theorem inverse_scale_budget (A K r H : Nat) (hA : A ≤ H) (hK : r ≤ K) :
    2^A*3^r ≤ 2^H*3^K := by
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hA)
    (Nat.pow_le_pow_right (by decide) hK)

theorem height_resolution_budget : 2^24 < 3^17 ∧ 2^16 < 3^17 := by decide

end RecordScaleMixing
