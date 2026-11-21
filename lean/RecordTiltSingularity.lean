/- Finite arithmetic for the written descending tilted-record obstruction.
   Probability limits and counting-to-measure arguments remain written. -/
import RecordCorrectionTail
import SyracuseEnergy

namespace RecordTiltSingularity

theorem descending_and_entropy_constants :
    3^5 < 2^8 ∧ 2^24 < 5^5*3^8 := by decide

theorem root_enclosures :
    3*(10^12)^32 < 1034927767080^32 ∧
    1021897148654^32 < 2*(10^12)^32 := by decide

theorem fractional_moment_budget :
    50000*1034927767080 <
      9999*(8*1021897148654-3*10^12) := by decide

theorem seed_root_bound : 3*120^32 < 4*119^32 := by decide

theorem seed_mass : (15/64 : Rat)*(1-119/120) = 1/512 := by grind

theorem geometric_constants :
    ((5/8 : Rat)*(40/39))/(1-(3/8)*(40/39)) = 25/24 ∧
    (1/(5/8) : Rat) = 8/5 ∧ (2/(3*(1-2*(3/8))) : Rat) = 8/3 := by grind

theorem cover_constants :
    10*2^39 < 9*(5^8*3^13) ∧
    400*(5^3*3^5*13^13) < 399*2^63 := by decide

theorem markov_reduction :
    25^8*39^13*2^63 = 24^8*40^13*(5^3*3^5*13^13) := by decide

theorem rank_record_fibre (f : Nat → Nat) (M n A : Nat)
    (hr : ∀ i, i < M → i*3^n ≤ f i)
    (hb : ∀ i, i < M → 3*f i ≤ n*2^A) :
    3*3^n*M ≤ 3*3^n+n*2^A := by
  cases M with
  | zero => simp
  | succ M =>
    have h1 := hr M (by omega)
    have h2 := hb M (by omega)
    have hm := Nat.mul_le_mul_left 3 h1
    have he : 3*3^n*(M+1) = 3*(M*3^n)+3*3^n := by grind
    omega

theorem atom_coefficient_cap (n : Rat) (hn : 0 ≤ n) :
    8/5+8*n/3 ≤ 4*(n+1) := by grind

theorem atom_exponential_budget : 75 < 512 ∧ 225 < 256 := by decide

theorem dyadic_block_budgets :
    40*9999^256 < 39*10000^256 ∧
    4*39^64 < 40^64 ∧
    15*399^256 < 8*400^256 ∧
    2^14*8^16 < 15^16 ∧
    3*16*9^16 < 9*10^16 ∧
    2^6*9^8 < 16^8 := by decide

theorem explicit_depth_arithmetic :
    (2^20 : Nat)/8 = 32*4096 ∧
    (2^20 : Nat)/2 = 32*(256*64) ∧
    (2^20 : Nat)/128 = 8192 ∧
    (2^20 : Nat)/8 = 16*8192 ∧ 8192 = 8*1024 ∧
    4*(2^20+1)^2 < 2^44 ∧ 108 < (2^20 : Nat)/2 := by decide

theorem explicit_record_loss_budget : 1024*20001 < 2^64 := by decide

theorem explicit_fine_loss_budget : 2^5706+1 < (2 : Nat)^5744 := by
  have hgen : ∀ a b : Nat, a+2 ≤ b → 2^a+1 < 2^b := by
    intro a b hab
    have hp : 0 < 2^a := Nat.pow_pos (by decide)
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hab
    have he : 2^(a+2) = 2^a*4 := by rw [Nat.pow_add]
    omega
  exact hgen 5706 5744 (by decide)

theorem bridge_weight_cancellation (count total u v : Rat)
    (ht : total ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    count*u/(total*u) = count*v/(total*v) := by
  have htu : total*u ≠ 0 := by
    intro h
    exact (Rat.mul_eq_zero.mp h).elim ht hu
  have htv : total*v ≠ 0 := by
    intro h
    exact (Rat.mul_eq_zero.mp h).elim ht hv
  have e1 := Rat.div_mul_cancel (a := count*u) htu
  have e2 := Rat.div_mul_cancel (a := count*v) htv
  grind

theorem redistribute_powers (A K : Nat) (hk : K ≤ A) (hr : 3*A ≤ 5*K) :
    5^(3*A)*3^(2*A) ≤ 5^(5*K)*3^(5*(A-K)) := by
  let d := 5*K-3*A
  have h1 : 5*K = 3*A+d := by omega
  have h2 : 2*A = 5*(A-K)+d := by omega
  have hpow : 3^d ≤ 5^d := Nat.pow_le_pow_left (by decide) d
  rw [h1, h2, Nat.pow_add, Nat.pow_add]
  have hm := Nat.mul_le_mul_left (5^(3*A)*3^(5*(A-K))) hpow
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

theorem rare_mark_constant : (4 : Nat)^5 < 5^3*3^2 := by decide

end RecordTiltSingularity
