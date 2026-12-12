/-
  Integer lemmas for docs/NARROW-TRAJECTORIES.md, core Lean 4.
  They check the folded edges, the exceptional run cost, numerical
  inequalities and homogeneous interval comparisons. Entropy, rotation
  estimates and the asymptotic theorem are written.
-/
namespace TrajectoryScaleBounds

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- Clearing the dyadic denominators in a single folded edge. -/
theorem scaled_edge {x y m a c h : Nat}
    (hx : m * 2^a ≤ x) (hx' : x < 2 * (m * 2^a))
    (hy : m * 2^c ≤ y) (hy' : y < 2 * (m * 2^c))
    (hh : 1 ≤ h) (eq : 2^h * y = 3*x+1) :
    ∃ b : Nat, (b = 1 ∨ b = 2) ∧ b+a = h+c ∧ c ≤ a+1 ∧
      2^b * y * 2^a = (3*x+1) * 2^c := by
  have h1 : a < h+c := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := (2*m))
    have := Nat.mul_lt_mul_of_pos_left hy' (Nat.pow_pos (by decide : 0 < 2) (n := h))
    rw [eq, ← Nat.mul_assoc 2 m, Nat.mul_left_comm (2^h), ← Nat.pow_add] at this
    rw [Nat.mul_assoc]
    omega
  have h2 : h+c < a+3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    have le := Nat.mul_le_mul_left (2^h) hy
    rw [eq, Nat.mul_left_comm (2^h), ← Nat.pow_add] at le
    rw [Nat.pow_add 2 a 3, ← Nat.mul_assoc m (2^a)]
    omega
  let b := h+c-a
  have hb : b+a = h+c := by unfold b; omega
  refine ⟨b, by omega, hb, by omega, ?_⟩
  rw [Nat.mul_right_comm, ← Nat.pow_add, hb, Nat.pow_add, Nat.mul_right_comm, eq]

def drops : Nat → List Nat → Nat
  | _, [] => 0
  | a, c :: cs => a+1-c + drops c cs

def legal : Nat → List Nat → Prop
  | _, [] => True
  | a, c :: cs => c ≤ a+1 ∧ legal c cs

/-- Successive drops in a run starting after a low level can be coded
    in unary with a total number of ones at most the run length plus one. -/
theorem run_cost (a : Nat) (cs : List Nat) (h : legal a cs) :
    drops a cs ≤ cs.length + a := by
  induction cs generalizing a with
  | nil => simp [drops]
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := h
    have := ih c ht
    simp only [drops, List.length_cons]
    omega

theorem bit_inputs :
    (667 : Nat)^125 < 500^125 * 2^52 ∧
    2^832 < 3^525 ∧ 2^79 < 3^50 ∧ 2^58 < 5^25 ∧ 5^100 < 2^233 := by decide

-- Bounds on one or two independent binary differences plus a bit.
theorem column_inputs :
    (1000*1024 : Nat) ≤ 251*(4*1023) ∧
    300000 - 749*158 < 182000 ∧
    (400-232)*1000^2 + 2*251*100000 + 33*251^2 < 221*1000^2 := by decide

-- A, B, L stand for the two denominator exponents and the unit scale,
-- after clearing a common denominator. The interval gap starts at A.
theorem two_intervals (A B L : Nat)
    (slope : 5*B ≤ 21*A) (large : 3*L ≤ 2*B)
    (hi : 50*A ≤ 29*L) :
    let C := A+B-L
    192*L ≤ 100 * (2*L - (2*A-C) - (B+A-3*L)) := by
  dsimp
  omega

theorem two_differences (A B L : Nat)
    (slope : 5*B ≤ 21*A) (large : 3*L ≤ 2*B)
    (small : 5*B ≤ 9*L) (lo : 2*A ≤ L) :
    let C := A+B-L
    let D := max C L
    2*A ≤ C ∧ C ≤ D ∧ D+A ≤ B+A ∧
    B+A ≤ D+C ∧
    235*L ≤ 100 * (L+2*A + (min (3*L) (D+B) - (D+C))) := by
  dsimp
  omega

theorem mixed_differences (A B L : Nat)
    (slope : 5*B ≤ 21*A) (large : 9*L ≤ 5*B)
    (lo : 2*A ≤ L) :
    let C := A+B-L
    A ≤ B-C ∧ 265*L ≤ 100 * (3*A + (min (3*L) (B+2*A) - max C (3*A))) := by
  dsimp
  omega

/-- Margins at the exponent 1/4. The alias estimate uses d = .192
    and a Fourier cutoff exponent .194. -/
theorem margins :
    (4*21*182 : Nat) < 80*192 ∧ 4*21*221 < 80*235 ∧
    4*21*250 < 80*265 ∧ 21*(4000-192) < 80*1000 ∧
    192 < 194 ∧ 2*192+194 < 580 ∧ 194 < 500 := by decide

#print axioms scaled_edge
#print axioms run_cost
#print axioms bit_inputs
#print axioms column_inputs
#print axioms two_intervals
#print axioms two_differences
#print axioms mixed_differences
#print axioms margins
end TrajectoryScaleBounds
