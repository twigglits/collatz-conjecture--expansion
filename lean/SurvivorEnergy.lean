/-
Integer certificates for docs/SURVIVOR-ENERGY.md.
The parity sum at one bit, a bound after discarding the low remainders,
and the numerical lower bounds for the dimensions.
-/
namespace SurvivorEnergy

/-- Pair of weighted sums over strings with even and odd parity, using
    weights a for zero and b for one. -/
def parities (a b : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 =>
    let p := parities a b k
    (a*p.1+b*p.2, b*p.1+a*p.2)

theorem total (a b k : Nat) :
    (parities a b k).1 + (parities a b k).2 = (a+b)^k := by
  induction k with
  | zero => simp [parities]
  | succ k ih =>
    rw [Nat.pow_succ, ← ih]
    simp only [parities]
    grind

theorem bias (a b d k : Nat) (e : b = a + d) :
    (parities a b (2*k)).1 = (parities a b (2*k)).2 + d^(2*k) := by
  induction k with
  | zero => simp [parities]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add]
    simp only [parities, e]
    grind

theorem bit_bound (a b d k : Nat) (e : b = a + d) :
    let p := parities a b (2*k)
    2*max p.1 p.2 = (a+b)^(2*k)+d^(2*k) := by
  have h := bias a b d k e
  have v := total a b (2*k)
  dsimp
  omega

/-- Matching the high digits modulo m leaves a small signed difference
    after subtracting a multiple of the full modulus. -/
theorem remove_bins {x y u v i j m w : Nat}
    (hx : x = u + w*i) (hy : y = v + w*j)
    (equal : i % m = j % m) :
    x+w*m*(j/m)+v = y+w*m*(i/m)+u := by
  have a := Nat.mod_add_div i m
  have b := Nat.mod_add_div j m
  have c : i + m*(j/m) = j + m*(i/m) := by omega
  have e := congrArg (fun t => w*t) c
  simp only [Nat.mul_add, ← Nat.mul_assoc] at e
  omega

def M : Nat := 1000000

/-- Entries z,u,c,r in the table are scaled by M.
    The deficit in the last column is measured in thousandths. -/
def checks (q z u c r loss : Nat) : Prop :=
  M < z ∧ 100*z < 170*M ∧
  3*z^q ≤ u^q ∧
  (M+z)^q+(z-M)^q ≤ 2*c*M^(q-1) ∧
  (M+u)^q+(u-M)^q ≤ 4*c*M^(q-1) ∧
  (2*c)^569*(359^359*210^210*M^359)^q <
       r^569*(569^569*z^359)^q ∧
  r^1000 < M^1000 * 2^loss

theorem alpha : 2^569 < 3^359 ∧
    3^170 < 2^270 ∧ 2^271 < 3^171 ∧ 3^200 < 2^317 := by decide +kernel

theorem four : checks 4 1444600 1901201 17876300 1014630 21 := by
  unfold checks
  decide +kernel
theorem six : checks 6 1556500 1869259 139603000 1006600 10 := by
  unfold checks
  decide +kernel

/-- The two estimates for q ≥ 8, with factors 0.694, 1.585,
    0.69, and 0.3 used for the curvatures and the biased digit. -/
theorem tail :
    3*171^16*7^16 < (100*13)^16 ∧
    18*(694*1585^2*69*10^8 + 8*3^8*100*32*1000^3)
      < 32*1000^3*69*10^8 := by decide +kernel

#print axioms total
#print axioms bias
#print axioms bit_bound
#print axioms remove_bins
#print axioms alpha
#print axioms four
#print axioms six
#print axioms tail
end SurvivorEnergy
