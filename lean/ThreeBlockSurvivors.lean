/-
Core Lean arithmetic for docs/THREE-BLOCK-SURVIVORS.md.
The p-adic subspace theorem and the real analysis are external to this file.
-/
namespace ThreeBlockSurvivors

/-- The top chunk of a sum only needs a carry from the two lower chunks. -/
theorem high_chunks (x y z : Nat) {m : Nat} (hm : 0 < m) :
    ∃ c ≤ 1, (x + y + m*z) / m = x/m + y/m + z + c := by
  rw [Nat.add_mul_div_left _ _ hm, Nat.add_div hm]
  split
  · exact ⟨1, by decide, by omega⟩
  · exact ⟨0, by decide, by omega⟩

/-- Reduction modulo m*n after scaling by m is reduction of the high digit. -/
theorem top_digit (v : Nat) {m n : Nat} (hm : 0 < m) :
    v % (m*n) / m = v / m % n := by
  have h := Nat.mod_add_div v (m*n)
  have e : v / m = v % (m*n) / m + n * (v / (m*n)) := by
    have hh := congrArg (fun t => t/m) h
    change (v % (m*n) + m*n*(v/(m*n))) / m = v / m at hh
    rw [Nat.mul_assoc m n, Nat.add_mul_div_left _ _ hm] at hh
    exact hh.symm
  by_cases hn : n = 0
  · simp [hn]
  rw [e, Nat.add_mul_mod_self_left]
  have hlt := Nat.mod_lt v (Nat.mul_pos hm (Nat.pos_of_ne_zero hn) : 0 < m*n)
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm n]))]

/-- In one high chunk the low difference is strictly below its width. -/
theorem same_bin {x y m : Nat} (hm : 0 < m) (h : x / m = y / m) :
    x < y + m := by
  have hx := Nat.mod_add_div x m
  rw [h] at hx
  have := Nat.mod_add_div y m
  have := Nat.mod_lt x hm
  omega

/-- This is the residual ratio after removing the known 2- and 3-parts
    in the application of the subspace theorem. -/
theorem product_bound {p w n d i : Nat} (h : i < w) :
    (p*i)*d*n ≤ p*(w*n)*d := by
  have a := Nat.mul_le_mul_right d
    (Nat.mul_le_mul_right n (Nat.mul_le_mul_left p (Nat.le_of_lt h)))
  rw [Nat.mul_assoc p w n] at a
  rwa [Nat.mul_right_comm (p*i) d n]

/-- Gram determinant for the two-point matrix with diagonal 4. -/
theorem gram (a b c d : Nat) :
    (4*a*c+3*a*d+3*b*c+4*b*d)^2 ≤
    (4*a^2+6*a*b+4*b^2) * (4*c^2+6*c*d+4*d^2) := by
  have h : 2*(a*d)*(b*c) ≤ (a*d)^2+(b*c)^2 := by
    rcases Nat.le_total (a*d) (b*c) with h|h
    · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      have eq : (a*d)^2+(a*d+r)^2 = 2*(a*d)*(a*d+r)+r^2 := by grind
      rw [eq]
      exact Nat.le_add_right _ _
    · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      have eq : (b*c+r)^2+(b*c)^2 = 2*(b*c+r)*(b*c)+r^2 := by grind
      rw [eq]
      exact Nat.le_add_right _ _
  have eq :
      (4*a*c+3*a*d+3*b*c+4*b*d)^2 + 7*((a*d)^2+(b*c)^2) =
      (4*a^2+6*a*b+4*b^2)*(4*c^2+6*c*d+4*d^2)+7*(2*(a*d)*(b*c)) := by
    grind
  omega

/- After clearing the fourth power and writing the larger seventh
    root as b+d, all coefficients on the surplus side are nonnegative. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem diag (b d : Nat) :
    8*(4*(b+d)^14 + 6*(b+d)^7*b^7 + 4*b^14)^4
    ≤ 7^4*((b+d)^8 + b^8)^7 := by
  have eq : 7^4*((b+d)^8 + b^8)^7 =
      8*(4*(b+d)^14 + 6*(b+d)^7*b^7 + 4*b^14)^4
      + (4302592*b^52*d^4
       + 111867392*b^51*d^5
       + 1579051264*b^50*d^6
       + 15704460800*b^49*d^7
       + 121828353472*b^48*d^8
       + 777661541888*b^47*d^9
       + 4219540295936*b^46*d^10
       + 19885652093440*b^45*d^11
       + 82642703049088*b^44*d^12
       + 306258812034560*b^43*d^13
       + 1020562970866432*b^42*d^14
       + 3078062755120640*b^41*d^15
       + 8445406490590944*b^40*d^16
       + 21166146138678912*b^39*d^17
       + 48615601736990400*b^38*d^18
       + 102611600085525888*b^37*d^19
       + 199469166346296672*b^36*d^20
       + 357787767099980672*b^35*d^21
       + 593102620675604928*b^34*d^22
       + 909848364753283200*b^33*d^23
       + 1293111427643210672*b^32*d^24
       + 1704306373136220672*b^31*d^25
       + 2084741782231820544*b^30*d^26
       + 2368276651571812352*b^29*d^27
       + 2499805698734093568*b^28*d^28
       + 2452596204379276032*b^27*d^29
       + 2237049602127783296*b^26*d^30
       + 1896995156803677952*b^25*d^31
       + 1495311542975848472*b^24*d^32
       + 1095273229902063520*b^23*d^33
       + 745073192491468848*b^22*d^34
       + 470352588832032480*b^21*d^35
       + 275265533822607384*b^20*d^36
       + 149149551549511968*b^19*d^37
       + 74703684090955920*b^18*d^38
       + 34520335529405152*b^17*d^39
       + 14683176922517292*b^16*d^40
       + 5733092936852736*b^15*d^41
       + 2048221084111552*b^14*d^42
       + 666996140099520*b^13*d^43
       + 197089145992368*b^12*d^44
       + 52560169155424*b^11*d^45
       + 12569081736624*b^10*d^46
       + 2674303201248*b^9*d^47
       + 501433823170*b^8*d^48
       + 81866829912*b^7*d^49
       + 11461357908*b^6*d^50
       + 1348395048*b^5*d^51
       + 129653370*b^4*d^52
       + 9785160*b^3*d^53
       + 543620*b^2*d^54
       + 19768*b^1*d^55
       + 353*b^0*d^56) := by
    grind
  rw [eq]
  exact Nat.le_add_right _ _

theorem diagonal (a b : Nat) :
    8*(4*a^14+6*a^7*b^7+4*b^14)^4 ≤ 7^4*(a^8+b^8)^7 := by
  rcases Nat.le_total b a with h|h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact diag b d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 4*a^14 + 6*a^7*(a+d)^7 + 4*(a+d)^14 =
        4*(a+d)^14 + 6*(a+d)^7*a^7 + 4*a^14 := by grind
    rw [e, Nat.add_comm (a^8)]
    exact diag a d

/-- Two-point inequality for nonnegative seventh powers, with the
    denominator 3 in the weights removed. Both sides have degree 112. -/
theorem two_point (a b c d : Nat) :
    2^6 * (4*a^7*c^7+3*a^7*d^7+3*b^7*c^7+4*b^7*d^7)^8 ≤
      7^8 * ((a^8+b^8)^7 * (c^8+d^8)^7) := by
  have h := Nat.mul_le_mul_left (2^6) (Nat.pow_le_pow_left (gram (a^7) (b^7) (c^7) (d^7)) 4)
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul a, ← Nat.pow_mul b,
      ← Nat.pow_mul c, ← Nat.pow_mul d] at h
  have k := Nat.mul_le_mul (diagonal a b) (diagonal c d)
  rw [Nat.mul_mul_mul_comm 8 _ 8, Nat.mul_mul_mul_comm (7^4) _ (7^4), ← Nat.pow_add] at k
  exact Nat.le_trans h k

set_option exponentiation.threshold 7000 in
theorem alpha_lower : 3^3937 < 2^6240 := by decide +kernel

theorem root_one : 4^8*1000000^7 < 3^7*1625352^7 := by decide +kernel
theorem root_two : 4^8*1000000^7 < 3^6*1901549^7 := by decide +kernel
theorem root_lower : 1041788^260*3^37 < 1000000^260*4^37 := by decide +kernel

theorem final_margin :
    10001*(2625352^7*2901549^7*7^8*3^7) < 10000*(2^24*4^15*1041788*1000000^13) := by
  decide +kernel

set_option exponentiation.threshold 8200 in
theorem reserve : 2*10000^8192 < 10001^8192 := by decide +kernel

theorem slack_cost : 4^100 < 3^127 := by decide +kernel

/-- The real cuts are (11^i-4^i)/(140000*4^i).
    They have passed 1/16 after nine stages. -/
theorem ninth_cut : 140000*4^9 < 16*(11^9 - 4^9) := by decide +kernel

/-- Cost comparison in millionths with current cut u/v,
    after multiplying both sides by 25*80000*v. -/
theorem stage_margin (u v : Nat) (hv : 0 < v) :
    937493*25*80000*v + 520000*25*(140000*u+v) <
      937500*25*80000*v + 937493*25*80000*u := by omega

/-- Equal compressed first records give equal states after one block
    if the source remainders have the same translation. -/
theorem merge {p u u' c c' x x' m y y' : Nat} (hm : 0 < m)
    (record : p*u+c = p*u'+c') (shift : x+u' = x'+u)
    (left : m*y = p*x+c) (right : m*y' = p*x'+c') : y = y' := by
  have e := congrArg (fun t => p*t) shift
  simp only [Nat.mul_add] at e
  apply Nat.eq_of_mul_eq_mul_left hm
  omega

#print axioms high_chunks
#print axioms top_digit
#print axioms same_bin
#print axioms product_bound
#print axioms gram
#print axioms diagonal
#print axioms two_point
#print axioms alpha_lower
#print axioms root_one
#print axioms root_two
#print axioms root_lower
#print axioms final_margin
#print axioms reserve
#print axioms slack_cost
#print axioms ninth_cut
#print axioms stage_margin
#print axioms merge
end ThreeBlockSurvivors
