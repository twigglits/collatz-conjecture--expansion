/-
  Deterministic estimates for docs/SURVIVOR-PROGRESSIONS.md
  and affine identities for docs/RATIONAL-CYCLE-DENOMINATORS.md.
  In the last-crossing argument index 0 below stands for j₀ in §4.
  Probability bounds, logarithm estimates and the application to counts
  are written arguments.
-/
import Init

namespace SurvivorProgressions

set_option maxRecDepth 4096

/-- The modulus d represents M * 2^D. This weaker 1/8 condition
    covers both a quiet site (1/16) and a small difference in §6.1. -/
def Quiet (q : Int) (d : Nat) : Prop := 8 * q.natAbs < d

theorem quiet_step {q q' : Int} {d w : Nat} (hw : w ≤ 1)
    (hq : Quiet q (2*d)) (hq' : Quiet q' d)
    (h : (d:Int) ∣ q - 3^w * q') : q = 3^w * q' := by
  apply Int.sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  have hb := Int.natAbs_sub_le q ((3:Int)^w * q')
  rw [Int.natAbs_mul] at hb
  unfold Quiet at *
  rw [Int.natAbs_natCast]
  rcases (show w = 0 ∨ w = 1 by omega) with he | he <;>
    rw [he] at hb ⊢ <;> simp at hb ⊢ <;> omega

/-- Consecutive small differences of two offset frequencies satisfy
    equation (14) as integers. -/
theorem difference_step {a b : Int} {M w : Nat} (hw : w ≤ 1)
    (ha : Quiet a M) (hb : Quiet b M)
    (h : (M:Int) ∣ 2*a - 3^w * b) : 2*a = 3^w * b := by
  apply quiet_step hw _ hb h
  unfold Quiet at *
  rw [Int.natAbs_mul]
  simp
  omega

/-- A run indexed 0,...,r of small nonzero differences has 2^r < M. -/
theorem difference_bound {M r : Nat} (a : Nat → Int) (w : Nat → Nat)
    (hw : ∀ i, i < r → w i ≤ 1)
    (hq : ∀ i, i ≤ r → Quiet (a i) M)
    (he : ∀ i, i < r → (M:Int) ∣ 2*a i - 3^(w i)*a (i+1))
    (hn : a r ≠ 0) : 2^r < M := by
  have hd : ∀ i, i ≤ r → 2^i ∣ (a i).natAbs := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have eq := difference_step (hw i hi) (hq i (by omega)) (hq (i+1) hi) (he i hi)
      have ea := congrArg Int.natAbs eq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at ea
      change 2 * (a i).natAbs = 3 ^ w i * (a (i+1)).natAbs at ea
      apply ((show Nat.Coprime 2 3 by decide).pow (i+1) (w i)).dvd_of_dvd_mul_left
      rw [← ea, Nat.pow_succ']
      exact Nat.mul_dvd_mul (Nat.dvd_refl 2) (ih (by omega))
  have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (hd r (by omega))
  have hhi := hq r (by omega)
  unfold Quiet at hhi
  omega

/-- A second representative in the same binary residue class is too
    large to share many more factors of three with the quiet one. -/
theorem separation {q z : Int} {d a s : Nat}
    (hcop : Nat.Coprime d 3) (hq : Quiet q d) (hz : d ≤ z.natAbs)
    (hu : z.natAbs < d * 2^(a+1))
    (h2 : (d:Int) ∣ z-q)
    (h3q : (3:Int)^s ∣ q) (h3z : (3:Int)^s ∣ z) : s < a+2 := by
  have hq' : q.natAbs < d := by unfold Quiet at hq; omega
  have hp : 0 < (z-q).natAbs := by
    apply Int.natAbs_pos.mpr
    intro he
    have : z = q := Int.sub_eq_zero.mp he
    rw [this] at hz
    omega
  have htwo := Int.natAbs_dvd_natAbs.mpr h2
  have hthree := Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub h3z h3q)
  rw [Int.natAbs_natCast] at htwo
  rw [show ((3:Int)^s).natAbs = (3:Nat)^s by simp] at hthree
  have hlo := Nat.le_of_dvd hp ((hcop.pow_right s).mul_dvd_of_dvd_of_dvd htwo hthree)
  have hsub := Int.natAbs_sub_le z q
  have hpos : d ≤ d * 2^(a+1) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hl : d * 3^s < d * 2^(a+2) := by
    rw [Nat.pow_succ 2 (a+1), ← Nat.mul_assoc]
    omega
  have hs := Nat.lt_of_mul_lt_mul_left hl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2 ≤ 3) s) hs)

/-- With zero binary frequency the nonzero representative already
    contains the full power of two, limiting the quiet factor. -/
theorem zero_frequency {q : Int} {d M r : Nat} (hq : q ≠ 0)
    (hu : q.natAbs < M * 2^d)
    (h2 : (2:Int)^d ∣ q) (h3 : (3:Int)^r ∣ q) : 3^r < M := by
  have ha := Int.natAbs_dvd_natAbs.mpr h2
  have hb := Int.natAbs_dvd_natAbs.mpr h3
  rw [show ((2:Int)^d).natAbs = (2:Nat)^d by simp] at ha
  rw [show ((3:Int)^r).natAbs = (3:Nat)^r by simp] at hb
  have hd := ((show Nat.Coprime 3 2 by decide).pow r d).mul_dvd_of_dvd_of_dvd hb ha
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.le_of_dvd (Int.natAbs_pos.mpr hq) hd) hu)

/-- Data for the part after the last negative excess, through the last
    position before crossing the original count threshold. The logarithmic
    excess bounds are expressed directly as bounds on |z|. -/
structure Tail (L W : Nat) where
  q : Nat → Int
  z : Nat → Int
  d : Nat → Nat
  n : Nat → Nat
  R : Nat
  cop : ∀ i, i < L → Nat.Coprime (d i) 3
  depth : ∀ i, i+1 < L → d i = 2 * d (i+1)
  step : ∀ i, i+1 < L → n i ≤ n (i+1) ∧ n (i+1) ≤ n i + 1
  edge : ∀ i, i+1 < L →
    (d (i+1):Int) ∣ q i - 3^(n (i+1) - n i) * q (i+1)
  cap : ∀ i, i < L → n i ≤ R
  binary : ∀ i, i < L → (d i:Int) ∣ z i - q i
  ternary : ∀ i, i < L → (3:Int)^(R - n i) ∣ z i
  lower : ∀ i, i < L → d i ≤ (z i).natAbs
  upper : ∀ i, i < L → (z i).natAbs < d i * 2^(i+1)
  regular : ∀ i j, i ≤ j → j < L → W ≤ j-i → j-i ≤ 8*(n j - n i)

namespace Tail

variable {L W : Nat} (T : Tail L W)

def quiet (i : Nat) : Prop := Quiet (T.q i) (T.d i)

instance quietDec (i : Nat) : Decidable (T.quiet i) := by
  unfold quiet Quiet
  infer_instance

def activity : Nat → Nat
  | 0 => 0
  | i+1 => activity i + if T.quiet i then 0 else 1

theorem quiet_factor {i j : Nat} (hi : i ≤ j) (hj : j < L)
    (hq : ∀ k, i ≤ k → k ≤ j → T.quiet k) :
    T.n i ≤ T.n j ∧ T.q i = 3^(T.n j - T.n i) * T.q j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    have hij : i ≤ j := by omega
    obtain ⟨hn, hv⟩ := ih hij (by omega) (fun k hk hl => hq k hk (by omega))
    obtain ⟨hs, hb⟩ := T.step j hj
    have h := hq j hij (by omega)
    unfold quiet at h
    rw [T.depth j hj] at h
    have heq := quiet_step (w := T.n (j+1) - T.n j) (by omega) h
      (hq (j+1) (by omega) (by omega)) (T.edge j hj)
    refine ⟨by omega, ?_⟩
    rw [hv, heq, ← Int.mul_assoc, ← Int.pow_add]
    rw [show T.n j - T.n i + (T.n (j+1) - T.n j) = T.n (j+1) - T.n i by omega]

theorem quiet_length {i r : Nat} (hi : i ≤ r) (hr : r ≤ L)
    (hq : ∀ k, i ≤ k → k < r → T.quiet k) :
    r ≤ 9*i + W + 17 := by
  by_cases hs : r ≤ i + W
  · omega
  let j := r-1
  have hj : j < L := by dsimp [j]; omega
  have hij : i ≤ j := by dsimp [j]; omega
  have hreg := T.regular i j hij hj (by dsimp [j]; omega)
  obtain ⟨_, h⟩ := T.quiet_factor hij hj
    (fun k hk hl => hq k hk (by dsimp [j] at hl; omega))
  have hi' : i < L := by omega
  have hc := T.cap j hj
  have hd : (3:Int)^(T.n j - T.n i) ∣ T.z i := by
    refine Int.dvd_trans ?_ (T.ternary i hi')
    exact ⟨3^(T.R-T.n j), by rw [← Int.pow_add, show T.n j - T.n i + (T.R - T.n j) = T.R - T.n i by omega]⟩
  have hsep := separation (T.cop i hi') (hq i (by omega) (by omega)) (T.lower i hi')
    (T.upper i hi') (T.binary i hi') ⟨T.q j, h⟩ hd
  dsimp [j] at *
  omega

theorem last_start (r : Nat) (hr : r ≤ L) :
    ∃ i, i ≤ r ∧ (∀ k, i ≤ k → k < r → T.quiet k) ∧
         i + W + 18 ≤ (W+18)*10^(T.activity r) := by
  induction r with
  | zero => exact ⟨0, by omega, by intros; omega, by simp [activity]⟩
  | succ r ih =>
    obtain ⟨i, hi, hq, hu⟩ := ih (by omega)
    by_cases ha : T.quiet r
    · refine ⟨i, by omega, ?_, by simpa [activity, ha] using hu⟩
      intro k hk hl
      by_cases he : k = r
      · rwa [he]
      exact hq k hk (by omega)
    · refine ⟨r+1, by omega, by intros; omega, ?_⟩
      have ht := T.quiet_length hi (by omega) hq
      rw [activity, if_neg ha, Nat.pow_succ, ← Nat.mul_assoc]
      omega

theorem length_bound : L ≤ (W+18)*10^(T.activity L + 1) := by
  obtain ⟨i, hi, hq, hu⟩ := T.last_start L (by omega)
  have ht := T.quiet_length hi (by omega) hq
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  omega

end Tail

/-- In equation (12), write m for the signed lift of 2^j S modulo
    3^d given by the exact equation. Quietness forces a small lift. -/
theorem quiet_lift {q z m : Int} {D d : Nat}
    (h : (3:Int)^d * q = z + (D:Int) * m)
    (hz : 24*z.natAbs < D) (hq : Quiet q D) :
    6*m.natAbs < 3^d := by
  unfold Quiet at hq
  have ht : (D:Int) * m = 3^d * q - z := by omega
  have hle := Int.natAbs_sub_le ((3:Int)^d * q) z
  rw [← ht, Int.natAbs_mul, Int.natAbs_mul] at hle
  simp only [Int.natAbs_natCast,
    show ((3:Int)^d).natAbs = (3:Nat)^d by simp] at hle
  have hp := Nat.mul_lt_mul_of_pos_left hq (show 0 < (3:Nat)^d by
    exact Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm] at hp
  have hb := Nat.mul_le_mul_right D (show 1 ≤ (3:Nat)^d from
    Nat.pow_pos (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  rw [Nat.mul_left_comm, Nat.mul_comm (D) (3^d)]
  omega

/-- At most one of three lifts of a given class modulo 3^a can be quiet. -/
theorem small_lift_unique {u v : Int} {a : Nat}
    (hu : 6*u.natAbs < 3^(a+1)) (hv : 6*v.natAbs < 3^(a+1))
    (hd : (3:Int)^a ∣ u-v) : u = v := by
  apply Int.sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [show ((3:Int)^a).natAbs = (3:Nat)^a by simp]
  rw [Nat.pow_succ] at hu hv
  have := Int.natAbs_sub_le u v
  omega

/-- Cancel a fixed unit in a residue class. In §7.2 this also
    applies to the coefficient 3^h of the variable offset, modulo M. -/
theorem cancel_unit {p M X Y : Nat} (hc : M.Coprime p)
    (h1 : (p * X) % M = (p * Y) % M) : X % M = Y % M := by
  have aux (a b : Nat) (hab : a ≤ b)
      (he : (p * a) % M = (p * b) % M) :
      a % M = b % M := by
    have hd : M ∣ p * (b-a) := by
      rw [Nat.mul_sub]
      refine ⟨(p*b) / M - (p*a) / M, ?_⟩
      rw [Nat.mul_sub]
      have ha := Nat.mod_add_div (p*a) (M)
      have hb := Nat.mod_add_div (p*b) (M)
      omega
    obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_left hd
    rw [show b = a + M * z by omega, Nat.add_mul_mod_self_left]
  rcases Nat.le_total X Y with hle | hle
  · exact aux X Y hle h1
  · exact (aux Y X hle h1.symm).symm

/-- Equal offsets over the last s inputs and at least j odd inputs
    force congruence of the corresponding endpoints. -/
theorem suffix_residue {x y X Y c s h j : Nat} (hj : j ≤ h)
    (hx : 2^s * X = 3^h * x + c) (hy : 2^s * Y = 3^h * y + c) :
    X % 3^j = Y % 3^j := by
  have h1 : (2^s * X) % 3^j = (2^s * Y) % 3^j := by
    rw [hx, hy, Nat.add_mod, Nat.add_mod (3^h*y), Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 hj) x), Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 hj) y)]
  exact cancel_unit ((show Nat.Coprime 3 2 by decide).pow j s) h1

/-- Weight and offset for the cycle equation. Head is earliest. -/
def wt : List Bool → Nat
  | [] => 0
  | a::v => a.toNat + wt v

def offset : List Bool → Int
  | [] => 0
  | a::v => (a.toNat : Int) * 3^(wt v) + 2 * offset v

theorem wt_append (u v : List Bool) : wt (u ++ v) = wt u + wt v := by
  induction u with
  | nil => simp [wt]
  | cons a u ih => simp [wt, ih, Nat.add_assoc]

theorem offset_append (u v : List Bool) :
    offset (u ++ v) = 3^(wt v)*offset u + 2^u.length*offset v := by
  induction u with
  | nil => simp [offset]
  | cons a u ih =>
      simp only [List.cons_append, List.length_cons, offset, ih, wt_append, Int.pow_add, Int.pow_succ]
      grind

theorem rotation (a : Bool) (v : List Bool) :
    2 * offset (v ++ [a]) = 3^a.toNat * offset (a::v)
      + (a.toNat : Int) * (2^(v.length+1) - 3^(wt (a::v))) := by
  rw [offset_append]
  simp only [offset, wt, Nat.add_zero, Int.pow_zero, Int.pow_succ, Int.pow_add]
  grind

theorem middle_difference (u b b' v : List Bool) (hw : wt b = wt b')
    (hl : b.length = b'.length) :
    offset (u ++ b ++ v) - offset (u ++ b' ++ v) =
    2^u.length * 3^(wt v) * (offset b - offset b') := by
  rw [offset_append, offset_append u, offset_append, offset_append u]
  simp only [List.length_append, hl, hw]
  grind

#print axioms wt_append
#print axioms offset_append
#print axioms rotation
#print axioms middle_difference
#print axioms quiet_step
#print axioms difference_step
#print axioms difference_bound
#print axioms separation
#print axioms zero_frequency
#print axioms Tail.quiet_factor
#print axioms Tail.quiet_length
#print axioms Tail.last_start
#print axioms Tail.length_bound
#print axioms quiet_lift
#print axioms small_lift_unique
#print axioms cancel_unit
#print axioms suffix_residue

end SurvivorProgressions
