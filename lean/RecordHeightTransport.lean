/- Finite quantile and affine arithmetic for written joint height transport. -/
import RecordStationarity

namespace RecordHeightTransport

theorem quantile_long (M q u r h : Nat) (hu : u ≤ M) (hr : r ≤ u) (hh : h ≤ q) :
    (q+1)*(r+M*h) ≤ (M*q+u)*h+M*(q+1) ∧
    (M*q+u)*(h+1) ≤ (q+1)*(r+M*h)+M*(q+1) := by
  obtain ⟨d, hM⟩ := Nat.exists_eq_add_of_le hu
  subst M
  have h1 := Nat.mul_le_mul_right d hh
  have h2 := Nat.mul_le_mul_left q hr
  have h3 : r ≤ u+d := by omega
  have h4 := Nat.add_le_add (Nat.add_le_add h2 h1) h3
  have h5 := Nat.mul_le_mul_right h (show u ≤ u+d by omega)
  constructor <;> grind

theorem quantile_short (M q u r h : Nat) (hu : u ≤ r) (hr : r ≤ M) (hh : h < q) :
    q*(r+M*h) ≤ (M*q+u)*h+M*q ∧
    (M*q+u)*(h+1) ≤ q*(r+M*h)+M*q := by
  have h1 := Nat.mul_le_mul_left q hr
  have h2 := Nat.mul_le_mul_right u (show h+1 ≤ q by omega)
  have h3 := Nat.mul_le_mul_left q hu
  constructor <;> grind

theorem offset_position (N M x u theta : Rat) (hN : 0 < N)
    (ht : 0 ≤ theta ∧ theta ≤ 1)
    (hl : N*u ≤ N*x+M) (hh : N*x ≤ N*u+M) :
    N*(x+theta/N) ≤ N*u+M+1 ∧ N*u ≤ N*(x+theta/N)+M := by
  have he := Rat.div_mul_cancel (a := theta) (show N ≠ 0 by grind)
  constructor <;> grind

theorem normalized_affine (p d S x y B : Rat) (hp : 0 < p) (hS : 0 < S)
    (he : d*y = p*x+B) :
    d*y/(p*S) - x/S = B/(p*S) := by
  have hps := Rat.mul_pos hp hS
  have e1 := Rat.div_mul_cancel (a := d*y) (show p*S ≠ 0 by grind)
  have e2 := Rat.div_mul_cancel (a := x) (show S ≠ 0 by grind)
  have e3 := Rat.div_mul_cancel (a := B) (show p*S ≠ 0 by grind)
  have hpn : p ≠ 0 := by grind
  have hSn : S ≠ 0 := by grind
  grind

theorem record_numerator_budget (p d x y B K H : Nat)
    (he : d*y = p*x+B) (hb : 3*B ≤ K*d) (hK : K ≤ H) (hd : d ≤ 2^H) :
    3*(d*y-p*x) ≤ H*2^H := by
  have hm := Nat.mul_le_mul hK hd
  omega

theorem rational_error_cap (B p S E : Rat) (hp : 1 ≤ p) (hS : 0 < S)
    (hE : 0 ≤ E) (hB : B ≤ E*S) : B/(p*S) ≤ E := by
  have hps : 0 < p*S := Rat.mul_pos (by grind) hS
  have hc := Rat.mul_le_mul_of_nonneg_left hp (Rat.mul_nonneg hE (by grind : 0 ≤ S))
  have he := Rat.div_mul_cancel (a := B) (show p*S ≠ 0 by grind)
  by_cases hg : B/(p*S) ≤ E
  · exact hg
  · have hm := Rat.mul_lt_mul_of_pos_right (show E < B/(p*S) by grind) hps
    grind

theorem physical_error_cap (l x u c e b : Rat) (hl : 0 ≤ l ∧ l ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ b) (he : 0 ≤ e)
    (hx : x ≤ u+e ∧ u ≤ x+e) :
    l*x+c ≤ l*u+e+b ∧ l*u ≤ l*x+c+e := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx.1 hl.1
  have h2 := Rat.mul_le_mul_of_nonneg_left hx.2 hl.1
  have h3 := Rat.mul_le_mul_of_nonneg_right hl.2 he
  constructor <;> grind

theorem critical_volume (p d : Rat) (hp : p ≠ 0) (hd : d ≠ 0) :
    (p/d)*(1/p) = 1/d := by
  have h1 := Rat.div_mul_cancel (a := p) hd
  have h2 := Rat.div_mul_cancel (a := (1 : Rat)) hp
  have h3 := Rat.div_mul_cancel (a := (1 : Rat)) hd
  grind

theorem first_block_overlap :
    (5/32 : Rat) < 1/4 ∧ (1/4 : Rat) < 7/16 ∧ (7/16 : Rat) < 1 ∧
    (7/16-1/4 : Rat)/9 = 1/48 := by grind

theorem overlap_residues : (32*2)%9 = 1 ∧ (5*2)%9 = 1 ∧ 4%3 = 1 := by decide

end RecordHeightTransport
