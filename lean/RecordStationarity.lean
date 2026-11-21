/-
  Finite maximum splitting and affine congruence contraction for the
  written stationary record law. No probability limit is formalized here.
-/
import RecordRenewal

namespace RecordStationarity

theorem ratio_le_one (p q : Rat) (hq : 0 < q) (h : p ≤ q) : p / q ≤ 1 := by
  have he := Rat.div_mul_cancel (a := p) (show q ≠ 0 by grind)
  by_cases hg : p / q ≤ 1
  · exact hg
  · have hm := Rat.mul_lt_mul_of_pos_right (show 1 < p / q by grind) hq
    grind

theorem one_le_ratio (p q : Rat) (hq : 0 < q) (h : q ≤ p) : 1 ≤ p / q := by
  have he := Rat.div_mul_cancel (a := p) (show q ≠ 0 by grind)
  by_cases hg : 1 ≤ p / q
  · exact hg
  · have hm := Rat.mul_lt_mul_of_pos_right (show p / q < 1 by grind) hq
    grind

/-- A maximum of the reversed multipliers separates a first-drop block
    from a tail satisfying the same record constraint. -/
theorem maximum_split (L : Nat → Rat) (N k : Nat) (hk : 0 < k) (hkN : k ≤ N)
    (hpos : ∀ i, 1 ≤ i → i ≤ N → 0 < L i)
    (hmax : ∀ i, 1 ≤ i → i ≤ N → L i ≤ L k)
    (hrecord : L k < 1) :
    L k < 1 ∧
      (∀ i, 1 ≤ i → i < k → 1 ≤ L k / L i) ∧
      (∀ i, k < i → i ≤ N → L i / L k ≤ 1) := by
  refine ⟨hrecord, ?_, ?_⟩
  · intro i hi hik
    exact one_le_ratio (L k) (L i) (hpos i hi (by omega)) (hmax i hi (by omega))
  · intro i hki hiN
    exact ratio_le_one (L i) (L k) (hpos k (by omega) hkN) (hmax i (by omega) hiN)

theorem concat_record (u v : Rat) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : v ≤ 1) :
    u * v ≤ 1 := by
  have hm := Rat.mul_le_mul_of_nonneg_left hv hu
  grind

theorem offset_concat (a b c d x : Rat) :
    a * (c * x + d) + b = (a * c) * x + (b + a * d) := by grind

structure Step where
  degree : Nat
  unit : Int
  offset : Int

def applyStep (s : Step) (x : Int) : Int := 3 ^ s.degree * s.unit * x + s.offset

def run : List Step → Int → Int
  | [], x => x
  | s :: ss, x => run ss (applyStep s x)

def degree : List Step → Nat
  | [] => 0
  | s :: ss => s.degree + degree ss

def units : List Step → Int
  | [] => 1
  | s :: ss => s.unit * units ss

theorem run_difference (ss : List Step) (x y : Int) :
    run ss x - run ss y = 3 ^ degree ss * units ss * (x - y) := by
  induction ss generalizing x y with
  | nil => simp [run, degree, units]
  | cons s ss ih =>
    simp only [run, degree, units, ih, applyStep, Int.pow_add]
    grind

theorem degree_at_least_length (ss : List Step)
    (h : ∀ s ∈ ss, 1 ≤ s.degree) : ss.length ≤ degree ss := by
  induction ss with
  | nil => simp [degree]
  | cons s ss ih =>
    have hs := h s (by simp)
    have ht := ih (by intro t ht; exact h t (by simp [ht]))
    simp only [List.length_cons, degree]
    omega

theorem forget_divisibility (ss : List Step) (m : Nat) (x y : Int)
    (hm : m ≤ degree ss) : (3 : Int) ^ m ∣ run ss x - run ss y := by
  refine ⟨3 ^ (degree ss - m) * units ss * (x - y), ?_⟩
  rw [run_difference]
  have he : degree ss = m + (degree ss - m) := by omega
  rw [he, Int.pow_add]
  grind

theorem forget_after_records (ss : List Step) (m : Nat) (x y : Int)
    (h : ∀ s ∈ ss, 1 ≤ s.degree) (hm : m ≤ ss.length) :
    run ss x % 3 ^ m = run ss y % 3 ^ m := by
  have hd := forget_divisibility ss m x y (Nat.le_trans hm (degree_at_least_length ss h))
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)

theorem geometric_zero_clock (z : Rat) (hz : z ≠ 2) :
    (1 / 2 : Rat) / (1 - z / 2) = 1 / (2 - z) := by
  have h1 : 1 - z / 2 ≠ 0 := by grind
  have h2 : 2 - z ≠ 0 := by grind
  have e1 := Rat.div_mul_cancel (a := (1 / 2 : Rat)) h1
  have e2 := Rat.div_mul_cancel (a := (1 : Rat)) h2
  grind

theorem odd_clock_mgf : (41 / 40 : Rat) / (2 - 257 / 256) = 1312 / 1275 := by grind

theorem odd_clock_budget :
    1000 * 1312 ^ 2 * 256 ^ 15 < 999 * 1275 ^ 2 * 257 ^ 15 := by decide

theorem normalization_bracket :
    2863153965297 * 698530370438 < 2 * 10 ^ 24 ∧
    2 * 10 ^ 24 < 2863153965302 * 698530370437 := by decide

/-- At a central extension, a small original source forces a small
    endpoint relative to the new canonical ternary scale. -/
theorem small_source_endpoint (n j x y B : Nat)
    (hx : x < 2 * 4 ^ n)
    (he : 4 ^ (n + j) * y = 3 ^ (n + j) * x + B)
    (hb : 3 * B ≤ (n + j) * 4 ^ (n + j)) :
    3 * 4 ^ j * y < 6 * 3 ^ (n + j) + (n + j) * 4 ^ j := by
  have h1 := Nat.mul_lt_mul_of_pos_left (k := 3 * 3 ^ (n + j)) hx
    (Nat.mul_pos (by decide : 0 < 3) (Nat.pow_pos (by decide : 0 < 3)))
  have h2 := congrArg (fun v => 3 * v) he
  rw [Nat.pow_add (a := 4)] at hb h2
  have h3 : 4 ^ n * (3 * 4 ^ j * y) <
      4 ^ n * (6 * 3 ^ (n + j) + (n + j) * 4 ^ j) := by grind
  exact Nat.lt_of_mul_lt_mul_left h3

end RecordStationarity
