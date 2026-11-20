/-
  Arithmetic used in the diagonal-resolvent calculation in
  docs/PROFINITE-ERGODICITY.md. The infinite probability sums and their
  analytic bounds are written arguments, not theorems in this module.
-/
import SyracuseCollision

namespace SyracuseDiagonal
open SyracuseCollision

theorem diagonal_advance (s : State) (a : Nat) (d : Int)
    (hs : Normalized s) : advance s a a d = ⟨s.p, s.q, (2 : Int)^a * d⟩ := by
  have hm : min (s.p + a) (s.q + a) = a := by
    rcases hs with hp | hq <;> omega
  simp [advance, hm]

def geom16 : Nat → Nat
  | 0 => 0
  | k + 1 => 16 * geom16 k + 1

theorem geom16_identity (k : Nat) : 15 * geom16 k + 1 = 16 ^ k := by
  induction k with
  | zero => simp [geom16]
  | succ k ih => simp only [geom16, Nat.pow_succ]; omega

theorem odd_weight_identity (k : Nat) :
    5 * (12 * geom16 k) = 4 * (16 ^ k - 1) := by
  have h := geom16_identity k
  omega

theorem even_weight_identity (k : Nat) :
    5 * (3 * geom16 k) = 16 ^ k - 1 := by
  have h := geom16_identity k
  omega

theorem parity_mass_bound (k mass : Nat)
    (h : mass = 12 * geom16 k ∨ mass = 3 * geom16 k) :
    5 * mass ≤ 4 * (16 ^ k - 1) := by
  have h1 := odd_weight_identity k
  have h2 := even_weight_identity k
  rcases h with h | h <;> omega

theorem two_even_mod_three (k : Nat) : (2 : Int) ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [he, Int.pow_add, Int.mul_emod, ih]
    decide

theorem two_odd_mod_three (k : Nat) : (2 : Int) ^ (2 * k + 1) % 3 = 2 := by
  rw [Int.pow_succ, Int.mul_emod, two_even_mod_three]
  decide

theorem critical_parity (u t : Int) (hu : u % 3 ≠ 0) (ht : t % 3 ≠ 0) :
    ((u + t) % 3 = 0 ↔ u % 3 ≠ t % 3) ∧
    ((2 * u + t) % 3 = 0 ↔ u % 3 = t % 3) := by
  omega

/-- Cleared-denominator form of the drift estimate for the critical
    valuation state: total continuation mass is at most four fifths. -/
theorem critical_budget (den low middle high r : Nat)
    (ht : low + middle + high = den) (hb : 5 * (middle + high) ≤ 4 * den) :
    den + r * low + (r + 5) * middle + (r + 1) * high ≤ (r + 5) * den := by
  have hs : r * low + r * middle + r * high = r * den := by
    rw [← Nat.mul_add, ← Nat.mul_add, ht]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem exact_power_three (n : Nat) :
    ∃ z : Int, (2 : Int) ^ (3 ^ n) + 1 = 3 ^ (n + 1) * z ∧ z % 3 = 1 := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨z, hz, hmod⟩ := ih
    let w : Int := 3 * (3 : Int)^n * 3^n * z * z - 3 * 3^n * z + 1
    refine ⟨z * w, ?_, ?_⟩
    · rw [Nat.pow_succ, Int.pow_mul]
      have hs : (3 : Int)^(n+1) = 3 * 3^n := by rw [Int.pow_succ]; omega
      rw [hs] at hz
      have hn : (3 : Int)^(n+1+1) = 9 * 3^n := by
        rw [Int.pow_succ, hs]
        omega
      rw [hn]
      exact cube_lift _ _ _ hz
    · have hw : w % 3 = 1 := by
        have he : w = 3 * (3^n * 3^n * z * z - 3^n * z) + 1 := by
          dsimp [w]
          grind
        rw [he]
        omega
      rw [Int.mul_emod, hmod, hw]
      decide

def alternatingGeom (x : Int) : Nat → Int
  | 0 => 0
  | m + 1 => 1 - x * alternatingGeom x m

theorem alternating_identity (x : Int) (m : Nat) :
    (x + 1) * alternatingGeom x m = 1 - (-x)^m := by
  induction m with
  | zero => simp [alternatingGeom]
  | succ m ih =>
    simp only [alternatingGeom, Int.pow_succ]
    grind

theorem alternating_mod_three (x : Int) (m : Nat) (hx : x % 3 = 2) :
    alternatingGeom x m % 3 = (m : Int) % 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [alternatingGeom, Int.natCast_add, Int.natCast_one]
    rw [Int.sub_emod, Int.mul_emod, hx, ih]
    omega

theorem odd_power_factor (x : Int) (m : Nat) (hx : x % 3 = 2)
    (hm : m % 2 = 1) :
    x^m + 1 = (x + 1) * alternatingGeom x m ∧
      alternatingGeom x m % 3 = (m : Int) % 3 := by
  have h := alternating_identity x m
  rw [Int.neg_pow, hm] at h
  simp only [Int.pow_one, Int.neg_one_mul] at h
  exact ⟨by omega, alternating_mod_three x m hx⟩

/-- Parametrized exact valuation: for odd m not divisible by three,
    v3(2^(3^n*m)+1)=n+1. The witness states the exact quotient property. -/
theorem exact_odd_power (n m : Nat) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) :
    ∃ z : Int, (2 : Int)^(3^n * m) + 1 = 3^(n+1) * z ∧ z % 3 ≠ 0 := by
  obtain ⟨z, hz, hmod⟩ := exact_power_three n
  have hp : (3 : Int)^(n+1) % 3 = 0 := by simp [Int.pow_succ]
  have hh := congrArg (fun v : Int => v % 3) hz
  rw [Int.add_emod, Int.mul_emod, hp] at hh
  have hx : (2 : Int)^(3^n) % 3 = 2 := by omega
  obtain ⟨hf, hg⟩ := odd_power_factor ((2 : Int)^(3^n)) m hx hm2
  refine ⟨z * alternatingGeom ((2 : Int)^(3^n)) m, ?_, ?_⟩
  · rw [Int.pow_mul, hf, hz, Int.mul_assoc]
  · rw [Int.mul_emod, hmod, hg]
    omega

theorem three_power_linear (j : Nat) : 2 * j + 1 ≤ 3 ^ j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

end SyracuseDiagonal
