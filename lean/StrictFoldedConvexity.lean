/-
  Strict convexity of the folded integer list in docs/STRICT-FOLDED-CONVEXITY.md.
  Core Lean 4. The extraction of this list from a Collatz cycle, and the
  entropy bound on the minimum, are written arguments.
-/
namespace StrictFoldedConvexity

set_option maxRecDepth 4096

def digit (y c : Int) : Prop :=
  (y % 2 = 1 ∧ c = 1) ∨ (y % 4 = 2 ∧ c = 2)

def gap (y : Nat → Int) (r : Nat) := y (r+1) - y r
def curv (y : Nat → Int) (r : Nat) := gap y (r+1) - gap y r
def rot (k p r : Nat) := if r+p < k then r+p else r+p-k
def clock (k p r : Nat) := if r+p < k then 1 else 2

/-- Positive equal-spaced triples cannot acquire positive curvature.
    The case with two even endpoints and an odd centre would require
    an endpoint divisible by four. -/
theorem no_rise {x y z a b c : Int}
    (hx : digit x a) (hy : digit y b) (hz : digit z c)
    (hle : z - 2*y + x ≤ 0) : 3*(z-2*y+x) + (c-2*b+a) ≤ 0 := by
  unfold digit at *
  omega

private theorem mod_eight (n : Nat) : 3^n % 8 = 1 ∨ 3^n % 8 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- The arc of zero curvature would have to end back at its initial
    gap with a single unit of forcing at the beginning. -/
theorem no_return {t n g : Nat} (ht : 3 ≤ t)
    (he : 2^t * g = 3^n * (g+1)) : False := by
  have hd : 3^n ∣ 2^t*g := ⟨g+1, he⟩
  obtain ⟨v, hv⟩ := ((show Nat.Coprime 3 2 by decide).pow n t).dvd_of_dvd_mul_left hd
  have hw : 2^t * v = g + 1 := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3) (n := n))
    rw [Nat.mul_left_comm, ← hv, he]
  have hv1 : v ∣ 1 := (Nat.dvd_add_iff_right (show v ∣ g from ⟨3^n, by rw [hv, Nat.mul_comm]⟩)).mpr
    ⟨2^t, by rw [← hw, Nat.mul_comm]⟩
  have h1 := Nat.dvd_one.mp hv1
  rw [h1, Nat.mul_one] at hv hw
  have h8 : 8 ∣ 2^t := Nat.pow_dvd_pow 2 ht
  have h3 := mod_eight n
  omega

/-- The last field expresses the single-cycle hypothesis as propagation
    of every forward-closed predicate from any one rank. -/
structure Fold (k p : Nat) where
  hp : 0 < p
  hpk : p+1 < k
  y : Nat → Int
  c : Nat → Int
  classAt : ∀ i, i < k → digit (y i) (c i)
  initial : c 0 = 2
  high : ∀ i, i ≤ k → y (k+i) = 2 * y i
  highC : ∀ i, i ≤ 1 → c (k+i) = 2 * c i
  inc : ∀ i, i < k → 0 < gap y i
  edge : ∀ i, i ≤ k+1 → 2*y (i+p) = 3*y i+c i
  single : ∀ (P : Nat → Prop) (i : Nat), i < k → P i →
    (∀ j, j < k → P j → P (rot k p j)) → ∀ j, j < k → P j

namespace Fold
variable {k p : Nat} (F : Fold k p)
include F

theorem edges {r : Nat} (hr : r < k) :
    (2:Int)^clock k p r * gap F.y (rot k p r) =
      3 * gap F.y r + (F.c (r+1) - F.c r) ∧
    (2:Int)^clock k p r * curv F.y (rot k p r) =
      3 * curv F.y r + (F.c (r+2) - 2*F.c (r+1) + F.c r) := by
  have hp := F.hpk
  have a := F.edge r (by omega)
  have b := F.edge (r+1) (by omega)
  have c := F.edge (r+2) (by omega)
  rw [Nat.add_right_comm r 1 p] at b
  rw [Nat.add_right_comm r 2 p] at c
  unfold clock rot curv gap
  simp only [show ∀ j : Nat, j+1+1 = j+2 from fun _ => rfl]
  split
  · simp only [Int.pow_succ, Int.pow_zero]
    omega
  · have h (i : Nat) (hi : i ≤ 2) :
        F.y (r+p+i) = 2 * F.y (r+p-k+i) := by
      rw [show r+p+i = k+(r+p-k+i) by omega]
      exact F.high _ (by omega)
    rw [h 2 (by decide)] at c
    rw [h 1 (by decide)] at b
    have hh := h 0 (by decide)
    simp only [Nat.add_zero] at hh
    simp only [Int.pow_succ, Int.pow_zero]
    omega

theorem gain_only_at_cut {r : Nat} (hr : r < k)
    (h : curv F.y r ≤ 0) (hh : 0 < curv F.y (rot k p r)) :
    r = k-2 ∧ curv F.y r = 0 := by
  have a := (F.edges hr).2
  have pos : 2 ≤ (2:Int)^clock k p r * curv F.y (rot k p r) := by
    cases hc : clock k p r with
    | zero => unfold clock at hc; split at hc <;> omega
    | succ n =>
      rw [Int.pow_succ']
      have := Int.mul_pos (show 0 < (2:Int)^n from Int.pow_pos (by decide)) hh
      rw [Int.mul_assoc]
      omega
  have x := F.classAt r hr
  have hpk := F.hpk
  have hp := F.hp
  have ck : F.c k = 4 := by simpa [F.initial] using F.highC 0 (by decide)
  by_cases hl : r + 2 < k
  · have hn := no_rise x (F.classAt (r+1) (by omega)) (F.classAt (r+2) hl)
    have hw : F.y (r+2) - 2*F.y (r+1) + F.y r = curv F.y r := by
      unfold curv gap
      rw [show r+1+1 = r+2 by rfl]
      omega
    rw [hw] at hn
    omega
  by_cases he : r + 2 = k
  · have y := F.classAt (r+1) (by omega)
    rw [he] at a
    unfold digit at x y
    omega
  · have z := F.classAt 1 (by omega)
    rw [show r+1 = k by omega, show r+2 = k+1 by omega, F.highC 1 (by decide)] at a
    unfold digit at x z
    omega

theorem some_positive : ∃ r, r < k ∧ 0 < curv F.y r := by
  have hpk := F.hpk
  have hp := F.hp
  apply Classical.byContradiction
  intro hn
  have le (i : Nat) (hi : i ≤ k) : gap F.y i ≤ gap F.y 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hl := ih (by omega)
      have h : curv F.y i ≤ 0 :=
        Int.le_of_not_gt (fun h => hn ⟨i, hi, h⟩)
      unfold curv at h
      omega
  have u := le k (by omega)
  have v := F.inc 0 (by omega)
  have w := F.high 0 (by omega)
  have t := F.high 1 (by omega)
  simp only [gap, Nat.add_zero, Nat.zero_add] at u v w
  omega

/-- The equation carried by the arc beginning just after k-1.
    The last alternative excludes the one-step arc at k-2. -/
def trace (r : Nat) : Prop :=
  curv F.y r = 0 → ∃ t n : Nat,
    (2:Int)^t * gap F.y r = (3:Int)^n * (gap F.y (k-1) + 1) ∧
    2 ≤ t ∧ (3 ≤ t ∨ r ≠ k-2)

theorem trace_step (hz : curv F.y (k-2) = 0)
    {r : Nat} (hr : r < k) (ih : F.trace r) : F.trace (rot k p r) := by
  intro h0
  have hp := F.hp
  have hpk := F.hpk
  obtain ⟨s, d⟩ := F.edges hr
  rw [h0, Int.mul_zero] at d
  have x := F.classAt r hr
  have ck : F.c k = 4 := by simpa [F.initial] using F.highC 0 (by decide)
  by_cases hl : r+2 < k
  · have y := F.classAt (r+1) (by omega)
    have z := F.classAt (r+2) hl
    unfold digit at x y z
    have he : curv F.y r = 0 := by omega
    have hc : F.c (r+1) = F.c r := by omega
    rw [hc, Int.sub_self, Int.add_zero] at s
    obtain ⟨t, n, a, ht, _⟩ := ih he
    have hb : 0 < clock k p r := by unfold clock; split <;> decide
    refine ⟨t + clock k p r, n+1, ?_, by omega, Or.inl (by omega)⟩
    rw [Int.pow_add, Int.mul_assoc, s, Int.mul_left_comm, a, Int.pow_succ', Int.mul_assoc]
  by_cases he : r+2 = k
  · have y := F.classAt (r+1) (by omega)
    have hd : curv F.y r = 0 := by rw [show r = k-2 by omega, hz]
    rw [he] at d
    unfold digit at x y
    omega
  · have z := F.classAt 1 (by omega)
    have h1 : r+1 = k := by omega
    rw [h1, show r+2 = k+1 by omega, F.highC 1 (by decide)] at d
    unfold digit at x z
    have hc : F.c r = 1 := by omega
    have hb : clock k p r = 2 := by unfold clock; split <;> omega
    rw [hb, h1, ck, hc] at s
    refine ⟨2, 1, ?_, by decide, Or.inr ?_⟩
    · rw [show k-1 = r by omega, Int.pow_one]
      omega
    · unfold rot
      split <;> omega

theorem no_cut_tie : curv F.y (k-2) ≠ 0 := by
  intro hz
  have hp := F.hp
  have hpk := F.hpk
  obtain ⟨r, hr, pos⟩ := F.some_positive
  have base : F.trace r := by intro h; omega
  have arc := F.single F.trace r hr base (fun _ hj => F.trace_step hz hj)
    (k-2) (by omega)
  obtain ⟨t, n, he, _, ht⟩ := arc hz
  unfold curv at hz
  rw [show k-2+1 = k-1 by omega] at hz
  rw [show gap F.y (k-2) = gap F.y (k-1) by omega] at he
  have hpos := F.inc (k-1) (by omega)
  apply no_return (n := n) (g := (gap F.y (k-1)).toNat) (t := t) (by omega)
  apply Int.natCast_inj.mp
  simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add,
    Int.toNat_of_nonneg (Int.le_of_lt hpos), Int.cast_ofNat_Int]
  exact he

theorem strict (i : Nat) (hi : i < k) : gap F.y i < gap F.y (i+1) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨r, hr, hpos⟩ := F.some_positive
  have hn : curv F.y i ≤ 0 := by unfold curv; omega
  have stays (j : Nat) (hj : j < k) (hw : curv F.y j ≤ 0) :
      curv F.y (rot k p j) ≤ 0 := by
    apply Int.le_of_not_gt
    intro hu
    obtain ⟨hcut, ht⟩ := F.gain_only_at_cut hj hw hu
    rw [hcut] at ht
    exact F.no_cut_tie ht
  have := F.single (fun j => curv F.y j ≤ 0) i hi hn stays r hr
  omega

theorem gap_growth (i : Nat) (hi : i ≤ k) : gap F.y 0 + i ≤ gap F.y i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    have := F.strict i (by omega)
    omega

theorem size_bounds :
    (k:Int) ≤ gap F.y 0 ∧
    (k:Int) * gap F.y 0 ≤ F.y 0 ∧
    3 * (k:Int) * k - k ≤ 2 * F.y 0 := by
  have hp := F.hp
  have hpk := F.hpk
  have bounds (i : Nat) (hi : i ≤ k) :
      2 * F.y 0 + 2 * (i:Int) * gap F.y 0 + (i:Int) * i - i ≤ 2 * F.y i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := F.gap_growth i (by omega)
      have prev := ih (by omega)
      rw [show gap F.y i = F.y (i+1) - F.y i by rfl] at step
      simp only [Int.natCast_succ, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      omega
  have h0 : F.y k = 2 * F.y 0 := by simpa only [Nat.add_zero] using F.high 0 (by omega)
  have hg : gap F.y k = 2 * gap F.y 0 := by
    unfold gap
    rw [F.high 1 (by omega), h0, Nat.zero_add, Int.mul_sub]
  have hl := F.gap_growth k (by omega)
  have hk : (k:Int) ≤ gap F.y 0 := by omega
  have hv := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ (k:Int) by omega)
  have hw := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ k by omega)
    (show 0 ≤ (k:Int) by omega)
  have hi := bounds k (by omega)
  rw [Int.mul_assoc] at hi
  rw [Int.mul_assoc]
  rw [Int.mul_one] at hw
  omega

end Fold

set_option exponentiation.threshold 2048

/-- Bracket log base two of three, and bound the entropy ratio using
    the lower slope in the numerator and an upper bound in each term
    of the denominator. -/
theorem entropy_inputs :
    (2:Nat)^1054 < 3^665 ∧ 3^306 < 2^485 ∧
    11729 * (10 * (2*665-1054) * 485 + 9 * (2*485-3*306) * 665)
    < 10000 * 6 * 306 * 1054 := by decide

#print axioms no_rise
#print axioms no_return
#print axioms Fold.edges
#print axioms Fold.gain_only_at_cut
#print axioms Fold.trace_step
#print axioms Fold.no_cut_tie
#print axioms Fold.strict
#print axioms Fold.size_bounds
#print axioms entropy_inputs
end StrictFoldedConvexity
