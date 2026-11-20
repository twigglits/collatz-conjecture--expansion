/-
  Finite arithmetic for the unrestricted quadratic collision-energy bound.
  The counting method is from Naoufal El Jaouhari's October 2026 manuscript,
  cited in docs/PROFINITE-ERGODICITY.md, Proposition 2.10. This local file
  proves word injectivity, the finite rank estimate, and moment algebra.
  Infinite sums, Cauchy--Schwarz, and Lp interpolation remain written proofs.
  Standalone core Lean; no external theorem or native evaluation.
-/
namespace SyracuseEnergy

/-- Words are stored in reverse outermost-first order. -/
def total : List Nat → Nat
  | [] => 0
  | a :: w => a + total w

def numerator : List Nat → Nat
  | [] => 0
  | a :: w => 2 ^ a * numerator w + 3 ^ w.length

def Positive (w : List Nat) : Prop := ∀ a ∈ w, 0 < a

theorem power_three_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem numerator_odd (a : Nat) (w : List Nat) (h : Positive (a :: w)) :
    numerator (a :: w) % 2 = 1 := by
  have ha : 0 < a := h a (by simp)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp [numerator, Nat.pow_succ, Nat.add_mod, Nat.mul_mod, power_three_odd]

theorem odd_power_cancellation (a b u v : Nat)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      have he : (2 ^ (b + 1) * v) % 2 = 0 := by
        simp [Nat.pow_succ, Nat.mul_mod]
      simp only [Nat.pow_zero, Nat.one_mul] at h
      rw [← h] at he
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have he : (2 ^ (a + 1) * u) % 2 = 0 := by
        simp [Nat.pow_succ, Nat.mul_mod]
      simp only [Nat.pow_zero, Nat.one_mul] at h
      rw [h] at he
      omega
    | succ b =>
      have ha : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by
        rw [Nat.pow_succ]; ac_rfl
      have hb : 2 ^ (b + 1) * v = 2 * (2 ^ b * v) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [ha, hb] at h
      obtain ⟨hab, huv⟩ := ih b (by omega)
      exact ⟨by omega, huv⟩

/-- At a fixed length and total, the integer numerator identifies the word. -/
theorem fixed_total_injective (u v : List Nat) (hu : Positive u) (hv : Positive v)
    (hl : u.length = v.length) (ht : total u = total v)
    (hb : numerator u = numerator v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have huv : u.length = v.length := by simpa using hl
      have hpu : Positive u := by intro x hx; exact hu x (by simp [hx])
      have hpv : Positive v := by intro x hx; exact hv x (by simp [hx])
      cases u with
      | nil =>
        cases v with
        | nil => simp_all [total]
        | cons c v => simp at huv
      | cons c u =>
        cases v with
        | nil => simp at huv
        | cons d v =>
          have hprod : 2 ^ a * numerator (c :: u) = 2 ^ b * numerator (d :: v) := by
            change 2 ^ a * numerator (c :: u) + 3 ^ (c :: u).length =
              2 ^ b * numerator (d :: v) + 3 ^ (d :: v).length at hb
            rw [huv] at hb
            omega
          obtain ⟨hab, hnum⟩ := odd_power_cancellation a b _ _
            (numerator_odd c u hpu) (numerator_odd d v hpv) hprod
          have htot : total (c :: u) = total (d :: v) := by
            simp only [total] at ht ⊢
            omega
          have heq := ih (d :: v) hpu hpv huv htot hnum
          simp [hab, heq]

/-- Adjoining an outer letter: its exponent changes the total, not B. -/
theorem append_outer (w : List Nat) (a : Nat) :
    total (w ++ [a]) = total w + a ∧
    numerator (w ++ [a]) = 2 ^ total w + 3 * numerator w := by
  induction w with
  | nil => simp [total, numerator]
  | cons b w ih =>
    simp only [List.cons_append, total, numerator, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add]
    rw [ih.1, ih.2, Nat.pow_add, Nat.pow_succ]
    constructor <;> grind

theorem quotient_injective (b c q : Nat) (hr : b % q = c % q)
    (hd : b / q = c / q) : b = c := by
  have hb := Nat.mod_add_div b q
  have hc := Nat.mod_add_div c q
  rw [hr, hd] at hb
  omega

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

/-- The jth of m distinct, increasingly ordered nonnegative quotients
    is at least j; the resulting square bound retains the linear term. -/
theorem ranked_square_bound (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → i ≤ f i) :
    n * n ≤ n + 2 * prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have hi := ih (by intro i hi; exact h i (by omega))
    have hn := h n (by omega)
    simp only [prefixSum]
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

def momentQ (n : Int) : Int := 16 * n ^ 2 + 4 * n
def momentM (n : Int) : Int := 5 * n ^ 2 - n
def momentS (n : Int) : Int := 76 * n ^ 3 + 3 * n ^ 2 - 19 * n

theorem moment_q_step (n : Int) :
    momentQ (n + 1) = momentQ n + 32 * n + 20 := by
  simp only [momentQ]; grind

theorem moment_m_step (n : Int) :
    momentM (n + 1) = momentM n + 10 * n + 4 := by
  simp only [momentM]; grind

theorem moment_s_step (n : Int) :
    momentS (n + 1) = momentS n + 24 * momentM n +
      108 * n ^ 2 + 258 * n + 60 := by
  simp only [momentS, momentM]; grind

/-- Clear denominators in E[A(A+1)(1+2y)]/n. -/
theorem energy_polynomial (n : Int) :
    9 * momentQ n + 108 * n + 18 * momentM n + 2 * momentS n =
      n * (152 * n ^ 2 + 240 * n + 88) := by
  simp only [momentQ, momentM, momentS]; grind

theorem quadratic_coefficient_bound (n : Nat) (hn : 1 ≤ n) :
    152 * n ^ 2 + 240 * n + 88 ≤ 480 * n ^ 2 := by
  have hsq : n ≤ n ^ 2 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul_left n hn
  omega

end SyracuseEnergy
