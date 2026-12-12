/-
  Core Lean for docs/INITIAL-RISE-COMPARISONS.md.  In the integral
  part of the reflected comparison a single edge has 3v = 2au + 1,
  where a = 2^(g-1). This file checks the two-step bound and its
  iteration, the bound at the cut, and the final exclusion.
-/
namespace InitialRiseComparisons

private theorem from_five {u v a : Nat} (hu : 1 < u)
    (odd : u % 2 = 1) (step : 3*v = 2*a*u+1) : 5 ≤ u := by
  apply Classical.byContradiction
  intro hn
  have : u = 3 := by omega
  subst u
  omega

theorem reflected_pair {u v w a b : Nat} (hu : 1 < u) (odd : u % 2 = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (step : 3*v = 2*a*u+1) (next : 3*w = 2*b*v+1) :
    2*w ≤ b*(a*u) := by
  have hf := from_five hu odd step
  have size : 4*b+6 ≤ b*(a*u) := by
    by_cases e : a = 1
    · subst a
      simp only [Nat.one_mul, Nat.mul_one] at step ⊢
      by_cases f : b = 1
      · subst b
        simp only [Nat.one_mul, Nat.mul_one] at next ⊢
        omega
      · have := Nat.mul_le_mul_left b (show 7 ≤ u by omega)
        omega
    · have := Nat.mul_le_mul_left b (Nat.mul_le_mul (show 2 ≤ a by omega) hf)
      omega
  have e := congrArg (fun t => b*t) step
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm b 3, Nat.mul_assoc 2 a u,
      Nat.mul_left_comm b 2] at e
  rw [Nat.mul_assoc] at next
  omega

/-- A finite path in the integral part of the comparison. -/
inductive Chain : Nat → Nat → Nat → Nat → Prop
  | nil (u : Nat) : Chain u u 0 1
  | cons {u v w a b n : Nat}
      (hu : 1 < u) (odd : u % 2 = 1) (ha : 1 ≤ a)
      (e : 3*v = 2*a*u+1) (tail : Chain v w n b) :
      Chain u w (n+1) (b*a)

theorem no_increase {u w n c : Nat} (h : Chain u w n c) :
    w ≤ c*u := by
  induction h with
  | nil => simp
  | @cons u v w a b n hu odd ha e tail ih =>
    have := Nat.mul_le_mul ha (show 1 ≤ u by omega)
    rw [Nat.mul_assoc] at e ⊢
    exact Nat.le_trans ih (Nat.mul_le_mul_left b (show v ≤ a*u by omega))

theorem decay (k : Nat) {u w n c : Nat} (len : 2*k ≤ n) (h : Chain u w n c) :
    2^k*w ≤ c*u := by
  induction k generalizing u w n c with
  | zero => simpa using no_increase h
  | succ k ih =>
    cases h with
    | nil => omega
    | @cons u v w a b n hu odd ha e tail =>
      cases tail with
      | nil => omega
      | @cons v z w d f n hv ov hd e' tail' =>
        have first := reflected_pair hu odd ha hd e e'
        have rest := ih (by omega : 2*k ≤ n) tail'
        rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc,
            Nat.mul_assoc (f*d), Nat.mul_assoc f]
        have p := Nat.mul_le_mul_left 2 rest
        rw [Nat.mul_left_comm 2 f] at p
        exact Nat.le_trans p (Nat.mul_le_mul_left f first)

/-- For a positive reflected value at D-1 let v be twice that value.
    The parity and divisibility hypotheses reflect the change of scale. -/
theorem before_cut {v f : Nat} (lt : v < 2*2^f)
    (even : 1 ≤ f → v % 2 = 0) (at_one : f = 1 → v % 4 = 0)
    (third : v % 3 ≠ 0) (bound : 3*v ≤ 4*2^f+2) :
    8*v ≤ 11*2^f := by
  by_cases h : 4 ≤ f
  · have : 16 ≤ 2^f := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · omega
  · have := at_one rfl
    omega
  · have := even (by decide)
    omega
  · have := even (by decide)
    omega

theorem at_cut {u f : Nat} (size : 5 ≤ u) (cap : u < 2^f)
    (bound : 8*(3*u) ≤ 11*2^f + 8) : 2*u ≤ 2^f := by
  have le : 3 ≤ f := by
    apply Classical.byContradiction
    intro h
    have : 2^f ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have : 8 ≤ 2^f := Nat.pow_le_pow_right (by decide : 0 < 2) le
  omega

/-- E = k+1, so the length assumption is t-E >= 2(E-1).
    A chain avoiding one would violate the strict comparison. -/
theorem impossible {t k u w c f : Nat}
    (time : 3*(k+1) ≤ t+2)
    (start : 2*u ≤ 2^f) (h : Chain u w (t-(k+1)) c)
    (win : 2^(k+1)*w > c*2^f) : False := by
  have le := decay k (by omega) h
  have upper := Nat.mul_le_mul_left c start
  rw [Nat.mul_left_comm] at upper
  rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc] at win
  omega

theorem smaller_lift {t d : Nat} (hd : 1 ≤ d) (ht : d < t) (m : Nat) (hm : 0 < m) :
    let x := 2^t*m-1
    let y := 2^(t-d)*m-1
    y < x ∧ 2^d * (4*y+1) < 4*x := by
  have de : 2^t*m = 2^d * (2^(t-d)*m) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega : d ≤ t)]
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := t-d)) hm
  have le : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have lo := Nat.mul_le_mul_right (2^(t-d)*m) le
  have e := congrArg (fun z => 2^d * z)
    (show (4*(2^(t-d)*m-1)+1)+3 = 4*(2^(t-d)*m) by omega)
  dsimp only at e ⊢
  rw [Nat.mul_add, Nat.mul_left_comm (2^d) 4] at e
  omega

#print axioms reflected_pair
#print axioms no_increase
#print axioms decay
#print axioms before_cut
#print axioms at_cut
#print axioms impossible
#print axioms smaller_lift
end InitialRiseComparisons
