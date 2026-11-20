/-
  Finite arithmetic for the power-saving descent theorem in
  docs/POWER-SAVING-DESCENT.md: the congruence forced by a common image,
  the size of the image at a marked odd time, and the finite
  Cauchy--Schwarz step that turns a collision count into a transfer bound.
  The fixed-total injectivity and rank estimate are the existing roots
  `fixed_total_injective` and `ranked_square_bound` of SyracuseEnergy.lean.
  Probability assembly, the binomial tail and the unrolled recursion remain
  written mathematics. Standalone core Lean; no external theorem or native
  evaluation.
-/
namespace PowerSavingDescent

/-- Two starts with one image at the same odd time and the same number of
    earlier odd steps have numerators congruent modulo `3 ^ n`. -/
theorem collision_congruence (t n x x' g g' z : Nat)
    (h : 2 ^ t * z = 3 ^ n * x + g) (h' : 2 ^ t * z = 3 ^ n * x' + g') :
    g % 3 ^ n = g' % 3 ^ n := by
  calc g % 3 ^ n = (3 ^ n * x + g) % 3 ^ n := (Nat.mul_add_mod ..).symm
    _ = (3 ^ n * x' + g') % 3 ^ n := by rw [← h, ← h']
    _ = g' % 3 ^ n := Nat.mul_add_mod ..

/-- If the odd state `z` is followed by one odd step and `d - 1` halvings,
    ending below `3 ^ (n + 1)`, then `z < 3 ^ n * 2 ^ d`. -/
theorem mark_image_bound (n d z y : Nat) (h : 3 * z + 1 = 2 ^ d * y)
    (hy : y < 3 ^ (n + 1)) : z < 3 ^ n * 2 ^ d := by
  have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have h1 : 2 ^ d * y < 2 ^ d * 3 ^ (n + 1) := Nat.mul_lt_mul_of_pos_left hy hpos
  have h2 : 2 ^ d * 3 ^ (n + 1) = 3 * (3 ^ n * 2 ^ d) := by
    rw [Nat.pow_succ]; ac_rfl
  omega

/-- The image range fits in a binary scale. -/
theorem scale_bound (n d e : Nat) (h : 3 ^ n ≤ 2 ^ e) :
    3 ^ n * 2 ^ d ≤ 2 ^ (d + e) := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ d) (2 ^ e)]
  exact Nat.mul_le_mul_right _ h

def sum : List Nat → Nat
  | [] => 0
  | c :: l => c + sum l

def sumSq : List Nat → Nat
  | [] => 0
  | c :: l => c * c + sumSq l

theorem two_mul_le (a c : Nat) : 2 * (c * a) ≤ c * c + a * a := by
  rcases Nat.le_total a c with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc := Nat.mul_comm e a
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc := Nat.mul_comm e c
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem cross_bound (c : Nat) (l : List Nat) :
    2 * (c * sum l) ≤ l.length * (c * c) + sumSq l := by
  induction l with
  | nil => simp [sum, sumSq]
  | cons a l ih =>
    have h := two_mul_le a c
    simp only [sum, sumSq, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- Finite Cauchy--Schwarz: the square of a sum of `k` multiplicities is
    at most `k` times the sum of their squares. -/
theorem cauchy_schwarz_list (l : List Nat) :
    sum l * sum l ≤ l.length * sumSq l := by
  induction l with
  | nil => simp [sum, sumSq]
  | cons c l ih =>
    have h := cross_bound c l
    have hc := Nat.mul_comm (sum l) c
    simp only [sum, sumSq, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- Multiplicities of at most `K` hit targets, with collision count at
    most `C`: the number of hits is at most the square root of `K * C`. -/
theorem transfer_square (l : List Nat) (K C : Nat)
    (hK : l.length ≤ K) (hC : sumSq l ≤ C) :
    sum l * sum l ≤ K * C :=
  Nat.le_trans (cauchy_schwarz_list l) (Nat.mul_le_mul hK hC)

/-- The transfer bound in the normalization of the note: a collision count
    with `3 ^ (n + 1) * C ≤ (2 * n + 3) * 4 ^ t` gives
    `3 ^ (n + 1) * hits ^ 2 ≤ (2 * n + 3) * 4 ^ t * K`. -/
theorem transfer_bound (l : List Nat) (K C n t : Nat)
    (hK : l.length ≤ K) (hC : sumSq l ≤ C)
    (hE : 3 ^ (n + 1) * C ≤ (2 * n + 3) * 4 ^ t) :
    3 ^ (n + 1) * (sum l * sum l) ≤ (2 * n + 3) * 4 ^ t * K := by
  have h1 : 3 ^ (n + 1) * (sum l * sum l) ≤ 3 ^ (n + 1) * (K * C) :=
    Nat.mul_le_mul_left _ (transfer_square l K C hK hC)
  have h2 : 3 ^ (n + 1) * (K * C) = 3 ^ (n + 1) * C * K := by ac_rfl
  have h3 : 3 ^ (n + 1) * C * K ≤ (2 * n + 3) * 4 ^ t * K :=
    Nat.mul_le_mul_right _ hE
  omega

end PowerSavingDescent
