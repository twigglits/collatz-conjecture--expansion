/-
  Finite arithmetic for docs/POWER-SAVING-DESCENT.md.

  First passages (Sections 2 to 4 of the note): the exact affine lower
  bound and the bounded-distortion inequality for the shortcut map along
  an orbit that stays above a height, and the uniqueness of a power of
  three in a short ratio interval.

  Fixed times (Section 5): the congruence forced by a common image, the
  size of the image at a marked odd time, and the finite Cauchy--Schwarz
  step that turns a collision count into a transfer bound.  The
  fixed-total injectivity and rank estimate are the existing roots
  `fixed_total_injective` and `ranked_square_bound` of SyracuseEnergy.lean.

  Probability assembly, the binomial tail, the real-variable estimates
  and the chain of stages remain written mathematics.  Standalone core
  Lean; no external theorem or native evaluation.
-/
namespace PowerSavingDescent

/-- Shortcut Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterates of the shortcut map. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => iter t (T n)

/-- Number of odd inputs among the first `t` shortcut steps. -/
def odds : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, n => n % 2 + odds t (T n)

theorem T_even (x : Nat) (hx : x % 2 = 0) : x = 2 * T x := by
  unfold T; rw [if_pos hx]; omega

theorem T_odd (x : Nat) (hx : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

/-- One step at most halves. -/
theorem half_le_T (x : Nat) : x ≤ 2 * T x := by
  by_cases hx : x % 2 = 0
  · have := T_even x hx; omega
  · have := T_odd x (by omega); omega

/-- The affine lower bound: `3^k x ≤ 2^u T^u(x)`, `k` the number of odd steps. -/
theorem affine_lower (u : Nat) : ∀ x : Nat, 3 ^ odds u x * x ≤ 2 ^ u * iter u x := by
  induction u with
  | zero => intro x; simp [odds, iter]
  | succ u ih =>
    intro x
    have h := ih (T x)
    by_cases hx : x % 2 = 0
    · have hT := T_even x hx
      simp only [odds, iter, hx, Nat.zero_add]
      generalize T x = y at h hT ⊢
      subst hT
      have e1 : 3 ^ odds u y * (2 * y) = 2 * (3 ^ odds u y * y) := by ac_rfl
      have e2 : 2 ^ (u + 1) * iter u y = 2 * (2 ^ u * iter u y) := by
        rw [Nat.pow_succ]; ac_rfl
      omega
    · have hx1 : x % 2 = 1 := by omega
      have hT := T_odd x hx1
      simp only [odds, iter, hx1]
      generalize T x = y at h hT ⊢
      have e1 : 3 ^ (1 + odds u y) * x = 3 ^ odds u y * (3 * x) := by
        rw [Nat.add_comm, Nat.pow_succ]; ac_rfl
      have e2 : 2 ^ (u + 1) * iter u y = 2 * (2 ^ u * iter u y) := by
        rw [Nat.pow_succ]; ac_rfl
      have e3 : 3 ^ odds u y * (3 * x) ≤ 3 ^ odds u y * (2 * y) :=
        Nat.mul_le_mul_left _ (by omega)
      have e4 : 3 ^ odds u y * (2 * y) = 2 * (3 ^ odds u y * y) := by ac_rfl
      omega

/-- Bounded distortion: if every iterate before time `u` is at least `h`,
    then `(3h)^k 2^u T^u(x) ≤ (3h+1)^k 3^k x`. -/
theorem distortion_upper (h u : Nat) : ∀ x : Nat, (∀ i, i < u → h ≤ iter i x) →
    (3 * h) ^ odds u x * (2 ^ u * iter u x)
      ≤ (3 * h + 1) ^ odds u x * (3 ^ odds u x * x) := by
  induction u with
  | zero => intro x _; simp [odds, iter]
  | succ u ih =>
    intro x hyp
    have hx0 : h ≤ x := by simpa [iter] using hyp 0 (Nat.succ_pos u)
    have hyp' : ∀ i, i < u → h ≤ iter i (T x) := by
      intro i hi
      have := hyp (i + 1) (by omega)
      simpa [iter] using this
    have hI := ih (T x) hyp'
    by_cases hx : x % 2 = 0
    · have hT := T_even x hx
      simp only [odds, iter, hx, Nat.zero_add]
      generalize T x = y at hI hT ⊢
      subst hT
      have e1 : (3 * h) ^ odds u y * (2 ^ (u + 1) * iter u y)
          = 2 * ((3 * h) ^ odds u y * (2 ^ u * iter u y)) := by
        rw [Nat.pow_succ]; ac_rfl
      have e2 : (3 * h + 1) ^ odds u y * (3 ^ odds u y * (2 * y))
          = 2 * ((3 * h + 1) ^ odds u y * (3 ^ odds u y * y)) := by ac_rfl
      omega
    · have hx1 : x % 2 = 1 := by omega
      have hT := T_odd x hx1
      simp only [odds, iter, hx1]
      generalize T x = y at hI hT ⊢
      generalize odds u y = k at hI ⊢
      generalize iter u y = z at hI ⊢
      have key : 3 * h * (2 * y) ≤ (3 * h + 1) * (3 * x) := by
        rw [hT, Nat.mul_add, Nat.add_mul]
        omega
      have s1 : (3 * h) ^ (1 + k) * (2 ^ (u + 1) * z)
          = ((3 * h) ^ k * (2 ^ u * z)) * (3 * h * 2) := by
        rw [Nat.add_comm 1 k, Nat.pow_succ, Nat.pow_succ]; ac_rfl
      have s2 : ((3 * h) ^ k * (2 ^ u * z)) * (3 * h * 2)
          ≤ ((3 * h + 1) ^ k * (3 ^ k * y)) * (3 * h * 2) := Nat.mul_le_mul_right _ hI
      have s3 : ((3 * h + 1) ^ k * (3 ^ k * y)) * (3 * h * 2)
          = ((3 * h + 1) ^ k * 3 ^ k) * (3 * h * (2 * y)) := by ac_rfl
      have s4 : ((3 * h + 1) ^ k * 3 ^ k) * (3 * h * (2 * y))
          ≤ ((3 * h + 1) ^ k * 3 ^ k) * ((3 * h + 1) * (3 * x)) :=
        Nat.mul_le_mul_left _ key
      have s5 : ((3 * h + 1) ^ k * 3 ^ k) * ((3 * h + 1) * (3 * x))
          = (3 * h + 1) ^ (1 + k) * (3 ^ (1 + k) * x) := by
        rw [Nat.add_comm 1 k, Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [s1, ← s5]
      exact Nat.le_trans s2 (s3 ▸ s4)

/-- A ratio interval shorter than three contains at most one power of three. -/
theorem one_power_of_three (A B k k' : Nat) (hA : A < 3 ^ k) (hB : 3 ^ k ≤ B)
    (hA' : A < 3 ^ k') (hB' : 3 ^ k' ≤ B) (h : B < 3 * A) : k = k' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have hp : 3 ^ (k + 1) ≤ 3 ^ k' := Nat.pow_le_pow_right (by decide) hlt
    rw [Nat.pow_succ] at hp
    omega
  · exact heq
  · have hp : 3 ^ (k' + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hgt
    rw [Nat.pow_succ] at hp
    omega

/-! ### Fixed times -/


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
