/-
  Arithmetic for record-minimum transfer. The probability assembly,
  real tail estimates and iteration remain written mathematics.
  This module does not prove the Collatz conjecture.
-/
import SyracuseEnergy

namespace RecordMinimumTransfer
open SyracuseEnergy

/-- Chronological odd-step gaps, with every earlier odd state at least
    the terminal value. The affine relation includes the actual +1. -/
def RecordChain : List Nat → Nat → Nat → Prop
  | [], x, z => x = z
  | a :: w, x, z =>
      0 < a ∧ z ≤ x ∧
        ∃ y, 3 * x + 1 = 2 ^ a * y ∧ RecordChain w y z

def SuffixContracting : List Nat → Prop
  | [] => True
  | a :: w =>
      3 ^ (a :: w).length ≤ 2 ^ total (a :: w) ∧ SuffixContracting w

theorem chain_affine (w : List Nat) (x z : Nat)
    (h : RecordChain w x z) :
    2 ^ total w * z = 3 ^ w.length * x + numerator w := by
  induction w generalizing x with
  | nil => simp_all [RecordChain, total, numerator]
  | cons a w ih =>
    obtain ⟨ha, hx, y, hxy, hy⟩ := h
    have ht := ih y hy
    simp only [total, numerator, List.length_cons, Nat.pow_add, Nat.pow_succ]
    have hh := congrArg (fun v => 3 ^ w.length * v) hxy
    grind

theorem endpoint_forces_contraction (P Q x z G : Nat) (hz : 0 < z)
    (hx : z ≤ x) (h : P * z = Q * x + G) : Q ≤ P := by
  have h1 : Q * z ≤ P * z :=
    Nat.le_trans (Nat.mul_le_mul_left Q hx) (by omega)
  exact Nat.le_of_mul_le_mul_right h1 hz

theorem record_suffixes (w : List Nat) (x z : Nat) (hz : 0 < z)
    (h : RecordChain w x z) : SuffixContracting w := by
  induction w generalizing x with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨ha, hx, y, hxy, hy⟩ := h
    exact ⟨endpoint_forces_contraction _ _ _ _ _ hz hx
      (chain_affine _ _ _ ⟨ha, hx, y, hxy, hy⟩), ih y hy⟩

/-- Each reversed prefix has multiplier at most one, so the complete
    additive correction is at most one third of the odd-step count. -/
theorem numerator_record_bound (w : List Nat) (h : SuffixContracting w) :
    3 * numerator w ≤ w.length * 2 ^ total w := by
  induction w with
  | nil => simp [numerator, total]
  | cons a w ih =>
    have ht := Nat.mul_le_mul_left (2 ^ a) (ih h.2)
    have hc := h.1
    simp only [numerator, total, List.length_cons, Nat.pow_add, Nat.pow_succ] at hc ⊢
    grind

theorem actual_record_correction (w : List Nat) (x z : Nat)
    (hz : 0 < z) (h : RecordChain w x z) :
    3 * numerator w ≤ w.length * 2 ^ total w :=
  numerator_record_bound w (record_suffixes w x z hz h)

theorem record_slope (P Q x z G : Nat) (hP : 0 < P)
    (hx : z < x) (h : P * z = Q * x + G) : Q < P := by
  by_cases hQP : Q < P
  · exact hQP
  · have h1 : P * z < P * x := Nat.mul_lt_mul_of_pos_left hx hP
    have h2 : P * x ≤ Q * x := Nat.mul_le_mul_right x (by omega)
    omega

/-- Written fibre ordering supplies the rank hypothesis. This is the
    linear cardinality bound, with all denominators cleared. -/
theorem ranked_fibre_cap (f : Nat → Nat) (M Q P n : Nat)
    (hrank : ∀ i, i < M → i * Q ≤ f i)
    (hcap : ∀ i, i < M → 3 * f i ≤ n * P) :
    3 * Q * M ≤ 3 * Q + n * P := by
  cases M with
  | zero => simp
  | succ M =>
    have h1 := Nat.mul_le_mul_left 3 (hrank M (by omega))
    have h2 := hcap M (by omega)
    have he : 3 * (M * Q) = 3 * Q * M := by ac_rfl
    rw [he] at h1
    rw [Nat.mul_succ]
    omega

theorem sum_fibre_caps (counts : List Nat) (a b : Nat)
    (h : ∀ c ∈ counts, a * c ≤ b) :
    a * counts.sum ≤ b * counts.length := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (by intro d hd; exact h d (by simp [hd]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

theorem source_annulus_scale (P Q X x z G B : Nat) (hP : 0 < P)
    (hX : X ≤ 2 * x) (h : P * z = Q * x + G)
    (hB : P * B = Q * X) : B ≤ 2 * z := by
  have h1 := Nat.mul_le_mul_left Q hX
  have h2 : P * B ≤ P * (2 * z) := by
    rw [hB]
    have h3 : P * (2 * z) = 2 * (Q * x + G) := by
      calc P * (2 * z) = 2 * (P * z) := by ac_rfl
           _ = 2 * (Q * x + G) := by rw [h]
    rw [h3]
    have h4 : Q * (2 * x) = 2 * (Q * x) := by ac_rfl
    rw [h4] at h1
    omega
  exact Nat.le_of_mul_le_mul_left h2 hP

theorem record_image_cap (P Q X x z G B n : Nat)
    (hQ : 0 < Q) (hx : x < X)
    (h : P * z = Q * x + G) (hB : P * B = Q * X)
    (hG : 3 * G ≤ n * P) : z < B + n := by
  have hxQ := Nat.mul_lt_mul_of_pos_left hx hQ
  have hx3 := Nat.mul_lt_mul_of_pos_left hxQ (by decide : 0 < 3)
  have he1 : P * (3 * z) = 3 * (Q * x) + 3 * G := by
    calc P * (3 * z) = 3 * (P * z) := by ac_rfl
         _ = 3 * (Q * x) + 3 * G := by rw [h, Nat.mul_add]
  have he2 : P * (3 * B + n) = 3 * (Q * X) + n * P := by
    rw [Nat.mul_add]
    have hb : P * (3 * B) = 3 * (Q * X) := by
      calc P * (3 * B) = 3 * (P * B) := by ac_rfl
           _ = 3 * (Q * X) := by rw [hB]
    rw [hb, Nat.mul_comm P n]
  have hlt : P * (3 * z) < P * (3 * B + n) := by
    rw [he1, he2]
    omega
  have hh := Nat.lt_of_mul_lt_mul_left hlt
  omega

theorem chernoff_margin : 11 * 10 ^ 20 < 10 * 9 ^ 9 * 11 ^ 11 := by decide

theorem logarithm_three_bracket : 3 ^ 5 < 2 ^ 8 := by decide

theorem scale_ratio_margin : 93 * 16 < 15 * 100 := by decide

theorem annular_factor_bound (s : Nat) (hs : 2 ≤ s) :
    24 + 4 * s + 4 * (s * s) ≤ 12 * (s * s) := by
  have h1 : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs
  have h2 : 4 ≤ s * s := Nat.mul_le_mul hs hs
  omega

theorem scale_step_decreases (s : Nat) (hs : 64 < s) :
    15 * s / 16 + 4 < s := by omega

def walk (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => walk f t (f x)

theorem walk_add (f : Nat → Nat) (a b x : Nat) :
    walk f (a + b) x = walk f b (walk f a x) := by
  induction a generalizing x with
  | zero => simp [walk]
  | succ a ih => simpa [walk, Nat.succ_add] using ih (f x)

/-- A first entrance below a floor cannot repeat any earlier state. -/
theorem first_entry_distinct (f : Nat → Nat) (h u x i j : Nat)
    (hbefore : ∀ t, t < u → h ≤ walk f t x)
    (henter : walk f u x < h) (hij : i < j) (hju : j ≤ u) :
    walk f i x ≠ walk f j x := by
  intro heq
  have hh := congrArg (walk f (u - j)) heq
  rw [← walk_add, ← walk_add] at hh
  have hj : j + (u - j) = u := by omega
  rw [hj] at hh
  have hi : i + (u - j) < u := by omega
  have hp := hbefore _ hi
  rw [hh] at hp
  omega

def prodPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodPrefix f k * f k

theorem distortion_factor (r v : Nat) (hv : r ≤ 3 * v) :
    r * (3 * v + 1) ≤ (r + 1) * (3 * v) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Sorting distinct odd states above h supplies v(i)>=h+i.
    The rational distortion product then telescopes. -/
theorem ordered_distortion (v : Nat → Nat) (h k : Nat)
    (hv : ∀ i, i < k → h + i ≤ v i) :
    (3 * h) * prodPrefix (fun i => 3 * v i + 1) k ≤
      (3 * h + k) * prodPrefix (fun i => 3 * v i) k := by
  induction k with
  | zero => simp [prodPrefix]
  | succ k ih =>
    have hi := ih (by intro i hi; exact hv i (by omega))
    have hvalue := hv k (by omega)
    have hs := distortion_factor (3 * h + k) (v k) (by omega)
    simp only [prodPrefix]
    calc
      (3 * h) * (prodPrefix (fun i => 3 * v i + 1) k * (3 * v k + 1))
          = ((3 * h) * prodPrefix (fun i => 3 * v i + 1) k) * (3 * v k + 1) := by ac_rfl
      _ ≤ ((3 * h + k) * prodPrefix (fun i => 3 * v i) k) * (3 * v k + 1) :=
        Nat.mul_le_mul_right _ hi
      _ = ((3 * h + k) * (3 * v k + 1)) * prodPrefix (fun i => 3 * v i) k := by ac_rfl
      _ ≤ ((3 * h + k + 1) * (3 * v k)) * prodPrefix (fun i => 3 * v i) k :=
        Nat.mul_le_mul_right _ hs
      _ = (3 * h + (k + 1)) * (prodPrefix (fun i => 3 * v i) k * (3 * v k)) := by
        simp only [Nat.add_assoc]
        ac_rfl

def sumPowersThree : Nat → Nat
  | 0 => 0
  | k + 1 => sumPowersThree k + 3 ^ k

theorem finite_geometric_sum (k : Nat) :
    2 * sumPowersThree k + 1 = 3 ^ k := by
  induction k with
  | zero => simp [sumPowersThree]
  | succ k ih =>
    simp only [sumPowersThree, Nat.pow_succ]
    omega

theorem passage_count_margin (h X N : Nat) (hN : 1 ≤ N)
    (hX : 2 * h ≤ X) :
    2 * h * (N + 1) + N * X ≤ 3 * N * X := by
  have hn : N + 1 ≤ 2 * N := by omega
  have h1 := Nat.mul_le_mul_left h hn
  have h2 := Nat.mul_le_mul_left N hX
  have e1 : h * (2 * N) = N * (2 * h) := by ac_rfl
  rw [e1] at h1
  have h3 : h * (N + 1) ≤ N * X := Nat.le_trans h1 h2
  have e2 : 2 * h * (N + 1) = 2 * (h * (N + 1)) := by ac_rfl
  have e3 : 3 * N * X = 3 * (N * X) := by ac_rfl
  rw [e2, e3]
  omega

end RecordMinimumTransfer
