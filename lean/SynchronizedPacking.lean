/-
  Kernel part of docs/SYNCHRONIZED-PACKING.md. Core Lean, no native evaluation.
  The set P, accelerated map S, valuation h and least representative R are
  parameters. The hypotheses state the required closure, edge and class laws.
  The word counts, summation and application to positive integers are written.
-/
namespace SynchronizedPacking

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

def run (S : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => run S j (S x)

def cost (S h : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, x => h x + cost S h j (S x)

def Meet (S : Nat → Nat) (x y : Nat) : Prop :=
  ∃ j, run S j x = run S j y

theorem run_add (S : Nat → Nat) (i j x : Nat) :
    run S (i+j) x = run S i (run S j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (S x)

theorem meeting_pullback {S : Nat → Nat} {j x y : Nat}
    (hm : Meet S (run S j x) (run S j y)) : Meet S x y := by
  obtain ⟨i, hi⟩ := hm
  exact ⟨i+j, by rw [run_add, run_add S i j y, hi]⟩

private theorem erase_product {a : Nat} {l : List Nat} (ha : a ∈ l) :
    l.prod = a * (l.erase a).prod := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases e : b = a
    · subst b
      rw [List.erase_cons_head, List.prod_cons]
    have h : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
    rw [List.erase_cons_tail (by simpa using e), List.prod_cons,
        List.prod_cons, ih h, Nat.mul_left_comm]

/-- Replacing distinct entries by the same entries or larger outsiders
    cannot lower the product, even if the entries are permuted. -/
theorem least_product (xs ys : List Nat) (hy : ys.Nodup)
    (hlen : ys.length = xs.length)
    (hsep : ∀ x ∈ xs, ∀ y ∈ ys, y ∉ xs → x ≤ y) :
    xs.prod ≤ ys.prod := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using hlen
    simp [this]
  | cons x xs ih =>
    have pick : ∃ y ∈ ys, x ≤ y ∧ x ∉ ys.erase y := by
      by_cases h : x ∈ ys
      · exact ⟨x, h, Nat.le_refl _, hy.not_mem_erase⟩
      have existsNew : ∃ y ∈ ys, y ∉ xs := by
        apply Classical.byContradiction
        intro hnone
        have sub : ys ⊆ xs := by
          intro z hz
          exact Classical.byContradiction (fun hn => hnone ⟨z, hz, hn⟩)
        have := hy.length_le_of_subset sub
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨y, hy', hout⟩ := existsNew
      refine ⟨y, hy', hsep x (by simp) y hy' ?_, fun hx => h (List.mem_of_mem_erase hx)⟩
      intro he
      rcases List.mem_cons.mp he with eq | mem
      · exact h (eq ▸ hy')
      · exact hout mem
    obtain ⟨y, hmem, hle, hx⟩ := pick
    rw [List.prod_cons, erase_product hmem]
    apply Nat.mul_le_mul hle
    apply ih (ys.erase y) (hy.erase y)
    · rw [List.length_erase_of_mem hmem, hlen]
      simp
    intro a ha b hb hn
    apply hsep a (List.mem_cons_of_mem _ ha) b (List.mem_of_mem_erase hb)
    intro h
    rcases List.mem_cons.mp h with eq | mem
    · exact hx (eq ▸ hb)
    · exact hn mem

private theorem map_nodup (xs : List Nat) (f : Nat → Nat) (hd : xs.Nodup)
    (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨hx, hd'⟩ := List.nodup_cons.mp hd
    constructor
    · intro h
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
      have ey := hf y (by simp [hy]) x (by simp) eq
      exact hx (ey ▸ hy)
    · exact ih hd' (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))

theorem edge_constant : (3 * 2^14 + 1 : Nat)^200 ≤ 2^(317+14*200) := by decide

theorem edge_bound {x h y : Nat} (hx : 2^14 ≤ x)
    (he : 2^h * y = 3*x+1) : 2^(200*h) * y^200 ≤ 2^317 * x^200 := by
  have h1 : 2^14 * (2^h*y) ≤ (3*2^14+1)*x := by rw [he]; omega
  have h2 := Nat.le_trans (Nat.pow_le_pow_left h1 200)
    (by rw [Nat.mul_pow]; exact Nat.mul_le_mul_right (x^200) edge_constant :
      ((3*2^14+1)*x)^200 ≤ 2^(317+14*200) * x^200)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_comm h, Nat.add_comm 317, Nat.pow_add, Nat.mul_assoc] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

structure System where
  S : Nat → Nat
  h : Nat → Nat
  R : Nat → Nat
  P : Nat → Prop
  closed : ∀ x, P x → P (S x)
  floorBound : ∀ x, P x → 2^14 ≤ x
  edge : ∀ x, P x → 2^(h x) * S x = 3*x+1
  small : ∀ x, P x → R x ≤ x
  classes : ∀ x y, P x → P y → (R x = R y ↔ Meet S x y)

variable (A : System)

theorem iterate_bound (j x : Nat) (hp : A.P x) :
    A.P (run A.S j x) ∧
    2^(200 * cost A.S A.h j x) * (run A.S j x)^200 ≤ 2^(317*j) * x^200 := by
  induction j generalizing x with
  | zero => simp [run, cost, hp]
  | succ j ih =>
    obtain ⟨hc, hb⟩ := ih _ (A.closed x hp)
    have h1 := edge_bound (A.floorBound x hp) (A.edge x hp)
    refine ⟨hc, ?_⟩
    simp only [cost, run, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
    rw [Nat.mul_left_comm, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h1

private theorem list_cost (xs : List Nat) (f h : Nat → Nat) (B : Nat)
    (hb : ∀ x ∈ xs, 2^(200 * h x) * (f x)^200 ≤ 2^B * x^200) :
    2^(200 * (xs.map h).sum) * (xs.map f).prod^200 ≤
      2^(B*xs.length) * xs.prod^200 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := hb x (by simp)
    have tail := ih (fun y hy => hb y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons,
      Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_pow]
    rw [Nat.mul_mul_mul_comm, Nat.mul_comm (2^(B*xs.length)),
        Nat.mul_mul_mul_comm (2^B)]
    exact Nat.mul_le_mul first tail

private theorem prod_pos (xs : List Nat) (h : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- For a complete list of class minima below X, their mean total cost
    through k accelerated steps is at most 317 k / 200. -/
theorem mean_cost (xs : List Nat) (k X : Nat) (hd : xs.Nodup)
    (hx : ∀ x ∈ xs, A.P x ∧ A.R x = x ∧ x < X)
    (complete : ∀ x, A.P x → A.R x < X → A.R x ∈ xs) :
    200 * (xs.map (cost A.S A.h k)).sum ≤ 317 * k * xs.length := by
  let f := fun x => A.R (run A.S k x)
  have inject : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro x h y l eq
    obtain ⟨px, rx, _⟩ := hx x h
    obtain ⟨py, ry, _⟩ := hx y l
    have he := (A.classes _ _ (iterate_bound A k x px).1 (iterate_bound A k y py).1).mp eq
    exact rx.symm.trans (((A.classes x y px py).mpr (meeting_pullback he)).trans ry)
  have hp : xs.prod ≤ (xs.map f).prod := by
    apply least_product xs _ (map_nodup xs f hd inject) (List.length_map f)
    intro x h y l hn
    obtain ⟨z, hz, e⟩ := List.mem_map.mp l
    subst y
    have hr := (iterate_bound A k z (hx z hz).1).1
    have hge : X ≤ f z := Nat.le_of_not_lt (fun hlt => hn (complete _ hr hlt))
    exact Nat.le_trans (Nat.le_of_lt (hx x h).2.2) hge
  have hc := list_cost xs f (cost A.S A.h k) (317*k) (by
    intro x h
    obtain ⟨pc, h1⟩ := iterate_bound A k x (hx x h).1
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (A.small _ pc) 200)) h1)
  have hle := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 200)) hc
  have p := prod_pos xs (fun x h => Nat.lt_of_lt_of_le (by decide : 0 < 2^14)
    (A.floorBound x (hx x h).1))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hle (Nat.pow_pos p))

theorem tail_choices (l : Nat) (hl : 75 ≤ l) :
    let k := (200*l-420)/317
    200*k ≤ 200*l ∧ 420+317*k ≤ 200*l ∧ 63*l ≤ 100*(k+3) := by
  dsimp
  omega

theorem tail_inputs :
    (1350 : Nat)^100 * 10^63 < 967^100 * 17^63 ∧
    967^421 * 6 * 1000 * 5000 < 1000^421 * 33 ∧
    27 * 17^2 * 10 < 6 * 7 * 10^2 * 21 ∧
    249*5 + 1 < 1250 := by decide

#print axioms meeting_pullback
#print axioms least_product
#print axioms edge_constant
#print axioms edge_bound
#print axioms iterate_bound
#print axioms mean_cost
#print axioms tail_choices
#print axioms tail_inputs
end SynchronizedPacking
