/-
  One shared finite parity block controls successive strict records.
  The renewal probabilities and asymptotic mixing remain written.
-/
import RecordWaitingLaw

namespace RecordRenewal
open CollatzAffine RecordWaitingLaw

theorem orbit_add (s t y : Nat) : orbit (s + t) y = orbit t (orbit s y) := by
  induction s generalizing y with
  | zero => simp [orbit]
  | succ s ih => simpa [Nat.succ_add, orbit] using ih (U y)

theorem weight_add (s t y : Nat) : wt (s + t) y = wt s y + wt t (orbit s y) := by
  induction s generalizing y with
  | zero => simp [wt, orbit]
  | succ s ih =>
    simpa [Nat.succ_add, wt, orbit, Nat.add_assoc] using
      congrArg (fun a => y % 2 + a) (ih (U y))

theorem half_bound (s y : Nat) : y ≤ 2 ^ s * orbit s y := by
  have h := coefficient_lower_bound s y
  have hp : 1 ≤ 3 ^ wt s y := Nat.one_le_pow _ _ (by decide)
  have hm := Nat.mul_le_mul_right y hp
  simp only [Nat.one_mul] at hm
  exact Nat.le_trans hm h

/-- The threshold 3^H suffices for every remaining suffix, not just time zero. -/
theorem suffix_large (H s y : Nat) (hs : s ≤ H) (hy : 3 ^ H < y) :
    3 ^ (H - s) < orbit s y := by
  have hh := half_bound s y
  have hp : 2 ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by decide) s
  have he : 3 ^ H = 3 ^ s * 3 ^ (H - s) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hs]
  by_cases hc : 3 ^ (H - s) < orbit s y
  · exact hc
  · have hm := Nat.mul_le_mul hp (show orbit s y ≤ 3 ^ (H - s) by omega)
    omega

theorem power_ratio_compare (s d a b : Nat) :
    3 ^ (a + b) * 2 ^ s < 3 ^ a * 2 ^ (s + d) ↔ 3 ^ b < 2 ^ d := by
  have he : 3 ^ (a + b) * 2 ^ s = (3 ^ a * 2 ^ s) * 3 ^ b := by
    rw [Nat.pow_add]; grind
  have hf : 3 ^ a * 2 ^ (s + d) = (3 ^ a * 2 ^ s) * 2 ^ d := by
    rw [Nat.pow_add, Nat.mul_assoc]
  rw [he, hf]
  exact Nat.mul_lt_mul_left (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem pair_order_agreement (H s t y : Nat) (hst : s ≤ t) (ht : t ≤ H)
    (hy : 3 ^ H < y) :
    orbit t y < orbit s y ↔ 3 ^ wt t y * 2 ^ s < 3 ^ wt s y * 2 ^ t := by
  have he : s + (t - s) = t := Nat.add_sub_of_le hst
  have h := large_start_descent_iff (H - s) (t - s) (orbit s y)
    (by omega) (suffix_large H s y (by omega) hy)
  rw [← orbit_add, he] at h
  have hp := power_ratio_compare s (t - s) (wt s y) (wt (t - s) (orbit s y))
  rw [← weight_add, he] at hp
  exact h.trans hp.symm

def ladder (lt : Nat → Nat → Bool) : Nat → Nat × List Nat
  | 0 => (0, [])
  | H + 1 =>
    let prev := ladder lt H
    if lt (H + 1) prev.1 then (H + 1, prev.2 ++ [H + 1]) else prev

theorem ladder_index (lt : Nat → Nat → Bool) (H : Nat) : (ladder lt H).1 ≤ H := by
  induction H with
  | zero => simp [ladder]
  | succ H ih => simp only [ladder]; split <;> simp_all <;> omega

theorem ladder_congr (lt₁ lt₂ : Nat → Nat → Bool) (H : Nat)
    (h : ∀ s t, s ≤ t → t ≤ H → lt₁ t s = lt₂ t s) :
    ladder lt₁ H = ladder lt₂ H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    have hh := ih (by intro s t hst ht; exact h s t hst (by omega))
    have hi := ladder_index lt₂ H
    have hc := h (ladder lt₂ H).1 (H + 1) (by omega) (by omega)
    simp only [ladder, hh, hc]

theorem actual_ladder_agreement (H y : Nat) (hy : 3 ^ H < y) :
    ladder (fun t s => decide (orbit t y < orbit s y)) H =
      ladder (fun t s => decide (3 ^ wt t y * 2 ^ s < 3 ^ wt s y * 2 ^ t)) H := by
  apply ladder_congr
  intro s t hst ht
  simp only [pair_order_agreement H s t y hst ht hy]

def runningMin (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | H + 1 => if f (H + 1) < runningMin f H then f (H + 1) else runningMin f H

def recordCount (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | H + 1 => recordCount f H + if f (H + 1) < runningMin f H then 1 else 0

theorem ladder_tracks_minimum (f : Nat → Nat) (H : Nat) :
    f (ladder (fun t s => decide (f t < f s)) H).1 = runningMin f H ∧
    (ladder (fun t s => decide (f t < f s)) H).2.length = recordCount f H := by
  induction H with
  | zero => simp [ladder, runningMin, recordCount]
  | succ H ih =>
    simp only [ladder, runningMin, recordCount, ih.1]
    by_cases hd : f (H + 1) < runningMin f H
    · simp [hd, ih.2]
    · simp [hd, ih.1, ih.2]

theorem min_le_current (f : Nat → Nat) (H : Nat) : runningMin f H ≤ f H := by
  cases H with
  | zero => simp [runningMin]
  | succ H => simp only [runningMin]; split <;> omega

/-- Each new strict record costs at most a factor two. -/
theorem record_floor (f : Nat → Nat) (H : Nat)
    (hstep : ∀ t, t < H → f t ≤ 2 * f (t + 1)) :
    f 0 ≤ 2 ^ recordCount f H * runningMin f H := by
  induction H with
  | zero => simp [recordCount, runningMin]
  | succ H ih =>
    have hh := ih (by intro t ht; exact hstep t (by omega))
    have hc := min_le_current f H
    have hs := hstep H (by omega)
    by_cases hd : f (H + 1) < runningMin f H
    · have hm := Nat.mul_le_mul_left (2 ^ recordCount f H)
        (show runningMin f H ≤ 2 * f (H + 1) by omega)
      simp only [recordCount, runningMin, if_pos hd, Nat.pow_succ]
      grind
    · simpa only [recordCount, runningMin, if_neg hd, Nat.add_zero] using hh

theorem enough_records (f : Nat → Nat) (H b : Nat)
    (hstep : ∀ t, t < H → f t ≤ 2 * f (t + 1))
    (hdrop : 2 ^ b * f H < f 0) : b < recordCount f H := by
  have hh := record_floor f H hstep
  have hc := min_le_current f H
  by_cases hb : b < recordCount f H
  · exact hb
  · have hp : 2 ^ recordCount f H ≤ 2 ^ b :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul hp hc
    omega

theorem coefficient_grid_step (H s a b : Nat) (hs : s < H) (hab : a ≤ b) :
    3 ^ a * 2 ^ (H - s) ≤ 2 * (3 ^ b * 2 ^ (H - (s + 1))) := by
  have he : H - s = (H - (s + 1)) + 1 := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) hab
  have hm := Nat.mul_le_mul_right (2 ^ (H - s)) hp
  rw [he, Nat.pow_succ] at hm ⊢
  grind

theorem many_record_drop (b j : Nat) (hb : 0 < b) (hj : j ≤ 9 * b) :
    2 ^ b * 3 ^ j < 2 ^ (16 * b) := by
  have h1 : 3 ^ j ≤ 3 ^ (9 * b) := Nat.pow_le_pow_right (by decide) hj
  have h2 : (3 ^ 9) ^ b < (2 ^ 15) ^ b :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  have h3 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h1 h2)
    (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ b)
  rw [← Nat.pow_add] at h3
  have he : b + 15 * b = 16 * b := by omega
  simpa only [he] using h3

theorem coefficient_many_records (j : Nat → Nat) (b : Nat) (hb : 0 < b)
    (hzero : j 0 = 0) (hmono : ∀ t, t < 16 * b → j t ≤ j (t + 1))
    (hj : j (16 * b) ≤ 9 * b) :
    b < recordCount (fun t => 3 ^ j t * 2 ^ (16 * b - t)) (16 * b) := by
  apply enough_records
  · intro t ht
    exact coefficient_grid_step (16 * b) t (j t) (j (t + 1)) ht (hmono t ht)
  · simpa only [hzero, Nat.sub_zero, Nat.sub_self, Nat.pow_zero, Nat.one_mul,
      Nat.mul_one] using many_record_drop b (j (16 * b)) hb hj

theorem renewal_chernoff_base : 10 * 8 ^ 16 < 9 * 7 ^ 7 * 9 ^ 9 := by decide

theorem mgf_tail_ratio : 7 * 257 ^ 8 < 9 * 256 ^ 8 := by decide

theorem renewal_mgf_mix : ((257 / 256 : Rat) + 41 / 40) / 2 = 2597 / 2560 := by
  grind

theorem renewal_mgf_budget :
    1000 * 2597 ^ 4 * 256 ^ 15 < 999 * 2560 ^ 4 * 257 ^ 15 := by decide

theorem conditioning_budget (p d e : Rat) (hp : 0 < p)
    (h : p * d ≤ 2 * e) : d ≤ 2 * e / p := by
  have hi := Rat.div_mul_cancel (a := 2 * e) (show p ≠ 0 by grind)
  by_cases hl : d ≤ 2 * e / p
  · exact hl
  · have hm := Rat.mul_lt_mul_of_pos_right (show 2 * e / p < d by grind) hp
    grind

end RecordRenewal
