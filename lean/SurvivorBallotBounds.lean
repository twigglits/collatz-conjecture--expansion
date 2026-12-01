/-
  Two-sided ballot bounds for coefficient survivors: Theorem 1 of
  docs/SURVIVOR-BALLOT-BOUNDS.md, in integers, and the same bounds for the
  walk read backwards (Theorem 5 of docs/SURVIVOR-DECAY-EVERY-LENGTH.md for
  the steps 1 and log2(3) - 1).

  A word is a list of bits. It is a coefficient survivor if every nonempty
  prefix, of length i with a ones, has 2^i < 3^a. `G s j` is the number of
  survivors of length s with j ones, and `choose` is the binomial coefficient
  defined by Pascal's rule. For j < s with 2^s < 3^j there is an integer
  m >= 1, determined by (3/2)^(m-1) < 3^j / 2^s < (3/2)^m, with

      m * choose s j <= s * G s j     and     (j + 1) * G s j <= m * choose s j

  (`ballot_bounds`, `m_unique`). This m is the largest n >= 1 with
  (3/2)^(n-1) < 3^j / 2^s (`m_is_largest`), and for n <= j + 1 and
  n <= s + 1 that condition is 2^(s+1-n) < 3^(j+1-n), the form used in the
  note (`m_note_form`).

  The proof is the cycle lemma, proved once for a periodic walk in
  natural-number weights (`Walk`): an up-step multiplies the weight by
  p/q > 1, a down-step decreases it, a period multiplies it by Q/P > 1. If
  Gamma indices of a period are good, then Q * q^Gamma <= p^Gamma * P
  (`Walk.good_count_lower`), and if Gamma_1 of them are entered by an
  up-step, then p^Gamma_1 * P <= Q * q^Gamma_1 (`Walk.good1_count_upper`).

  For the survivor walk the weight of a prefix of length i with k ones is
  3^k * 2^(N - i), which orders prefixes as their heights k*log2(3) - i do;
  p/q = 3/2 and Q/P = 3^j / 2^s. Among the s rotation positions of a word
  with 2^s < 3^j at least m give a survivor (`goodRot_lower`, `goodRot_ge`),
  and the number of those whose rotation ends in a one is at most the
  corresponding bound (`goodRot1_upper`, `goodRot1_le`).

  For the walk read backwards a one raises the height by one and a zero
  lowers it by log2(3) - 1; a word is positive (`RSurv`) if every nonempty
  prefix, of length i with b zeros, has 3^b < 2^i. The weight is
  2^i * 3^(N - b), p/q = 2 and Q/P = 2^(A+B) / 3^B. With `GR A B` the
  number of positive words with A ones and B zeros, and m such that
  2^(m-1) * 3^B < 2^(A+B) < 2^m * 3^B,

      m * choose (A+B) A <= (A+B) * GR A B   and   (A+1) * GR A B <= m * choose (A+B) A

  (`rballot_lower`, `rballot_upper'`; for single words `goodRotR_lower`,
  `goodRotR1_upper`, `goodRotR_ge`, `goodRotR1_le`).

  Everything is kernel proved: no `sorry`, no native evaluation. The small
  numerical examples at the end are evaluated by the kernel (`decide`). The
  file uses core Lean only. Nothing here is a statement about Collatz
  trajectories, and the corollaries of the notes are not formalised.
-/
namespace SurvivorBallot

/-! ## The cycle lemma for a periodic walk in natural-number weights -/

/-- A periodic walk in natural-number weights `W 0, ..., W N`. An up-step
    multiplies the weight by `p / q > 1`, a down-step decreases it, and a
    period of `s` steps multiplies it by `Q / P > 1`. -/
structure Walk (W : Nat → Nat) (up : Nat → Bool) (N s p q P Q : Nat) : Prop where
  pos : ∀ i, 0 < W i
  step_up : ∀ i, i < N → up i = true → q * W (i + 1) = p * W i
  step_down : ∀ i, i < N → up i = false → W (i + 1) < W i
  period : ∀ i, i + s ≤ N → P * W (i + s) = Q * W i
  up_period : ∀ i, up (i + s) = up i
  hq : 0 < q
  hqp : q < p
  hP : 0 < P
  hPQ : P < Q

/-- `g` is good: the weight at `g` is below the weights at the next `s` indices. -/
def Good (W : Nat → Nat) (s g : Nat) : Prop := ∀ d, d < s → W g < W (g + d + 1)

instance (W : Nat → Nat) (s g : Nat) : Decidable (Good W s g) := by
  unfold Good; exact Nat.decidableBallLT _ _

/-- `g` is good and the step before it is an up-step. -/
def Good1 (W : Nat → Nat) (up : Nat → Bool) (s g : Nat) : Prop :=
  Good W s g ∧ up (g + s - 1) = true

instance (W : Nat → Nat) (up : Nat → Bool) (s g : Nat) : Decidable (Good1 W up s g) := by
  unfold Good1; exact inferInstance

/-- The number of `i` in `[a, a + n)` with `P i`. -/
def cnt (P : Nat → Prop) [DecidablePred P] (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt P a n + (if P (a + n) then 1 else 0)

theorem cnt_shift (P : Nat → Prop) [DecidablePred P] (a n : Nat) :
    cnt P (a + 1) n + (if P a then 1 else 0) = cnt P a n + (if P (a + n) then 1 else 0) := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    simp only [cnt]
    have e : a + 1 + n = a + (n + 1) := by omega
    rw [e]
    omega

/-- Counting a predicate of period `s` over a window of length `s` does not
    depend on where the window starts. -/
theorem cnt_periodic (s : Nat) (P : Nat → Prop) [DecidablePred P] (a : Nat)
    (hP : ∀ i, i < a → (P (i + s) ↔ P i)) : cnt P a s = cnt P 0 s := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h1 := cnt_shift P a s
    have h2 := ih (fun i hi => hP i (by omega))
    have h3 := hP a (by omega)
    by_cases hp : P a
    · have hp' : P (a + s) := h3.mpr hp
      simp [hp, hp'] at h1
      omega
    · have hp' : ¬ P (a + s) := fun h => hp (h3.mp h)
      simp [hp, hp'] at h1
      omega

theorem cnt_congr (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] (a n : Nat)
    (h : ∀ i, a ≤ i → i < a + n → (P i ↔ Q i)) : cnt P a n = cnt Q a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cnt]
    rw [ih (fun i h1 h2 => h i h1 (by omega))]
    have hpq := h (a + n) (by omega) (by omega)
    by_cases hp : P (a + n)
    · have hq := hpq.mp hp
      simp [hp, hq]
    · have hq : ¬ Q (a + n) := fun x => hp (hpq.mpr x)
      simp [hp, hq]

/-- A last minimiser of the weights on `[a, a + n)`. -/
theorem exists_last_min (W : Nat → Nat) (a n : Nat) (hn : 0 < n) :
    ∃ h, a ≤ h ∧ h < a + n ∧ (∀ i, a ≤ i → i < a + n → W h ≤ W i) ∧
      (∀ i, h < i → i < a + n → W h < W i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0
      refine ⟨a, Nat.le_refl a, by omega, ?_, ?_⟩
      · intro i hi1 hi2
        have : i = a := by omega
        subst this; exact Nat.le_refl _
      · intro i hi1 hi2; omega
    · obtain ⟨h, h1, h2, h3, h4⟩ := ih (by omega)
      by_cases hc : W (a + n) ≤ W h
      · refine ⟨a + n, by omega, by omega, ?_, ?_⟩
        · intro i hi1 hi2
          by_cases hi : i = a + n
          · subst hi; exact Nat.le_refl _
          · have := h3 i hi1 (by omega); omega
        · intro i hi1 hi2; omega
      · refine ⟨h, h1, by omega, ?_, ?_⟩
        · intro i hi1 hi2
          by_cases hi : i = a + n
          · subst hi; omega
          · exact h3 i hi1 (by omega)
        · intro i hi1 hi2
          by_cases hi : i = a + n
          · subst hi; omega
          · exact h4 i hi1 (by omega)

section Core

variable {W : Nat → Nat} {up : Nat → Bool} {N s p q P Q : Nat}

theorem Walk.lt_shift (hw : Walk W up N s p q P Q) (i : Nat) (h : i + s ≤ N) :
    W i < W (i + s) := by
  have hp := hw.period i h
  have h1 : P * W i < Q * W i := Nat.mul_lt_mul_of_pos_right hw.hPQ (hw.pos i)
  rw [← hp] at h1
  exact Nat.lt_of_mul_lt_mul_left h1

theorem Walk.lt_iff_shift (hw : Walk W up N s p q P Q) (a b : Nat) (ha : a + s ≤ N)
    (hb : b + s ≤ N) : W (a + s) < W (b + s) ↔ W a < W b := by
  have pa := hw.period a ha
  have pb := hw.period b hb
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hw.hPQ
  constructor
  · intro h
    have h1 : P * W (a + s) < P * W (b + s) := (Nat.mul_lt_mul_left hw.hP).mpr h
    rw [pa, pb] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  · intro h
    have h1 : Q * W a < Q * W b := (Nat.mul_lt_mul_left hQ).mpr h
    rw [← pa, ← pb] at h1
    exact Nat.lt_of_mul_lt_mul_left h1

/-- The step after a good index is an up-step. -/
theorem Walk.good_next (hw : Walk W up N s p q P Q) (hs : 0 < s) (g : Nat) (hg : g < N)
    (hgood : Good W s g) : up g = true := by
  have h := hgood 0 hs
  cases hv : up g with
  | true => rfl
  | false =>
    have e := hw.step_down g hg hv
    simp only [Nat.add_zero] at h
    omega

/-- Goodness has period `s`. -/
theorem Walk.good_shift (hw : Walk W up N s p q P Q) (g : Nat) (hg : g + 2 * s ≤ N) :
    Good W s (g + s) ↔ Good W s g := by
  constructor
  · intro h d hd
    have h' := h d hd
    have e : g + s + d + 1 = (g + d + 1) + s := by omega
    rw [e] at h'
    exact (hw.lt_iff_shift g (g + d + 1) (by omega) (by omega)).mp h'
  · intro h d hd
    have h' := h d hd
    have e : g + s + d + 1 = (g + d + 1) + s := by omega
    rw [e]
    exact (hw.lt_iff_shift g (g + d + 1) (by omega) (by omega)).mpr h'

/-- There is a good index below `s`. -/
theorem Walk.exists_good (hw : Walk W up N s p q P Q) (hs : 0 < s) (hN : 2 * s ≤ N) :
    ∃ g, g < s ∧ Good W s g := by
  obtain ⟨h, _, h2, h3, h4⟩ := exists_last_min W 0 s hs
  refine ⟨h, by omega, ?_⟩
  intro d hd
  by_cases hi : h + d + 1 < s
  · exact h4 (h + d + 1) (by omega) (by omega)
  · have e : h + d + 1 = (h + d + 1 - s) + s := by omega
    have hr := h3 (h + d + 1 - s) (by omega) (by omega)
    have hsft := hw.lt_shift (h + d + 1 - s) (by omega)
    rw [← e] at hsft
    omega

/-- Between consecutive good indices the weight rises by at most one up-step. -/
theorem Walk.consecutive_good (hw : Walk W up N s p q P Q) (hs : 0 < s) (g g' : Nat)
    (hlt : g < g') (hN : g' + s ≤ N) (hg : Good W s g) (hg' : Good W s g')
    (hno : ∀ h, g < h → h < g' → ¬ Good W s h) : q * W g' ≤ p * W g := by
  have hv := hw.good_next hs g (by omega) hg
  have e1 := hw.step_up g (by omega) hv
  apply Classical.byContradiction
  intro hcon
  have hlt0 : q * W (g + 1) < q * W g' := by omega
  have hlt1 : W (g + 1) < W g' := Nat.lt_of_mul_lt_mul_left hlt0
  have hne : g + 1 ≠ g' := by
    intro heq; rw [heq] at hlt1; omega
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_last_min W (g + 1) (g' - (g + 1)) (by omega)
  have hmin := h3 (g + 1) (Nat.le_refl _) (by omega)
  have hgoodh : Good W s h := by
    intro d hd
    by_cases c1 : h + d + 1 < g'
    · exact h4 (h + d + 1) (by omega) (by omega)
    · by_cases c2 : h + d + 1 = g'
      · rw [c2]; omega
      · have e : h + d + 1 = g' + (h + d - g') + 1 := by omega
        have h' := hg' (h + d - g') (by omega)
        rw [← e] at h'
        omega
  exact hno h (by omega) (by omega) hgoodh

/-- Along the good indices after a good index `g0` the weight rises by at
    most one up-step per good index. -/
theorem Walk.chain_lower (hw : Walk W up N s p q P Q) (hs : 0 < s) (g0 : Nat)
    (hg0 : Good W s g0) (n : Nat) (hN : g0 + n + s ≤ N) :
    ∃ L, g0 ≤ L ∧ L ≤ g0 + n ∧ Good W s L ∧ (∀ h, L < h → h ≤ g0 + n → ¬ Good W s h) ∧
      q ^ cnt (Good W s) (g0 + 1) n * W L ≤ p ^ cnt (Good W s) (g0 + 1) n * W g0 := by
  induction n with
  | zero =>
    refine ⟨g0, Nat.le_refl _, Nat.le_refl _, hg0, ?_, ?_⟩
    · intro h h1 h2; omega
    · simp [cnt]
  | succ n ih =>
    obtain ⟨L, l1, l2, l3, l4, l5⟩ := ih (by omega)
    by_cases hgood : Good W s (g0 + 1 + n)
    · have hc := hw.consecutive_good hs L (g0 + 1 + n) (by omega) (by omega) l3 hgood
        (fun h h1 h2 => l4 h h1 (by omega))
      refine ⟨g0 + 1 + n, by omega, by omega, hgood, ?_, ?_⟩
      · intro h h1 h2; omega
      · simp only [cnt, hgood, if_true, Nat.pow_succ]
        have a1 : q ^ cnt (Good W s) (g0 + 1) n * (q * W (g0 + 1 + n)) ≤
            q ^ cnt (Good W s) (g0 + 1) n * (p * W L) := Nat.mul_le_mul_left _ hc
        have a2 : p * (q ^ cnt (Good W s) (g0 + 1) n * W L) ≤
            p * (p ^ cnt (Good W s) (g0 + 1) n * W g0) := Nat.mul_le_mul_left _ l5
        have e1 : q ^ cnt (Good W s) (g0 + 1) n * q * W (g0 + 1 + n) =
            q ^ cnt (Good W s) (g0 + 1) n * (q * W (g0 + 1 + n)) := by ac_rfl
        have e2 : q ^ cnt (Good W s) (g0 + 1) n * (p * W L) =
            p * (q ^ cnt (Good W s) (g0 + 1) n * W L) := by ac_rfl
        have e3 : p ^ cnt (Good W s) (g0 + 1) n * p * W g0 =
            p * (p ^ cnt (Good W s) (g0 + 1) n * W g0) := by ac_rfl
        rw [e1, e3]
        rw [e2] at a1
        exact Nat.le_trans a1 a2
    · refine ⟨L, l1, by omega, l3, ?_, ?_⟩
      · intro h h1 h2
        by_cases hh : h = g0 + 1 + n
        · rw [hh]; exact hgood
        · exact l4 h h1 (by omega)
      · simp only [cnt, hgood, if_false, Nat.add_zero]
        exact l5

/-- **Cycle lemma, lower bound.** With `Γ` good indices in a period,
    `(p/q)^Γ ≥ Q/P`. -/
theorem Walk.good_count_lower (hw : Walk W up N s p q P Q) (hs : 0 < s) (hN : 3 * s ≤ N) :
    Q * q ^ cnt (Good W s) 0 s ≤ p ^ cnt (Good W s) 0 s * P := by
  obtain ⟨g0, hg0, hgood0⟩ := hw.exists_good hs (by omega)
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := hw.chain_lower hs g0 hgood0 s (by omega)
  have hgs : Good W s (g0 + s) := (hw.good_shift g0 (by omega)).mpr hgood0
  have hL : L = g0 + s := by
    apply Classical.byContradiction
    intro hne
    exact l4 (g0 + s) (by omega) (Nat.le_refl _) hgs
  subst hL
  have hc : cnt (Good W s) (g0 + 1) s = cnt (Good W s) 0 s :=
    cnt_periodic s (Good W s) (g0 + 1) (fun i hi => hw.good_shift i (by omega))
  rw [hc] at l5
  have hp := hw.period g0 (by omega)
  have a1 := Nat.mul_le_mul_left P l5
  have e1 : P * (q ^ cnt (Good W s) 0 s * W (g0 + s)) =
      q ^ cnt (Good W s) 0 s * (P * W (g0 + s)) := by ac_rfl
  rw [e1, hp] at a1
  have e2 : q ^ cnt (Good W s) 0 s * (Q * W g0) = (Q * q ^ cnt (Good W s) 0 s) * W g0 := by
    ac_rfl
  have e3 : P * (p ^ cnt (Good W s) 0 s * W g0) = (p ^ cnt (Good W s) 0 s * P) * W g0 := by
    ac_rfl
  rw [e2, e3] at a1
  exact Nat.le_of_mul_le_mul_right a1 (hw.pos g0)

/-- If a good index is entered by an up-step, the index before it is good. -/
theorem Walk.good_pred (hw : Walk W up N s p q P Q) (g : Nat) (hg1 : 1 ≤ g) (hgN : g ≤ N)
    (hgood : Good W s g) (hv : up (g - 1) = true) :
    Good W s (g - 1) ∧ q * W g = p * W (g - 1) := by
  have e := hw.step_up (g - 1) (by omega) hv
  have eg : g - 1 + 1 = g := by omega
  rw [eg] at e
  have hlt : W (g - 1) < W g := by
    have h1 : q * W (g - 1) < p * W (g - 1) := Nat.mul_lt_mul_of_pos_right hw.hqp (hw.pos (g - 1))
    rw [← e] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  refine ⟨?_, e⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0
    have e' : g - 1 + 0 + 1 = g := by omega
    rw [e']; exact hlt
  · have h := hgood (d - 1) (by omega)
    have e' : g - 1 + d + 1 = g + (d - 1) + 1 := by omega
    rw [e']; omega

theorem Walk.good1_shift (hw : Walk W up N s p q P Q) (hs : 0 < s) (g : Nat)
    (hg : g + 2 * s ≤ N) : Good1 W up s (g + s) ↔ Good1 W up s g := by
  have e : g + s + s - 1 = (g + s - 1) + s := by omega
  unfold Good1
  rw [e, hw.up_period (g + s - 1)]
  constructor
  · intro h; exact ⟨(hw.good_shift g hg).mp h.1, h.2⟩
  · intro h; exact ⟨(hw.good_shift g hg).mpr h.1, h.2⟩

/-- Along the good indices after `g0`, every good index entered by an
    up-step contributes one full up-step. -/
theorem Walk.chain_upper (hw : Walk W up N s p q P Q) (hs : 0 < s) (g0 : Nat)
    (hg0 : Good W s g0) (n : Nat) (hn : n ≤ s) (hN : g0 + n + s ≤ N) :
    ∃ L, g0 ≤ L ∧ L ≤ g0 + n ∧ Good W s L ∧ (∀ h, L < h → h ≤ g0 + n → ¬ Good W s h) ∧
      p ^ cnt (Good1 W up s) (g0 + 1) n * W g0 ≤ q ^ cnt (Good1 W up s) (g0 + 1) n * W L := by
  induction n with
  | zero =>
    refine ⟨g0, Nat.le_refl _, Nat.le_refl _, hg0, ?_, ?_⟩
    · intro h h1 h2; omega
    · simp [cnt]
  | succ n ih =>
    obtain ⟨L, l1, l2, l3, l4, l5⟩ := ih (by omega) (by omega)
    by_cases hgood : Good W s (g0 + 1 + n)
    · by_cases hv : up (g0 + 1 + n + s - 1) = true
      · have ev : g0 + 1 + n + s - 1 = (g0 + n) + s := by omega
        rw [ev, hw.up_period (g0 + n)] at hv
        have hv' : up (g0 + 1 + n - 1) = true := by
          have e0 : g0 + 1 + n - 1 = g0 + n := by omega
          rw [e0]; exact hv
        obtain ⟨p1, p2⟩ := hw.good_pred (g0 + 1 + n) (by omega) (by omega) hgood hv'
        have eL : g0 + 1 + n - 1 = L := by
          apply Classical.byContradiction
          intro hne
          exact l4 (g0 + 1 + n - 1) (by omega) (by omega) p1
        rw [eL] at p2
        have h1' : Good1 W up s (g0 + 1 + n) := by
          refine ⟨hgood, ?_⟩
          rw [ev, hw.up_period (g0 + n)]; exact hv
        refine ⟨g0 + 1 + n, by omega, by omega, hgood, ?_, ?_⟩
        · intro h h1 h2; omega
        · simp only [cnt, h1', if_true, Nat.pow_succ]
          have a1 : p * (p ^ cnt (Good1 W up s) (g0 + 1) n * W g0) ≤
              p * (q ^ cnt (Good1 W up s) (g0 + 1) n * W L) := Nat.mul_le_mul_left _ l5
          have e1 : p ^ cnt (Good1 W up s) (g0 + 1) n * p * W g0 =
              p * (p ^ cnt (Good1 W up s) (g0 + 1) n * W g0) := by ac_rfl
          have e2 : q ^ cnt (Good1 W up s) (g0 + 1) n * q * W (g0 + 1 + n) =
              q ^ cnt (Good1 W up s) (g0 + 1) n * (q * W (g0 + 1 + n)) := by ac_rfl
          have e3 : p * (q ^ cnt (Good1 W up s) (g0 + 1) n * W L) =
              q ^ cnt (Good1 W up s) (g0 + 1) n * (p * W L) := by ac_rfl
          rw [e1, e2, p2, ← e3]
          exact a1
      · have h1' : ¬ Good1 W up s (g0 + 1 + n) := fun h => hv h.2
        have hrise : W L < W (g0 + 1 + n) := by
          have e : g0 + 1 + n = L + (g0 + n - L) + 1 := by omega
          rw [e]
          exact l3 (g0 + n - L) (by omega)
        refine ⟨g0 + 1 + n, by omega, by omega, hgood, ?_, ?_⟩
        · intro h h1 h2; omega
        · simp only [cnt, h1', if_false, Nat.add_zero]
          exact Nat.le_trans l5 (Nat.mul_le_mul_left _ (Nat.le_of_lt hrise))
    · have h1' : ¬ Good1 W up s (g0 + 1 + n) := fun h => hgood h.1
      refine ⟨L, l1, by omega, l3, ?_, ?_⟩
      · intro h h1 h2
        by_cases hh : h = g0 + 1 + n
        · rw [hh]; exact hgood
        · exact l4 h h1 (by omega)
      · simp only [cnt, h1', if_false, Nat.add_zero]
        exact l5

/-- **Cycle lemma, upper bound.** With `Γ₁` good indices in a period that
    are entered by an up-step, `(p/q)^Γ₁ ≤ Q/P`. -/
theorem Walk.good1_count_upper (hw : Walk W up N s p q P Q) (hs : 0 < s) (hN : 3 * s ≤ N) :
    p ^ cnt (Good1 W up s) 0 s * P ≤ Q * q ^ cnt (Good1 W up s) 0 s := by
  obtain ⟨g0, hg0, hgood0⟩ := hw.exists_good hs (by omega)
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := hw.chain_upper hs g0 hgood0 s (Nat.le_refl _) (by omega)
  have hgs : Good W s (g0 + s) := (hw.good_shift g0 (by omega)).mpr hgood0
  have hL : L = g0 + s := by
    apply Classical.byContradiction
    intro hne
    exact l4 (g0 + s) (by omega) (Nat.le_refl _) hgs
  subst hL
  have hc : cnt (Good1 W up s) (g0 + 1) s = cnt (Good1 W up s) 0 s :=
    cnt_periodic s (Good1 W up s) (g0 + 1) (fun i hi => hw.good1_shift hs i (by omega))
  rw [hc] at l5
  have hp := hw.period g0 (by omega)
  have a1 := Nat.mul_le_mul_left P l5
  have e1 : P * (q ^ cnt (Good1 W up s) 0 s * W (g0 + s)) =
      q ^ cnt (Good1 W up s) 0 s * (P * W (g0 + s)) := by ac_rfl
  rw [e1, hp] at a1
  have e2 : q ^ cnt (Good1 W up s) 0 s * (Q * W g0) =
      (Q * q ^ cnt (Good1 W up s) 0 s) * W g0 := by ac_rfl
  have e3 : P * (p ^ cnt (Good1 W up s) 0 s * W g0) =
      (p ^ cnt (Good1 W up s) 0 s * P) * W g0 := by ac_rfl
  rw [e2, e3] at a1
  exact Nat.le_of_mul_le_mul_right a1 (hw.pos g0)

end Core

/-! ## The survivor walk: a one is an up-step by `log2 3 - 1`, a zero a down-step by one -/

/-- The number of ones among the letters `v 0, ..., v (i-1)`. -/
def ones (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => ones v i + (if v i then 1 else 0)

/-- Heights as natural numbers: `3^(ones) * 2^(N - i)` for indices `i ≤ N`.
    For `i, i' ≤ N` the comparison `W i < W i'` is the comparison of the
    real heights `ones i * log2 3 - i`. -/
def W (v : Nat → Bool) (N i : Nat) : Nat := 3 ^ ones v i * 2 ^ (N - i)

theorem W_pos (v : Nat → Bool) (N i : Nat) : 0 < W v N i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem W_step_true (v : Nat → Bool) (N i : Nat) (h : i < N) (hv : v i = true) :
    2 * W v N (i + 1) = 3 * W v N i := by
  have e : N - i = (N - (i + 1)) + 1 := by omega
  unfold W
  rw [e]
  simp only [ones, hv, if_true, Nat.pow_succ]
  ac_rfl

theorem W_step_false (v : Nat → Bool) (N i : Nat) (h : i < N) (hv : v i = false) :
    2 * W v N (i + 1) = W v N i := by
  have e : N - i = (N - (i + 1)) + 1 := by omega
  unfold W
  rw [e]
  simp only [ones, hv, Nat.pow_succ]
  simp
  ac_rfl

theorem ones_add_period (v : Nat → Bool) (s : Nat) (hper : ∀ i, v (i + s) = v i) (i : Nat) :
    ones v (i + s) = ones v i + ones v s := by
  induction i with
  | zero => simp [ones]
  | succ i ih =>
    have e : i + 1 + s = (i + s) + 1 := by omega
    rw [e]
    simp only [ones]
    rw [ih, hper i]
    omega

theorem W_period (v : Nat → Bool) (N s : Nat) (hper : ∀ i, v (i + s) = v i) (i : Nat)
    (h : i + s ≤ N) : 2 ^ s * W v N (i + s) = 3 ^ ones v s * W v N i := by
  unfold W
  rw [ones_add_period v s hper i]
  have e : N - i = (N - (i + s)) + s := by omega
  rw [e, Nat.pow_add, Nat.pow_add]
  ac_rfl

/-- The survivor walk of a periodic word with `2^s < 3^j` is a `Walk` with
    up-step ratio `3/2` and period ratio `3^j / 2^s`. -/
theorem forward_walk (v : Nat → Bool) (N s : Nat) (hper : ∀ i, v (i + s) = v i)
    (hpos : 2 ^ s < 3 ^ ones v s) : Walk (W v N) v N s 3 2 (2 ^ s) (3 ^ ones v s) where
  pos := W_pos v N
  step_up := fun i h hv => W_step_true v N i h hv
  step_down := fun i h hv => by
    have e := W_step_false v N i h hv
    have p := W_pos v N (i + 1)
    omega
  period := fun i h => W_period v N s hper i h
  up_period := hper
  hq := by decide
  hqp := by decide
  hP := Nat.pow_pos (by decide)
  hPQ := hpos

/-! ## Words as lists, and their rotations -/

/-- The number of ones of a word. -/
def lones : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + lones t

/-- A word is a coefficient survivor: every nonempty prefix, of length `i + 1`
    with `a` ones, has `2^(i+1) < 3^a`. -/
def Surv (w : List Bool) : Prop :=
  ∀ i, i < w.length → 2 ^ (i + 1) < 3 ^ lones (w.take (i + 1))

instance (w : List Bool) : Decidable (Surv w) := by
  unfold Surv; exact Nat.decidableBallLT _ _

/-- The periodic extension of a word. -/
def ext (w : List Bool) (i : Nat) : Bool := w.getD (i % w.length) false

/-- The rotation of a word that starts at its letter `g` (at the letter
    `g mod length` if `g` is not below the length). -/
def rot (g : Nat) (w : List Bool) : List Bool :=
  (List.range w.length).map (fun i => ext w (g + i))

theorem lones_append (a b : List Bool) : lones (a ++ b) = lones a + lones b := by
  induction a with
  | nil => simp [lones]
  | cons x t ih => simp only [List.cons_append, lones, ih]; omega

theorem lones_take_succ (w : List Bool) (i : Nat) (h : i < w.length) :
    lones (w.take (i + 1)) = lones (w.take i) + (if w.getD i false then 1 else 0) := by
  rw [List.take_add_one, lones_append, List.getD_eq_getElem?_getD]
  have e : w[i]? = some w[i] := List.getElem?_eq_getElem h
  rw [e]
  simp [lones]

theorem ext_period (w : List Bool) (i : Nat) : ext w (i + w.length) = ext w i := by
  unfold ext; rw [Nat.add_mod_right]

theorem ext_lt (w : List Bool) (i : Nat) (h : i < w.length) : ext w i = w.getD i false := by
  unfold ext; rw [Nat.mod_eq_of_lt h]

theorem ones_ext (w : List Bool) (i : Nat) (h : i ≤ w.length) :
    ones (ext w) i = lones (w.take i) := by
  induction i with
  | zero => simp [ones, lones]
  | succ i ih =>
    simp only [ones]
    rw [ih (by omega), ext_lt w i (by omega), lones_take_succ w i (by omega)]

theorem ones_ext_length (w : List Bool) : ones (ext w) w.length = lones w := by
  rw [ones_ext w w.length (Nat.le_refl _), List.take_length]

theorem ones_shift (v : Nat → Bool) (g n : Nat) :
    ones (fun i => v (g + i)) n + ones v g = ones v (g + n) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have e : g + (n + 1) = (g + n) + 1 := by omega
    rw [e]
    simp only [ones]
    omega

theorem ones_congr (v v' : Nat → Bool) (n : Nat) (h : ∀ i, i < n → v i = v' i) :
    ones v n = ones v' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ones]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem ones_le (v : Nat → Bool) (a d : Nat) : ones v a ≤ ones v (a + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have e : a + (d + 1) = (a + d) + 1 := by omega
    rw [e]
    simp only [ones]
    omega

theorem length_rot (g : Nat) (w : List Bool) : (rot g w).length = w.length := by
  simp [rot]

theorem getD_rot (g : Nat) (w : List Bool) (i : Nat) (h : i < w.length) :
    (rot g w).getD i false = ext w (g + i) := by
  simp [rot, List.getD_eq_getElem?_getD, h]

theorem ext_rot (g : Nat) (w : List Bool) (i : Nat) : ext (rot g w) i = ext w (g + i) := by
  by_cases hs : w.length = 0
  · have hw : w = [] := List.eq_nil_of_length_eq_zero hs
    subst hw
    simp [ext, rot]
  · have hpos : 0 < w.length := by omega
    have e1 : ext (rot g w) i = (rot g w).getD (i % w.length) false := by
      unfold ext; rw [length_rot]
    rw [e1, getD_rot g w (i % w.length) (Nat.mod_lt _ hpos)]
    unfold ext
    have e2 : (g + i % w.length) % w.length = (g + i) % w.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [e2]

theorem lones_take_rot (w : List Bool) (g i : Nat) (h : i ≤ w.length) :
    lones ((rot g w).take i) = ones (ext w) (g + i) - ones (ext w) g := by
  rw [← ones_ext (rot g w) i (by rw [length_rot]; exact h)]
  rw [ones_congr (ext (rot g w)) (fun k => ext w (g + k)) i (fun k _ => ext_rot g w k)]
  have := ones_shift (ext w) g i
  omega

theorem W_lt_iff (v : Nat → Bool) (N g d : Nat) (h : g + d + 1 ≤ N) :
    W v N g < W v N (g + d + 1) ↔ 2 ^ (d + 1) < 3 ^ (ones v (g + d + 1) - ones v g) := by
  have hm := ones_le v g (d + 1)
  have eg : g + (d + 1) = g + d + 1 := by omega
  rw [eg] at hm
  obtain ⟨c, hc⟩ : ∃ c, ones v (g + d + 1) = ones v g + c := ⟨ones v (g + d + 1) - ones v g, by omega⟩
  have eN : N - g = (N - (g + d + 1)) + (d + 1) := by omega
  have p1 : 2 ^ (N - (g + d + 1) + (d + 1)) = 2 ^ (N - (g + d + 1)) * 2 ^ (d + 1) :=
    Nat.pow_add _ _ _
  have p2 : 3 ^ (ones v g + c) = 3 ^ ones v g * 3 ^ c := Nat.pow_add _ _ _
  unfold W
  rw [hc, eN, Nat.add_sub_cancel_left, p1, p2]
  have e1 : 3 ^ ones v g * (2 ^ (N - (g + d + 1)) * 2 ^ (d + 1)) =
      (3 ^ ones v g * 2 ^ (N - (g + d + 1))) * 2 ^ (d + 1) := by ac_rfl
  have e2 : 3 ^ ones v g * 3 ^ c * 2 ^ (N - (g + d + 1)) =
      (3 ^ ones v g * 2 ^ (N - (g + d + 1))) * 3 ^ c := by ac_rfl
  rw [e1, e2]
  exact Nat.mul_lt_mul_left (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The rotation at `g` is a survivor exactly when `g` is a good index. -/
theorem surv_rot_iff_good (w : List Bool) (N g : Nat) (hN : g + w.length ≤ N) :
    Surv (rot g w) ↔ Good (W (ext w) N) w.length g := by
  unfold Surv Good
  rw [length_rot]
  constructor
  · intro h d hd
    rw [W_lt_iff (ext w) N g d (by omega)]
    have h' := h d hd
    rw [lones_take_rot w g (d + 1) (by omega)] at h'
    have e : g + (d + 1) = g + d + 1 := by omega
    rw [e] at h'
    exact h'
  · intro h i hi
    have h' := h i hi
    rw [W_lt_iff (ext w) N g i (by omega)] at h'
    rw [lones_take_rot w g (i + 1) (by omega)]
    have e : g + (i + 1) = g + i + 1 := by omega
    rw [e]
    exact h'

/-- The number of rotations of `w` that are survivors. -/
def goodRot (w : List Bool) : Nat := cnt (fun g => Surv (rot g w)) 0 w.length

/-- The number of rotations of `w` that are survivors and end in a one. -/
def goodRot1 (w : List Bool) : Nat :=
  cnt (fun g => Surv (rot g w) ∧ (rot g w).getD (w.length - 1) false = true) 0 w.length

/-- Cycle lemma, lower bound: with `j` ones and length `s`, `2^s < 3^j`, the
    number `Γ` of survivor rotations satisfies `(3/2)^Γ ≥ 3^j / 2^s`. -/
theorem goodRot_lower (w : List Bool) (hs : 0 < w.length) (hpos : 2 ^ w.length < 3 ^ lones w) :
    3 ^ lones w * 2 ^ goodRot w ≤ 3 ^ goodRot w * 2 ^ w.length := by
  have hpos' : 2 ^ w.length < 3 ^ ones (ext w) w.length := by rw [ones_ext_length]; exact hpos
  have hw := forward_walk (ext w) (3 * w.length) w.length (ext_period w) hpos'
  have key := hw.good_count_lower hs (Nat.le_refl _)
  rw [ones_ext_length] at key
  have hc : cnt (Good (W (ext w) (3 * w.length)) w.length) 0 w.length = goodRot w := by
    unfold goodRot
    apply cnt_congr
    intro i h1 h2
    exact (surv_rot_iff_good w (3 * w.length) i (by omega)).symm
  rw [hc] at key
  exact key

/-- Cycle lemma, upper bound: the number `Γ₁` of survivor rotations that end
    in a one satisfies `(3/2)^Γ₁ ≤ 3^j / 2^s`. -/
theorem goodRot1_upper (w : List Bool) (hs : 0 < w.length) (hpos : 2 ^ w.length < 3 ^ lones w) :
    3 ^ goodRot1 w * 2 ^ w.length ≤ 3 ^ lones w * 2 ^ goodRot1 w := by
  have hpos' : 2 ^ w.length < 3 ^ ones (ext w) w.length := by rw [ones_ext_length]; exact hpos
  have hw := forward_walk (ext w) (3 * w.length) w.length (ext_period w) hpos'
  have key := hw.good1_count_upper hs (Nat.le_refl _)
  rw [ones_ext_length] at key
  have hc : cnt (Good1 (W (ext w) (3 * w.length)) (ext w) w.length) 0 w.length = goodRot1 w := by
    unfold goodRot1
    apply cnt_congr
    intro i h1 h2
    unfold Good1
    rw [getD_rot i w (w.length - 1) (by omega)]
    have e : i + (w.length - 1) = i + w.length - 1 := by omega
    rw [e]
    constructor
    · intro h; exact ⟨(surv_rot_iff_good w (3 * w.length) i (by omega)).mpr h.1, h.2⟩
    · intro h; exact ⟨(surv_rot_iff_good w (3 * w.length) i (by omega)).mp h.1, h.2⟩
  rw [hc] at key
  exact key

/-! ## All words of a class, and the action of rotations -/

/-- All words of length `n` with `k` ones. -/
def wordsK : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (wordsK n 0).map (fun t => false :: t)
  | n + 1, k + 1 =>
    (wordsK n k).map (fun t => true :: t) ++ (wordsK n (k + 1)).map (fun t => false :: t)

/-- Binomial coefficients, by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem length_wordsK (n k : Nat) : (wordsK n k).length = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => simp [wordsK, ih, choose_zero]
    | succ k => simp [wordsK, ih, choose]

theorem mem_wordsK (n k : Nat) (w : List Bool) :
    w ∈ wordsK n k ↔ w.length = n ∧ lones w = k := by
  induction n generalizing k w with
  | zero =>
    cases k with
    | zero =>
      simp only [wordsK, List.mem_singleton]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · intro h; exact List.eq_nil_of_length_eq_zero h.1
    | succ k =>
      simp only [wordsK, List.not_mem_nil, false_iff]
      intro h
      have hw : w = [] := List.eq_nil_of_length_eq_zero h.1
      subst hw
      simp [lones] at h
  | succ n ih =>
    cases k with
    | zero =>
      simp only [wordsK, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h := (ih 0 t).mp ht
        simp [lones, h.1, h.2]
      · intro h
        cases w with
        | nil => simp at h
        | cons b t =>
          cases b with
          | true => simp [lones] at h
          | false =>
            have h1 : t.length = n := by simpa using h.1
            have h2 : lones t = 0 := by simpa [lones] using h.2
            exact ⟨t, (ih 0 t).mpr ⟨h1, h2⟩, rfl⟩
    | succ k =>
      simp only [wordsK, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · have h := (ih k t).mp ht
          simp [lones, h.1, h.2]
          omega
        · have h := (ih (k + 1) t).mp ht
          simp [lones, h.1, h.2]
      · intro h
        cases w with
        | nil => simp at h
        | cons b t =>
          cases b with
          | true =>
            have h1 : t.length = n := by simpa using h.1
            have h2 : lones t = k := by
              have := h.2
              simp [lones] at this
              omega
            exact Or.inl ⟨t, (ih k t).mpr ⟨h1, h2⟩, rfl⟩
          | false =>
            have h1 : t.length = n := by simpa using h.1
            have h2 : lones t = k + 1 := by simpa [lones] using h.2
            exact Or.inr ⟨t, (ih (k + 1) t).mpr ⟨h1, h2⟩, rfl⟩

theorem nodup_map_cons (b : Bool) (L : List (List Bool)) (hL : L.Nodup) :
    (L.map (fun t => b :: t)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact hL.imp (fun h heq => h (by simpa using heq))

theorem nodup_wordsK (n k : Nat) : (wordsK n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [wordsK]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [wordsK]
      exact nodup_map_cons false _ (ih 0)
    | succ k =>
      simp only [wordsK]
      rw [List.nodup_append]
      refine ⟨nodup_map_cons true _ (ih k), nodup_map_cons false _ (ih (k + 1)), ?_⟩
      intro a ha b hb
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
      simp

theorem eq_of_getD : ∀ (a b : List Bool), a.length = b.length →
    (∀ i, i < a.length → a.getD i false = b.getD i false) → a = b
  | [], b, hl, _ => by
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    rw [hb]
  | _ :: _, [], hl, _ => by simp at hl
  | x :: t, y :: u, hl, h => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ht : t = u := eq_of_getD t u (by simpa using hl) (fun i hi => by
      have h1 := h (i + 1) (by simp; omega)
      simpa only [List.getD_cons_succ] using h1)
    rw [h0, ht]

theorem lones_rot (g : Nat) (w : List Bool) : lones (rot g w) = lones w := by
  rw [← ones_ext_length (rot g w), length_rot]
  rw [ones_congr (ext (rot g w)) (fun k => ext w (g + k)) w.length (fun k _ => ext_rot g w k)]
  have h1 := ones_shift (ext w) g w.length
  have h2 := ones_add_period (ext w) w.length (ext_period w) g
  rw [ones_ext_length] at h2
  omega

theorem rot_rot_inv (w : List Bool) (g : Nat) (hg : g ≤ w.length) :
    rot (w.length - g) (rot g w) = w := by
  apply eq_of_getD
  · rw [length_rot, length_rot]
  · intro i hi
    rw [length_rot, length_rot] at hi
    rw [getD_rot (w.length - g) (rot g w) i (by rw [length_rot]; exact hi), ext_rot]
    have e : g + (w.length - g + i) = i + w.length := by omega
    rw [e, ext_period, ext_lt w i hi]

theorem rot_mem (s j g : Nat) (w : List Bool) (h : w ∈ wordsK s j) : rot g w ∈ wordsK s j := by
  rw [mem_wordsK] at *
  exact ⟨by rw [length_rot]; exact h.1, by rw [lones_rot]; exact h.2⟩

/-- A rotation permutes the words of a class. -/
theorem perm_rot (s j g : Nat) (hg : g ≤ s) :
    ((wordsK s j).map (rot g)).Perm (wordsK s j) := by
  have hnd := nodup_wordsK s j
  have hnd' : ((wordsK s j).map (rot g)).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro a b ha hb hab heq
    apply hab
    have la := ((mem_wordsK s j a).mp ha).1
    have lb := ((mem_wordsK s j b).mp hb).1
    have ea := rot_rot_inv a g (by omega)
    have eb := rot_rot_inv b g (by omega)
    rw [la] at ea
    rw [lb] at eb
    calc a = rot (s - g) (rot g a) := ea.symm
      _ = rot (s - g) (rot g b) := by rw [heq]
      _ = b := eb
  rw [List.perm_ext_iff_of_nodup hnd' hnd]
  intro u
  constructor
  · intro hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact rot_mem s j g a ha
  · intro hu
    have lu := ((mem_wordsK s j u).mp hu).1
    refine List.mem_map.mpr ⟨rot (s - g) u, rot_mem s j (s - g) u hu, ?_⟩
    have e := rot_rot_inv u (s - g) (by omega)
    rw [lu] at e
    have e2 : s - (s - g) = g := by omega
    rw [e2] at e
    exact e

/-! ## Double counting -/

/-- The sum of `f` over a list. -/
def lsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: t => f a + lsum f t

/-- The sum of `f g` over `g < n`. -/
def gsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => gsum f n + f n

theorem lsum_add {α : Type} (f g : α → Nat) (L : List α) :
    lsum (fun a => f a + g a) L = lsum f L + lsum g L := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [lsum, ih]; omega

theorem lsum_ite {α : Type} (P : α → Prop) [DecidablePred P] (L : List α) :
    lsum (fun a => if P a then 1 else 0) L = L.countP (fun a => decide (P a)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [lsum, ih, List.countP_cons]
    by_cases h : P a
    · simp [h]; omega
    · simp [h]

theorem lsum_congr {α : Type} (f g : α → Nat) (L : List α) (h : ∀ a, a ∈ L → f a = g a) :
    lsum f L = lsum g L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [lsum]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem lsum_ge {α : Type} (f : α → Nat) (c : Nat) (L : List α) (h : ∀ a, a ∈ L → c ≤ f a) :
    c * L.length ≤ lsum f L := by
  induction L with
  | nil => simp [lsum]
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [lsum, List.length_cons, Nat.mul_succ]
    omega

theorem lsum_le {α : Type} (f : α → Nat) (c : Nat) (L : List α) (h : ∀ a, a ∈ L → f a ≤ c) :
    lsum f L ≤ c * L.length := by
  induction L with
  | nil => simp [lsum]
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [lsum, List.length_cons, Nat.mul_succ]
    omega

theorem lsum_zero {α : Type} (L : List α) : lsum (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [lsum, ih]

theorem lsum_cnt {α : Type} (P : Nat → α → Prop) [∀ g a, Decidable (P g a)]
    (L : List α) (n : Nat) :
    lsum (fun a => cnt (fun g => P g a) 0 n) L =
      gsum (fun g => L.countP (fun a => decide (P g a))) n := by
  induction n with
  | zero => simp only [cnt, gsum]; exact lsum_zero L
  | succ n ih =>
    simp only [cnt, gsum, Nat.zero_add]
    rw [lsum_add (fun a => cnt (fun g => P g a) 0 n) (fun a => if P n a then 1 else 0) L,
      ih, lsum_ite (fun a => P n a) L]

theorem gsum_const (c n : Nat) (f : Nat → Nat) (h : ∀ g, g < n → f g = c) :
    gsum f n = n * c := by
  induction n with
  | zero => simp [gsum]
  | succ n ih =>
    simp only [gsum]
    rw [ih (fun g hg => h g (by omega)), h n (by omega), Nat.succ_mul]

/-- The number of survivors of length `s` with `j` ones. -/
def G (s j : Nat) : Nat := (wordsK s j).countP (fun w => decide (Surv w))

/-- The number of survivors of length `s + 1` with `j + 1` ones that end in a one. -/
def G1 (s j : Nat) : Nat :=
  (wordsK (s + 1) (j + 1)).countP (fun u => decide (Surv u ∧ u.getD s false = true))

/-- Each survivor is the rotation at `g` of exactly one word, for each `g`. -/
theorem sum_goodRot (s j : Nat) : lsum goodRot (wordsK s j) = s * G s j := by
  have h1 : lsum goodRot (wordsK s j) =
      lsum (fun w => cnt (fun g => Surv (rot g w)) 0 s) (wordsK s j) := by
    apply lsum_congr
    intro w hw
    unfold goodRot
    rw [((mem_wordsK s j w).mp hw).1]
  rw [h1, lsum_cnt (fun g w => Surv (rot g w)) (wordsK s j) s]
  apply gsum_const
  intro g hg
  have hp := perm_rot s j g (by omega)
  have hc := List.Perm.countP_eq (fun w => decide (Surv w)) hp
  rw [List.countP_map] at hc
  exact hc

theorem sum_goodRot1 (s j : Nat) :
    lsum goodRot1 (wordsK (s + 1) (j + 1)) = (s + 1) * G1 s j := by
  have h1 : lsum goodRot1 (wordsK (s + 1) (j + 1)) =
      lsum (fun w => cnt (fun g => Surv (rot g w) ∧ (rot g w).getD s false = true) 0 (s + 1))
        (wordsK (s + 1) (j + 1)) := by
    apply lsum_congr
    intro w hw
    unfold goodRot1
    rw [((mem_wordsK (s + 1) (j + 1) w).mp hw).1]
    rfl
  rw [h1, lsum_cnt (fun g w => Surv (rot g w) ∧ (rot g w).getD s false = true)
    (wordsK (s + 1) (j + 1)) (s + 1)]
  apply gsum_const
  intro g hg
  have hp := perm_rot (s + 1) (j + 1) g (by omega)
  have hc := List.Perm.countP_eq (fun u => decide (Surv u ∧ u.getD s false = true)) hp
  rw [List.countP_map] at hc
  exact hc

/-! ## The bounds for one word, in terms of `m` -/

theorem ratio_down (X Y a d : Nat) (h : 3 ^ (a + d) * X < Y * 2 ^ (a + d)) :
    3 ^ a * X < Y * 2 ^ a := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    have e : a + (d + 1) = (a + d) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ] at h
    have e1 : 3 ^ (a + d) * 3 * X = 3 * (3 ^ (a + d) * X) := by ac_rfl
    have e2 : Y * (2 ^ (a + d) * 2) = 2 * (Y * 2 ^ (a + d)) := by ac_rfl
    rw [e1, e2] at h
    omega

theorem ratio_down_le (X Y a d : Nat) (h : 3 ^ (a + d) * X ≤ Y * 2 ^ (a + d)) :
    3 ^ a * X ≤ Y * 2 ^ a := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    have e : a + (d + 1) = (a + d) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ] at h
    have e1 : 3 ^ (a + d) * 3 * X = 3 * (3 ^ (a + d) * X) := by ac_rfl
    have e2 : Y * (2 ^ (a + d) * 2) = 2 * (Y * 2 ^ (a + d)) := by ac_rfl
    rw [e1, e2] at h
    omega

/-- Every word of the class has at least `m` survivor rotations. -/
theorem goodRot_ge (w : List Bool) (m : Nat) (hs : 0 < w.length)
    (hpos : 2 ^ w.length < 3 ^ lones w) (hm1 : 1 ≤ m)
    (hm : 3 ^ (m - 1) * 2 ^ w.length < 3 ^ lones w * 2 ^ (m - 1)) : m ≤ goodRot w := by
  apply Classical.byContradiction
  intro hcon
  have hlow := goodRot_lower w hs hpos
  obtain ⟨d, hd⟩ : ∃ d, m - 1 = goodRot w + d := ⟨m - 1 - goodRot w, by omega⟩
  rw [hd] at hm
  have h := ratio_down (2 ^ w.length) (3 ^ lones w) (goodRot w) d hm
  omega

/-- Every word of the class has at most `m` survivor rotations that end in a one. -/
theorem goodRot1_le (w : List Bool) (m s j : Nat) (hl : w.length = s + 1) (hj : lones w = j + 1)
    (hpos : 2 ^ s < 3 ^ j) (hm : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) : goodRot1 w ≤ m := by
  apply Classical.byContradiction
  intro hcon
  have hpos' : 2 ^ w.length < 3 ^ lones w := by
    rw [hl, hj, Nat.pow_succ, Nat.pow_succ]; omega
  have hup := goodRot1_upper w (by omega) hpos'
  obtain ⟨d, hd⟩ : ∃ d, goodRot1 w = (m + 1) + d := ⟨goodRot1 w - (m + 1), by omega⟩
  rw [hd, hl, hj] at hup
  have h := ratio_down_le (2 ^ (s + 1)) (3 ^ (j + 1)) (m + 1) d hup
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at h
  have e1 : 3 ^ m * 3 * (2 ^ s * 2) = 6 * (3 ^ m * 2 ^ s) := by
    have : 3 ^ m * 3 * (2 ^ s * 2) = (3 * 2) * (3 ^ m * 2 ^ s) := by ac_rfl
    rw [this]
  have e2 : 3 ^ j * 3 * (2 ^ m * 2) = 6 * (3 ^ j * 2 ^ m) := by
    have : 3 ^ j * 3 * (2 ^ m * 2) = (3 * 2) * (3 ^ j * 2 ^ m) := by ac_rfl
    rw [this]
  rw [e1, e2] at h
  omega

/-! ## Survivors that end in a one -/

theorem surv_append_true (w : List Bool) :
    Surv (w ++ [true]) ↔ Surv w ∧ 2 ^ (w.length + 1) < 3 ^ (lones w + 1) := by
  unfold Surv
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simp; omega)
      rw [List.take_append_of_le_length (by omega)] at h'
      exact h'
    · have h' := h w.length (by simp)
      rw [List.take_of_length_le (by simp), lones_append] at h'
      simpa [lones] using h'
  · intro h i hi
    by_cases hc : i < w.length
    · rw [List.take_append_of_le_length (by omega)]
      exact h.1 i hc
    · have e : i = w.length := by
        simp at hi
        omega
      subst e
      rw [List.take_of_length_le (by simp), lones_append]
      simpa [lones] using h.2

theorem last_split (s : Nat) : ∀ (u : List Bool), u.length = s + 1 →
    u = u.take s ++ [u.getD s false] := by
  induction s with
  | zero =>
    intro u hl
    cases u with
    | nil => simp at hl
    | cons x t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst ht
      rfl
  | succ s ih =>
    intro u hl
    cases u with
    | nil => simp at hl
    | cons x t =>
      have ht : t.length = s + 1 := by simpa using hl
      have h := ih t ht
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      rw [← h]

/-- Appending a one is a bijection from the survivors of the class `(s, j)` to
    the survivors of the class `(s + 1, j + 1)` that end in a one. -/
theorem G1_eq_G (s j : Nat) (hpos : 2 ^ s < 3 ^ j) : G1 s j = G s j := by
  unfold G1 G
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have nd1 : (((wordsK s j).filter (fun w => decide (Surv w))).map
      (fun w => w ++ [true])).Nodup := by
    have h0 : ((wordsK s j).filter (fun w => decide (Surv w))).Nodup := by
      have h := nodup_wordsK s j
      unfold List.Nodup at *
      exact h.filter _
    unfold List.Nodup at *
    rw [List.pairwise_map]
    exact h0.imp (fun h heq => h (List.append_cancel_right heq))
  have nd2 : ((wordsK (s + 1) (j + 1)).filter
      (fun u => decide (Surv u ∧ u.getD s false = true))).Nodup := by
    have h := nodup_wordsK (s + 1) (j + 1)
    unfold List.Nodup at *
    exact h.filter _
  have hperm : (((wordsK s j).filter (fun w => decide (Surv w))).map
      (fun w => w ++ [true])).Perm
      ((wordsK (s + 1) (j + 1)).filter (fun u => decide (Surv u ∧ u.getD s false = true))) := by
    rw [List.perm_ext_iff_of_nodup nd1 nd2]
    intro u
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, mem_wordsK]
    constructor
    · rintro ⟨w, ⟨⟨hl, hj⟩, hsv⟩, rfl⟩
      refine ⟨⟨by simp [hl], by rw [lones_append]; simp [lones, hj]⟩, ?_, ?_⟩
      · rw [surv_append_true]
        refine ⟨hsv, ?_⟩
        rw [hl, hj, Nat.pow_succ, Nat.pow_succ]
        omega
      · simp [List.getD_eq_getElem?_getD, hl]
    · rintro ⟨⟨hl, hj⟩, hsv, hlast⟩
      have hsplit := last_split s u hl
      rw [hlast] at hsplit
      have hlen : (u.take s).length = s := by simp [hl]
      have hsv' : Surv (u.take s ++ [true]) := by rw [← hsplit]; exact hsv
      have hones : lones (u.take s) = j := by
        have h := congrArg lones hsplit
        rw [lones_append, hj] at h
        simp [lones] at h
        omega
      exact ⟨u.take s, ⟨⟨hlen, hones⟩, ((surv_append_true (u.take s)).mp hsv').1⟩, hsplit.symm⟩
  have h := hperm.length_eq
  rw [List.length_map] at h
  exact h.symm

/-! ## The two-sided ballot bounds -/

/-- **Lower ballot bound.** If `2^s < 3^j` and `(3/2)^(m-1) < 3^j / 2^s`, then
    `m * C(s, j) ≤ s * #G_(s,j)`. -/
theorem ballot_lower (s j m : Nat) (hs : 0 < s) (hpos : 2 ^ s < 3 ^ j) (hm1 : 1 ≤ m)
    (hm : 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1)) : m * choose s j ≤ s * G s j := by
  rw [← sum_goodRot, ← length_wordsK]
  apply lsum_ge
  intro w hw
  obtain ⟨hl, hj⟩ := (mem_wordsK s j w).mp hw
  apply goodRot_ge w m (by omega) (by rw [hl, hj]; exact hpos) hm1
  rw [hl, hj]
  exact hm

/-- **Upper ballot bound.** If `2^s < 3^j` and `3^j / 2^s < (3/2)^m`, then
    `(s + 1) * #G_(s,j) ≤ m * C(s + 1, j + 1)`. -/
theorem ballot_upper (s j m : Nat) (hpos : 2 ^ s < 3 ^ j)
    (hm : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) : (s + 1) * G s j ≤ m * choose (s + 1) (j + 1) := by
  rw [← G1_eq_G s j hpos, ← sum_goodRot1, ← length_wordsK]
  apply lsum_le
  intro w hw
  obtain ⟨hl, hj⟩ := (mem_wordsK (s + 1) (j + 1) w).mp hw
  exact goodRot1_le w m s j hl hj hpos hm

/-! ## The upper bound in the form `(j + 1) * #G ≤ m * C(s, j)` -/

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show choose n 0 + choose n 1 = n + 1
    rw [choose_zero, ih]
    omega

theorem succ_mul_choose (n k : Nat) :
    (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose_zero, choose_one]
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have c1 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      have c2 : choose (n + 1 + 1) (k + 1 + 1) =
          choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1) := rfl
      have l1 : (n + 1 + 1) * choose (n + 1) (k + 1) =
          (n + 1) * choose n k + (n + 1) * choose n (k + 1) + choose (n + 1) (k + 1) := by
        rw [Nat.succ_mul (n + 1) (choose (n + 1) (k + 1))]
        rw [c1, Nat.mul_add]
      have r1 : (k + 1 + 1) * choose (n + 1 + 1) (k + 1 + 1) =
          (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) +
            (k + 1 + 1) * choose (n + 1) (k + 1 + 1) := by
        rw [c2, Nat.mul_add, Nat.succ_mul (k + 1) (choose (n + 1) (k + 1))]
      rw [l1, r1, h1, h2]
      omega

/-- **Upper ballot bound**, in the usual form. -/
theorem ballot_upper' (s j m : Nat) (hpos : 2 ^ s < 3 ^ j)
    (hm : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) : (j + 1) * G s j ≤ m * choose s j := by
  have h := ballot_upper s j m hpos hm
  have hid := succ_mul_choose s j
  have a1 := Nat.mul_le_mul_left (j + 1) h
  have e1 : (j + 1) * ((s + 1) * G s j) = (s + 1) * ((j + 1) * G s j) := by ac_rfl
  have e2 : (j + 1) * (m * choose (s + 1) (j + 1)) = m * ((j + 1) * choose (s + 1) (j + 1)) := by
    ac_rfl
  rw [e1, e2, ← hid] at a1
  have e3 : m * ((s + 1) * choose s j) = (s + 1) * (m * choose s j) := by ac_rfl
  rw [e3] at a1
  exact Nat.le_of_mul_le_mul_left a1 (by omega)

/-! ## The number `m` -/

theorem three_pow_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem two_pow_even (n : Nat) (h : 0 < n) : 2 ^ n % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_mod_left]

/-- `3^a * 2^s = 3^j * 2^a` forces `a = s = j`. -/
theorem pow_eq_forces (a s j : Nat) (h : 3 ^ a * 2 ^ s = 3 ^ j * 2 ^ a) : a = s ∧ j = s := by
  have hpa : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have hps : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have has : a = s := by
    apply Classical.byContradiction
    intro hne
    by_cases hlt : a < s
    · obtain ⟨e, he⟩ : ∃ e, s = a + (e + 1) := ⟨s - a - 1, by omega⟩
      rw [he, Nat.pow_add] at h
      have h' : 2 ^ a * (3 ^ a * 2 ^ (e + 1)) = 2 ^ a * 3 ^ j := by
        have e1 : 2 ^ a * (3 ^ a * 2 ^ (e + 1)) = 3 ^ a * (2 ^ a * 2 ^ (e + 1)) := by ac_rfl
        have e2 : 2 ^ a * 3 ^ j = 3 ^ j * 2 ^ a := by ac_rfl
        rw [e1, e2]; exact h
      have h'' := Nat.eq_of_mul_eq_mul_left hpa h'
      have m1 : (3 ^ a * 2 ^ (e + 1)) % 2 = 0 := by
        rw [Nat.mul_mod, two_pow_even (e + 1) (by omega), Nat.mul_zero]
      rw [h'', three_pow_odd] at m1
      omega
    · obtain ⟨e, he⟩ : ∃ e, a = s + (e + 1) := ⟨a - s - 1, by omega⟩
      have h0 := h
      rw [he, Nat.pow_add 2 s (e + 1)] at h0
      have h' : 2 ^ s * 3 ^ (s + (e + 1)) = 2 ^ s * (3 ^ j * 2 ^ (e + 1)) := by
        have e1 : 2 ^ s * 3 ^ (s + (e + 1)) = 3 ^ (s + (e + 1)) * 2 ^ s := by ac_rfl
        have e2 : 2 ^ s * (3 ^ j * 2 ^ (e + 1)) = 3 ^ j * (2 ^ s * 2 ^ (e + 1)) := by ac_rfl
        rw [e1, e2]; exact h0
      have h'' := Nat.eq_of_mul_eq_mul_left hps h'
      have m1 : (3 ^ j * 2 ^ (e + 1)) % 2 = 0 := by
        rw [Nat.mul_mod, two_pow_even (e + 1) (by omega), Nat.mul_zero]
      rw [← h'', three_pow_odd] at m1
      omega
  subst has
  refine ⟨rfl, ?_⟩
  have h' := Nat.eq_of_mul_eq_mul_right hpa h
  apply Classical.byContradiction
  intro hne
  by_cases hlt : a < j
  · have := Nat.pow_lt_pow_right (a := 3) (by decide) hlt
    omega
  · have := Nat.pow_lt_pow_right (a := 3) (by decide) (show j < a by omega)
    omega

theorem exists_least (P : Nat → Prop) [DecidablePred P] (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hc : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hp⟩ := hc
      exact ih k hk hp
    · exact ⟨n, h, fun k hk hp => hc ⟨k, hk, hp⟩⟩

/-- **The two-sided ballot bounds.** For `j < s` with `2^s < 3^j` there is
    an integer `m ≥ 1`, determined by `(3/2)^(m-1) < 3^j / 2^s < (3/2)^m`, with
    `m * C(s, j) ≤ s * #G_(s,j)` and `(j + 1) * #G_(s,j) ≤ m * C(s, j)`. -/
theorem ballot_bounds (s j : Nat) (hj : j < s) (hpos : 2 ^ s < 3 ^ j) :
    ∃ m, 1 ≤ m ∧ 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) ∧ 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s ∧
      m * choose s j ≤ s * G s j ∧ (j + 1) * G s j ≤ m * choose s j := by
  -- the condition holds at j + 1
  have hend : 3 ^ j * 2 ^ (j + 1) < 3 ^ (j + 1) * 2 ^ s := by
    have h1 : 2 ^ (j + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 0 < 3 ^ j := Nat.pow_pos (by decide)
    have a1 : 3 ^ j * 2 ^ (j + 1) ≤ 3 ^ j * 2 ^ s := Nat.mul_le_mul_left _ h1
    have a2 : 3 ^ j * 2 ^ s < 3 ^ (j + 1) * 2 ^ s := by
      rw [Nat.pow_succ]
      have p2 : 0 < 3 ^ j * 2 ^ s := Nat.mul_pos h3 (Nat.pow_pos (by decide))
      have e : 3 ^ j * 3 * 2 ^ s = 3 * (3 ^ j * 2 ^ s) := by ac_rfl
      rw [e]; omega
    omega
  obtain ⟨m, hm, hmin⟩ := exists_least (fun m => 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) (j + 1) hend
  have hm1 : 1 ≤ m := by
    apply Classical.byContradiction
    intro hc
    have h0 : m = 0 := by omega
    subst h0
    simp at hm
    omega
  have hlow : 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) := by
    have hnot := hmin (m - 1) (by omega)
    have hne : 3 ^ (m - 1) * 2 ^ s ≠ 3 ^ j * 2 ^ (m - 1) := by
      intro heq
      have := pow_eq_forces (m - 1) s j heq
      omega
    have hnot' : ¬ (3 ^ j * 2 ^ (m - 1) < 3 ^ (m - 1) * 2 ^ s) := hnot
    omega
  exact ⟨m, hm1, hlow, hm, ballot_lower s j m (by omega) hpos hm1 hlow,
    ballot_upper' s j m hpos hm⟩

/-- The number `m` is determined by the two strict inequalities. -/
theorem m_unique (s j m m' : Nat) (h1 : 1 ≤ m) (h1' : 1 ≤ m')
    (hl : 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1)) (hu : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s)
    (hl' : 3 ^ (m' - 1) * 2 ^ s < 3 ^ j * 2 ^ (m' - 1))
    (hu' : 3 ^ j * 2 ^ m' < 3 ^ m' * 2 ^ s) : m = m' := by
  apply Classical.byContradiction
  intro hne
  by_cases hlt : m < m'
  · obtain ⟨d, hd⟩ : ∃ d, m' - 1 = m + d := ⟨m' - 1 - m, by omega⟩
    rw [hd] at hl'
    have := ratio_down (2 ^ s) (3 ^ j) m d hl'
    omega
  · obtain ⟨d, hd⟩ : ∃ d, m - 1 = m' + d := ⟨m - 1 - m', by omega⟩
    rw [hd] at hl
    have := ratio_down (2 ^ s) (3 ^ j) m' d hl
    omega

/-- The number `m` of `ballot_bounds` is the largest `n ≥ 1` with
    `(3/2)^(n-1) < 3^j / 2^s`. -/
theorem m_is_largest (s j m n : Nat) (hu : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) (hn : 1 ≤ n)
    (hP : 3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1)) : n ≤ m := by
  apply Classical.byContradiction
  intro hcon
  obtain ⟨d, hd⟩ : ∃ d, n - 1 = m + d := ⟨n - 1 - m, by omega⟩
  rw [hd] at hP
  have := ratio_down (2 ^ s) (3 ^ j) m d hP
  omega

/-- For `n ≤ j + 1` and `n ≤ s + 1` the condition on `n` is
    `2^(s+1-n) < 3^(j+1-n)`, the form used in the note. -/
theorem m_note_form (s j n : Nat) (hn : 1 ≤ n) (hj : n ≤ j + 1) (hs : n ≤ s + 1) :
    3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1) ↔ 2 ^ (s + 1 - n) < 3 ^ (j + 1 - n) := by
  have p2 : 2 ^ (s + 1 - n) * 2 ^ (n - 1) = 2 ^ s := by
    rw [← Nat.pow_add]
    have e : s + 1 - n + (n - 1) = s := by omega
    rw [e]
  have p3 : 3 ^ (j + 1 - n) * 3 ^ (n - 1) = 3 ^ j := by
    rw [← Nat.pow_add]
    have e : j + 1 - n + (n - 1) = j := by omega
    rw [e]
  rw [← p2, ← p3]
  have e1 : 3 ^ (n - 1) * (2 ^ (s + 1 - n) * 2 ^ (n - 1)) =
      (3 ^ (n - 1) * 2 ^ (n - 1)) * 2 ^ (s + 1 - n) := by ac_rfl
  have e2 : 3 ^ (j + 1 - n) * 3 ^ (n - 1) * 2 ^ (n - 1) =
      (3 ^ (n - 1) * 2 ^ (n - 1)) * 3 ^ (j + 1 - n) := by ac_rfl
  rw [e1, e2]
  exact Nat.mul_lt_mul_left (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-! ## The walk read backwards: a one raises the height by one, a zero lowers it by `log2 3 - 1` -/

/-- The number of zeros among the letters `v 0, ..., v (i-1)`. -/
def zeros (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => zeros v i + (if v i then 0 else 1)

theorem zeros_le (v : Nat → Bool) (i : Nat) : zeros v i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    simp only [zeros]
    split <;> omega

/-- Weights of the walk in which a one is an up-step by one and a zero a
    down-step by `log2 3 - 1`: `2^i * 3^(N - zeros)`, for `i ≤ N`. -/
def WR (v : Nat → Bool) (N i : Nat) : Nat := 2 ^ i * 3 ^ (N - zeros v i)

theorem WR_pos (v : Nat → Bool) (N i : Nat) : 0 < WR v N i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem WR_step_true (v : Nat → Bool) (N i : Nat) (hv : v i = true) :
    WR v N (i + 1) = 2 * WR v N i := by
  unfold WR
  simp only [zeros, hv, if_true, Nat.add_zero, Nat.pow_succ]
  ac_rfl

theorem WR_step_false (v : Nat → Bool) (N i : Nat) (h : i < N) (hv : v i = false) :
    3 * WR v N (i + 1) = 2 * WR v N i := by
  have hz := zeros_le v i
  have ez : zeros v (i + 1) = zeros v i + 1 := by simp [zeros, hv]
  have e : N - zeros v i = (N - (zeros v i + 1)) + 1 := by omega
  unfold WR
  rw [ez, e, Nat.pow_succ, Nat.pow_succ]
  ac_rfl

theorem zeros_add_period (v : Nat → Bool) (s : Nat) (hper : ∀ i, v (i + s) = v i) (i : Nat) :
    zeros v (i + s) = zeros v i + zeros v s := by
  induction i with
  | zero => simp [zeros]
  | succ i ih =>
    have e : i + 1 + s = (i + s) + 1 := by omega
    rw [e]
    simp only [zeros]
    rw [ih, hper i]
    omega

theorem WR_period (v : Nat → Bool) (N s : Nat) (hper : ∀ i, v (i + s) = v i) (i : Nat)
    (h : i + s ≤ N) : 3 ^ zeros v s * WR v N (i + s) = 2 ^ s * WR v N i := by
  have hz := zeros_le v (i + s)
  have ez := zeros_add_period v s hper i
  rw [ez] at hz
  have e : N - zeros v i = (N - (zeros v i + zeros v s)) + zeros v s := by omega
  unfold WR
  rw [ez, e, Nat.pow_add, Nat.pow_add]
  ac_rfl

/-- The walk read backwards of a periodic word with `3^B < 2^s` is a `Walk`
    with up-step ratio `2` and period ratio `2^s / 3^B`. -/
theorem reverse_walk (v : Nat → Bool) (N s : Nat) (hper : ∀ i, v (i + s) = v i)
    (hpos : 3 ^ zeros v s < 2 ^ s) : Walk (WR v N) v N s 2 1 (3 ^ zeros v s) (2 ^ s) where
  pos := WR_pos v N
  step_up := fun i _ hv => by rw [WR_step_true v N i hv]; omega
  step_down := fun i h hv => by
    have e := WR_step_false v N i h hv
    have p := WR_pos v N (i + 1)
    omega
  period := fun i h => WR_period v N s hper i h
  up_period := hper
  hq := by decide
  hqp := by decide
  hP := Nat.pow_pos (by decide)
  hPQ := hpos

/-- The number of zeros of a word. -/
def lzeros : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 0 else 1) + lzeros t

/-- A word is positive for the walk read backwards: every nonempty prefix,
    of length `i + 1` with `b` zeros, has `3^b < 2^(i+1)`. -/
def RSurv (w : List Bool) : Prop :=
  ∀ i, i < w.length → 3 ^ lzeros (w.take (i + 1)) < 2 ^ (i + 1)

instance (w : List Bool) : Decidable (RSurv w) := by
  unfold RSurv; exact Nat.decidableBallLT _ _

theorem lzeros_append (a b : List Bool) : lzeros (a ++ b) = lzeros a + lzeros b := by
  induction a with
  | nil => simp [lzeros]
  | cons x t ih => simp only [List.cons_append, lzeros, ih]; omega

theorem lzeros_add_lones (w : List Bool) : lzeros w + lones w = w.length := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    simp only [lzeros, lones, List.length_cons]
    cases x <;> simp <;> omega

theorem lzeros_take_succ (w : List Bool) (i : Nat) (h : i < w.length) :
    lzeros (w.take (i + 1)) = lzeros (w.take i) + (if w.getD i false then 0 else 1) := by
  rw [List.take_add_one, lzeros_append, List.getD_eq_getElem?_getD]
  have e : w[i]? = some w[i] := List.getElem?_eq_getElem h
  rw [e]
  simp [lzeros]

theorem zeros_ext (w : List Bool) (i : Nat) (h : i ≤ w.length) :
    zeros (ext w) i = lzeros (w.take i) := by
  induction i with
  | zero => simp [zeros, lzeros]
  | succ i ih =>
    simp only [zeros]
    rw [ih (by omega), ext_lt w i (by omega), lzeros_take_succ w i (by omega)]

theorem zeros_ext_length (w : List Bool) : zeros (ext w) w.length = lzeros w := by
  rw [zeros_ext w w.length (Nat.le_refl _), List.take_length]

theorem zeros_shift (v : Nat → Bool) (g n : Nat) :
    zeros (fun i => v (g + i)) n + zeros v g = zeros v (g + n) := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    have e : g + (n + 1) = (g + n) + 1 := by omega
    rw [e]
    simp only [zeros]
    omega

theorem zeros_congr (v v' : Nat → Bool) (n : Nat) (h : ∀ i, i < n → v i = v' i) :
    zeros v n = zeros v' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zeros]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem zeros_mono (v : Nat → Bool) (a d : Nat) : zeros v a ≤ zeros v (a + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have e : a + (d + 1) = (a + d) + 1 := by omega
    rw [e]
    simp only [zeros]
    omega

theorem lzeros_take_rot (w : List Bool) (g i : Nat) (h : i ≤ w.length) :
    lzeros ((rot g w).take i) = zeros (ext w) (g + i) - zeros (ext w) g := by
  rw [← zeros_ext (rot g w) i (by rw [length_rot]; exact h)]
  rw [zeros_congr (ext (rot g w)) (fun k => ext w (g + k)) i (fun k _ => ext_rot g w k)]
  have := zeros_shift (ext w) g i
  omega

theorem WR_lt_iff (v : Nat → Bool) (N g d : Nat) (h : g + d + 1 ≤ N) :
    WR v N g < WR v N (g + d + 1) ↔ 3 ^ (zeros v (g + d + 1) - zeros v g) < 2 ^ (d + 1) := by
  have hm := zeros_mono v g (d + 1)
  have eg : g + (d + 1) = g + d + 1 := by omega
  rw [eg] at hm
  have hz := zeros_le v (g + d + 1)
  obtain ⟨c, hc⟩ : ∃ c, zeros v (g + d + 1) = zeros v g + c :=
    ⟨zeros v (g + d + 1) - zeros v g, by omega⟩
  have eN : N - zeros v g = (N - (zeros v g + c)) + c := by omega
  have p1 : 2 ^ (g + d + 1) = 2 ^ g * 2 ^ (d + 1) := by
    have e : g + d + 1 = g + (d + 1) := by omega
    rw [e, Nat.pow_add]
  have p2 : 3 ^ (N - (zeros v g + c) + c) = 3 ^ (N - (zeros v g + c)) * 3 ^ c := Nat.pow_add _ _ _
  unfold WR
  rw [hc, eN, Nat.add_sub_cancel_left, p1, p2]
  have e1 : 2 ^ g * (3 ^ (N - (zeros v g + c)) * 3 ^ c) =
      (2 ^ g * 3 ^ (N - (zeros v g + c))) * 3 ^ c := by ac_rfl
  have e2 : 2 ^ g * 2 ^ (d + 1) * 3 ^ (N - (zeros v g + c)) =
      (2 ^ g * 3 ^ (N - (zeros v g + c))) * 2 ^ (d + 1) := by ac_rfl
  rw [e1, e2]
  exact Nat.mul_lt_mul_left (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The rotation at `g` is positive for the walk read backwards exactly when
    `g` is a good index of that walk. -/
theorem rsurv_rot_iff_good (w : List Bool) (N g : Nat) (hN : g + w.length ≤ N) :
    RSurv (rot g w) ↔ Good (WR (ext w) N) w.length g := by
  unfold RSurv Good
  rw [length_rot]
  constructor
  · intro h d hd
    rw [WR_lt_iff (ext w) N g d (by omega)]
    have h' := h d hd
    rw [lzeros_take_rot w g (d + 1) (by omega)] at h'
    have e : g + (d + 1) = g + d + 1 := by omega
    rw [e] at h'
    exact h'
  · intro h i hi
    have h' := h i hi
    rw [WR_lt_iff (ext w) N g i (by omega)] at h'
    rw [lzeros_take_rot w g (i + 1) (by omega)]
    have e : g + (i + 1) = g + i + 1 := by omega
    rw [e]
    exact h'

/-- The number of rotation positions of `w` that give a positive word for the
    walk read backwards. -/
def goodRotR (w : List Bool) : Nat := cnt (fun g => RSurv (rot g w)) 0 w.length

/-- The number of those whose rotation ends in a one. -/
def goodRotR1 (w : List Bool) : Nat :=
  cnt (fun g => RSurv (rot g w) ∧ (rot g w).getD (w.length - 1) false = true) 0 w.length

/-- Cycle lemma for the walk read backwards, lower bound: with `B` zeros and
    length `n`, `3^B < 2^n`, the number `Γ` of positive rotations satisfies
    `2^Γ ≥ 2^n / 3^B`. -/
theorem goodRotR_lower (w : List Bool) (hs : 0 < w.length) (hpos : 3 ^ lzeros w < 2 ^ w.length) :
    2 ^ w.length ≤ 2 ^ goodRotR w * 3 ^ lzeros w := by
  have hpos' : 3 ^ zeros (ext w) w.length < 2 ^ w.length := by rw [zeros_ext_length]; exact hpos
  have hw := reverse_walk (ext w) (3 * w.length) w.length (ext_period w) hpos'
  have key := hw.good_count_lower hs (Nat.le_refl _)
  rw [zeros_ext_length, Nat.one_pow, Nat.mul_one] at key
  have hc : cnt (Good (WR (ext w) (3 * w.length)) w.length) 0 w.length = goodRotR w := by
    unfold goodRotR
    apply cnt_congr
    intro i h1 h2
    exact (rsurv_rot_iff_good w (3 * w.length) i (by omega)).symm
  rw [hc] at key
  exact key

/-- Cycle lemma for the walk read backwards, upper bound: the number `Γ₁` of
    positive rotations that end in a one satisfies `2^Γ₁ ≤ 2^n / 3^B`. -/
theorem goodRotR1_upper (w : List Bool) (hs : 0 < w.length)
    (hpos : 3 ^ lzeros w < 2 ^ w.length) :
    2 ^ goodRotR1 w * 3 ^ lzeros w ≤ 2 ^ w.length := by
  have hpos' : 3 ^ zeros (ext w) w.length < 2 ^ w.length := by rw [zeros_ext_length]; exact hpos
  have hw := reverse_walk (ext w) (3 * w.length) w.length (ext_period w) hpos'
  have key := hw.good1_count_upper hs (Nat.le_refl _)
  rw [zeros_ext_length, Nat.one_pow, Nat.mul_one] at key
  have hc : cnt (Good1 (WR (ext w) (3 * w.length)) (ext w) w.length) 0 w.length =
      goodRotR1 w := by
    unfold goodRotR1
    apply cnt_congr
    intro i h1 h2
    unfold Good1
    rw [getD_rot i w (w.length - 1) (by omega)]
    have e : i + (w.length - 1) = i + w.length - 1 := by omega
    rw [e]
    constructor
    · intro h; exact ⟨(rsurv_rot_iff_good w (3 * w.length) i (by omega)).mpr h.1, h.2⟩
    · intro h; exact ⟨(rsurv_rot_iff_good w (3 * w.length) i (by omega)).mp h.1, h.2⟩
  rw [hc] at key
  exact key

/-! ## Counting for the walk read backwards -/

/-- Double counting for an arbitrary property of words: each word with the
    property is the rotation at `g` of exactly one word, for each `g`. -/
theorem sum_rot (S : List Bool → Prop) [DecidablePred S] (s j : Nat) :
    lsum (fun w => cnt (fun g => S (rot g w)) 0 w.length) (wordsK s j) =
      s * (wordsK s j).countP (fun w => decide (S w)) := by
  have h1 : lsum (fun w => cnt (fun g => S (rot g w)) 0 w.length) (wordsK s j) =
      lsum (fun w => cnt (fun g => S (rot g w)) 0 s) (wordsK s j) := by
    apply lsum_congr
    intro w hw
    rw [((mem_wordsK s j w).mp hw).1]
  rw [h1, lsum_cnt (fun g w => S (rot g w)) (wordsK s j) s]
  apply gsum_const
  intro g hg
  have hp := perm_rot s j g (by omega)
  have hc := List.Perm.countP_eq (fun w => decide (S w)) hp
  rw [List.countP_map] at hc
  exact hc

theorem sum_rot1 (S : List Bool → Prop) [DecidablePred S] (s j : Nat) :
    lsum (fun w => cnt (fun g => S (rot g w) ∧ (rot g w).getD (w.length - 1) false = true) 0
        w.length) (wordsK (s + 1) (j + 1)) =
      (s + 1) * (wordsK (s + 1) (j + 1)).countP
        (fun u => decide (S u ∧ u.getD s false = true)) := by
  have h1 : lsum (fun w => cnt (fun g => S (rot g w) ∧
        (rot g w).getD (w.length - 1) false = true) 0 w.length) (wordsK (s + 1) (j + 1)) =
      lsum (fun w => cnt (fun g => S (rot g w) ∧ (rot g w).getD s false = true) 0 (s + 1))
        (wordsK (s + 1) (j + 1)) := by
    apply lsum_congr
    intro w hw
    rw [((mem_wordsK (s + 1) (j + 1) w).mp hw).1]
    rfl
  rw [h1, lsum_cnt (fun g w => S (rot g w) ∧ (rot g w).getD s false = true)
    (wordsK (s + 1) (j + 1)) (s + 1)]
  apply gsum_const
  intro g hg
  have hp := perm_rot (s + 1) (j + 1) g (by omega)
  have hc := List.Perm.countP_eq (fun u => decide (S u ∧ u.getD s false = true)) hp
  rw [List.countP_map] at hc
  exact hc

/-- If appending a one preserves the property on the class `(s, j)`, then it
    is a bijection onto the words of the class `(s + 1, j + 1)` that have the
    property and end in a one. -/
theorem append_true_count (S : List Bool → Prop) [DecidablePred S] (s j : Nat)
    (happ : ∀ w, w.length = s → lones w = j → (S (w ++ [true]) ↔ S w)) :
    (wordsK (s + 1) (j + 1)).countP (fun u => decide (S u ∧ u.getD s false = true)) =
      (wordsK s j).countP (fun w => decide (S w)) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have nd1 : (((wordsK s j).filter (fun w => decide (S w))).map
      (fun w => w ++ [true])).Nodup := by
    have h0 : ((wordsK s j).filter (fun w => decide (S w))).Nodup := by
      have h := nodup_wordsK s j
      unfold List.Nodup at *
      exact h.filter _
    unfold List.Nodup at *
    rw [List.pairwise_map]
    exact h0.imp (fun h heq => h (List.append_cancel_right heq))
  have nd2 : ((wordsK (s + 1) (j + 1)).filter
      (fun u => decide (S u ∧ u.getD s false = true))).Nodup := by
    have h := nodup_wordsK (s + 1) (j + 1)
    unfold List.Nodup at *
    exact h.filter _
  have hperm : (((wordsK s j).filter (fun w => decide (S w))).map
      (fun w => w ++ [true])).Perm
      ((wordsK (s + 1) (j + 1)).filter (fun u => decide (S u ∧ u.getD s false = true))) := by
    rw [List.perm_ext_iff_of_nodup nd1 nd2]
    intro u
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, mem_wordsK]
    constructor
    · rintro ⟨w, ⟨⟨hl, hj⟩, hsv⟩, rfl⟩
      refine ⟨⟨by simp [hl], by rw [lones_append]; simp [lones, hj]⟩, ?_, ?_⟩
      · exact (happ w hl hj).mpr hsv
      · simp [List.getD_eq_getElem?_getD, hl]
    · rintro ⟨⟨hl, hj⟩, hsv, hlast⟩
      have hsplit := last_split s u hl
      rw [hlast] at hsplit
      have hlen : (u.take s).length = s := by simp [hl]
      have hsv' : S (u.take s ++ [true]) := by rw [← hsplit]; exact hsv
      have hones : lones (u.take s) = j := by
        have h := congrArg lones hsplit
        rw [lones_append, hj] at h
        simp [lones] at h
        omega
      exact ⟨u.take s, ⟨⟨hlen, hones⟩, (happ (u.take s) hlen hones).mp hsv'⟩, hsplit.symm⟩
  have h := hperm.length_eq
  rw [List.length_map] at h
  exact h.symm

theorem rsurv_append_true (w : List Bool) :
    RSurv (w ++ [true]) ↔ RSurv w ∧ 3 ^ lzeros w < 2 ^ (w.length + 1) := by
  unfold RSurv
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simp; omega)
      rw [List.take_append_of_le_length (by omega)] at h'
      exact h'
    · have h' := h w.length (by simp)
      rw [List.take_of_length_le (by simp), lzeros_append] at h'
      simpa [lzeros] using h'
  · intro h i hi
    by_cases hc : i < w.length
    · rw [List.take_append_of_le_length (by omega)]
      exact h.1 i hc
    · have e : i = w.length := by
        simp at hi
        omega
      subst e
      rw [List.take_of_length_le (by simp), lzeros_append]
      simpa [lzeros] using h.2

/-- Every word of the class has at least `m` positive rotations. -/
theorem goodRotR_ge (w : List Bool) (m : Nat) (hs : 0 < w.length)
    (hpos : 3 ^ lzeros w < 2 ^ w.length) (hm1 : 1 ≤ m)
    (hm : 2 ^ (m - 1) * 3 ^ lzeros w < 2 ^ w.length) : m ≤ goodRotR w := by
  apply Classical.byContradiction
  intro hcon
  have hlow := goodRotR_lower w hs hpos
  have hle : 2 ^ goodRotR w ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := Nat.mul_le_mul_right (3 ^ lzeros w) hle
  omega

/-- Every word of the class has at most `m` positive rotations that end in a one. -/
theorem goodRotR1_le (w : List Bool) (m n B : Nat) (hl : w.length = n + 1) (hz : lzeros w = B)
    (hpos : 3 ^ B < 2 ^ n) (hm : 2 ^ n < 2 ^ m * 3 ^ B) : goodRotR1 w ≤ m := by
  apply Classical.byContradiction
  intro hcon
  have hpos' : 3 ^ lzeros w < 2 ^ w.length := by
    rw [hl, hz, Nat.pow_succ]; omega
  have hup := goodRotR1_upper w (by omega) hpos'
  rw [hl, hz] at hup
  have hle : 2 ^ (m + 1) ≤ 2 ^ goodRotR1 w := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := Nat.mul_le_mul_right (3 ^ B) hle
  rw [Nat.pow_succ] at hup h1
  have e : 2 ^ m * 2 * 3 ^ B = 2 * (2 ^ m * 3 ^ B) := by ac_rfl
  rw [e] at h1
  omega

/-- The number of words with `A` ones and `B` zeros that are positive for the
    walk read backwards. -/
def GR (A B : Nat) : Nat := (wordsK (A + B) A).countP (fun w => decide (RSurv w))

/-- **Lower ballot bound for the walk read backwards.** -/
theorem rballot_lower (A B m : Nat) (hn : 0 < A + B) (hpos : 3 ^ B < 2 ^ (A + B))
    (hm1 : 1 ≤ m) (hm : 2 ^ (m - 1) * 3 ^ B < 2 ^ (A + B)) :
    m * choose (A + B) A ≤ (A + B) * GR A B := by
  unfold GR
  rw [← sum_rot RSurv (A + B) A, ← length_wordsK]
  apply lsum_ge
  intro w hw
  obtain ⟨hl, hj⟩ := (mem_wordsK (A + B) A w).mp hw
  have hz : lzeros w = B := by
    have := lzeros_add_lones w
    omega
  exact goodRotR_ge w m (by omega) (by rw [hl, hz]; exact hpos) hm1 (by rw [hl, hz]; exact hm)

/-- **Upper ballot bound for the walk read backwards.** -/
theorem rballot_upper (A B m : Nat) (hpos : 3 ^ B < 2 ^ (A + B))
    (hm : 2 ^ (A + B) < 2 ^ m * 3 ^ B) :
    (A + B + 1) * GR A B ≤ m * choose (A + B + 1) (A + 1) := by
  have happ : ∀ w, w.length = A + B → lones w = A → (RSurv (w ++ [true]) ↔ RSurv w) := by
    intro w hl hj
    have hz : lzeros w = B := by
      have := lzeros_add_lones w
      omega
    rw [rsurv_append_true]
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [hl, hz, Nat.pow_succ]
      omega
  unfold GR
  rw [← append_true_count RSurv (A + B) A happ, ← sum_rot1 RSurv (A + B) A, ← length_wordsK]
  apply lsum_le
  intro w hw
  obtain ⟨hl, hj⟩ := (mem_wordsK (A + B + 1) (A + 1) w).mp hw
  have hz : lzeros w = B := by
    have := lzeros_add_lones w
    omega
  exact goodRotR1_le w m (A + B) B hl hz hpos hm

/-- **Upper ballot bound for the walk read backwards**, in the usual form. -/
theorem rballot_upper' (A B m : Nat) (hpos : 3 ^ B < 2 ^ (A + B))
    (hm : 2 ^ (A + B) < 2 ^ m * 3 ^ B) : (A + 1) * GR A B ≤ m * choose (A + B) A := by
  have h := rballot_upper A B m hpos hm
  have hid := succ_mul_choose (A + B) A
  have a1 := Nat.mul_le_mul_left (A + 1) h
  have e1 : (A + 1) * ((A + B + 1) * GR A B) = (A + B + 1) * ((A + 1) * GR A B) := by ac_rfl
  have e2 : (A + 1) * (m * choose (A + B + 1) (A + 1)) =
      m * ((A + 1) * choose (A + B + 1) (A + 1)) := by ac_rfl
  rw [e1, e2, ← hid] at a1
  have e3 : m * ((A + B + 1) * choose (A + B) A) = (A + B + 1) * (m * choose (A + B) A) := by
    ac_rfl
  rw [e3] at a1
  exact Nat.le_of_mul_le_mul_left a1 (by omega)

/-! ## Small cases, evaluated by the kernel -/

example : G 3 2 = 1 := by decide
example : G 4 3 = 2 := by decide
example : G 5 4 = 3 := by decide
example : G 6 4 = 3 := by decide
example : choose 6 4 = 15 := by decide
example : 1 * choose 6 4 ≤ 6 * G 6 4 :=
  ballot_lower 6 4 1 (by decide) (by decide) (by decide) (by decide)
example : (4 + 1) * G 6 4 ≤ 1 * choose 6 4 := ballot_upper' 6 4 1 (by decide) (by decide)
example : GR 2 1 = 2 := by decide
example : GR 3 2 = 5 := by decide
example : GR 4 2 = 9 := by decide
example : 2 * choose 5 3 ≤ 5 * GR 3 2 :=
  rballot_lower 3 2 2 (by decide) (by decide) (by decide) (by decide)
example : (3 + 1) * GR 3 2 ≤ 2 * choose 5 3 := rballot_upper' 3 2 2 (by decide) (by decide)

end SurvivorBallot

#print axioms SurvivorBallot.Walk.good_count_lower
#print axioms SurvivorBallot.Walk.good1_count_upper
#print axioms SurvivorBallot.goodRot_lower
#print axioms SurvivorBallot.goodRot1_upper
#print axioms SurvivorBallot.goodRot_ge
#print axioms SurvivorBallot.goodRot1_le
#print axioms SurvivorBallot.ballot_lower
#print axioms SurvivorBallot.ballot_upper
#print axioms SurvivorBallot.ballot_upper'
#print axioms SurvivorBallot.ballot_bounds
#print axioms SurvivorBallot.m_unique
#print axioms SurvivorBallot.m_is_largest
#print axioms SurvivorBallot.m_note_form
#print axioms SurvivorBallot.goodRotR_lower
#print axioms SurvivorBallot.goodRotR1_upper
#print axioms SurvivorBallot.goodRotR_ge
#print axioms SurvivorBallot.goodRotR1_le
#print axioms SurvivorBallot.rballot_lower
#print axioms SurvivorBallot.rballot_upper
#print axioms SurvivorBallot.rballot_upper'
