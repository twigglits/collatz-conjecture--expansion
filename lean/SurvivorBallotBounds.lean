/-
  Two-sided ballot bounds for coefficient survivors: Theorem 1 of
  docs/SURVIVOR-BALLOT-BOUNDS.md, in integers; the same bounds for the
  walk read backwards (Theorem 5 of docs/SURVIVOR-DECAY-EVERY-LENGTH.md for
  the steps 1 and log2(3) - 1); the bounds for the completions of a
  survivor path that follow from them (Lemma 6 of that note); the zero
  law for two neighbouring states (Lemma 5 of
  docs/SURVIVOR-DECAY-EFFECTIVE.md); the number of survivors of every
  length up to the factor 30 (Corollary 4 of the first note, with a smaller
  constant); and the cut formula for the completions from a positive state
  and the zero law with an absolute constant (Lemmas 1 and 2 of
  docs/SURVIVOR-DECAY-UNIFORM.md).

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

  The walk read backwards is the survivor walk read from its end, with ones
  and zeros exchanged: a one raises the height by one and a zero lowers it
  by log2(3) - 1; a word is positive (`RSurv`) if every nonempty prefix, of
  length i with b zeros, has 3^b < 2^i. The weight is
  2^i * 3^(N - b), p/q = 2 and Q/P = 2^(A+B) / 3^B. With `GR A B` the
  number of positive words with A ones and B zeros, and m such that
  2^(m-1) * 3^B < 2^(A+B) < 2^m * 3^B,

      m * choose (A+B) A <= (A+B) * GR A B   and   (A+1) * GR A B <= m * choose (A+B) A

  (`rballot_lower`, `rballot_upper'`; for single words `goodRotR_lower`,
  `goodRotR1_upper`, `goodRotR_ge`, `goodRotR1_le`).

  A completion from the state (s, k) is a word c such that, when a path of
  length s with k ones is continued by c, the length s' and the number of
  ones k' reached after each letter of c satisfy 2^s' < 3^k' (`Comp`; the
  survivors are the completions from (0, 0), `comp_zero`). `NC s k n a` is
  the number of completions from (s, k) with n letters, a of them ones.
  Reading a completion backwards with the letters exchanged (`flipRev`)
  gives, for completions with a ones and z zeros that end in a state
  (s + a + z, k + a) with 2^(s+a+z) < 3^(k+a),

      GR z a <= NC s k (a + z) a                       (`GR_le_NC`)

  and, if 2^s <= 3^k and q is such that 3^(k+a) < 2^(s+a+z+q),

      NC s k (a + z) a <= GR (z + q) a                 (`NC_le_GR`).

  With the bounds for the walk read backwards these give
  `completions_lower` and `completions_upper`.

  The numbers NC satisfy the recursion by the first letter (`comp_cons`,
  `NC_succ_zero`, `NC_succ_succ`). From a state from which a zero is
  allowed, the completions are sorted by their number of leading ones
  (`leading_ones`), and the completions from the state reached by j ones are
  among the completions from the state itself (`NC_ones_le`). With the two
  bounds for completions and two estimates for binomial coefficients
  (`choose_up_pow`, `choose_ratio_pow`) the completions that begin with j
  ones are at most 3 (1 + j + q) (3 (1 + q))^q (2/3)^j times all
  completions (`tail_bound`), and summing over j gives the zero law
  (`zero_law`): if the state (S, k) has a + 1 ones and z zeros left with
  2 * 3^(a+1) < 2^(a+1+z), its class ends at a positive height below q, and
  (3 (1 + q))^q <= (3/2)^j0, then

      NC S (k + 1) (a + 1 + z) a <= (7 j0 + 6 q + 25) * NC S k (a + 1 + z) (a + 1).

  `GT s` is the number of survivors of length s, summed over the number of
  ones; it is the number of survivors among all words of length s
  (`allWords`, `mem_allWords`, `nodup_allWords`, `GT_eq`). Let K be the least
  K with 2^s < 3^K. The classes below K are empty (`G_eq_zero`). For the
  class K + i the integer m of the upper ballot bound is at most 3 i + 3
  (`m_le`), s is less than 8/5 of the number of ones (`five_lt_eight`) and
  the binomial coefficient is at most (3/5)^i C(s, K) (`choose_decay`), which
  gives `class_bound`; summing over i gives, for every s >= 1,

      C(s, K) <= s * GT s <= 30 * C(s, K)              (`survivor_count`).

  The cut of a word. For a word c and an index i <= |c|, `DescAt c i`
  says, in integers, that the path of c is above its state at i before i,
  and `SurvAt c i` that it is above it after i. For i <= |c| the first
  holds exactly when the first i letters, read backwards with the letters
  exchanged, are positive for the walk read backwards (`desc_take_iff`),
  and the second exactly when the other letters form a survivor
  (`surv_drop_iff`). Every word c has an index i <= |c| with both
  (`exists_cut`), and there are no i < j <= |c| with `SurvAt c i` and
  `DescAt c j` (`cut_unique`). The two properties are also defined for
  indices beyond |c|; they are not used there, and both can hold there. A
  word with both at i and 2^(s+i) < 3^(k+o), o the number of ones among
  its first i letters, is a completion from (s, k) (`comp_of_cut`), and a
  completion from a pair with 2^s < 3^k has such an index i <= |c|
  (`cut_of_comp`).
  The words of a class are counted by their first i letters and their
  other letters (`countP_split`). This gives the cut formula
  (`NC_eq_cutSum`): for 2^s < 3^k,

      NC s k n a = cutSum s k n a,

  where `cutSum s k n a` is the sum over i <= n and j <= a of
  `cutTerm s k n a i j`: the number of words with j ones of length i that
  are positive for the walk read backwards after `flipRev`, which is
  GR (i - j) j for j <= i (`desc_count`), if 2^(s+i) < 3^(k+j), and zero
  otherwise, times G (n - i) (a - j).

  In the descending words, one zero replaced by a one (in the words that
  `GR` counts, a one by a zero): if 2 * 3^(B+1) < 2^(A+1+B), then

      49 * GR (A + 1) B <= 456 * GR A (B + 1)          (`GR_shift`),

  from the two bounds for the walk read backwards and 2^19 < 3^12
  (`twelve_nineteen`). With the cut formula this gives the zero law with
  an absolute constant (`zero_law_uniform`): if the state (S, k) has
  a + 1 ones and z zeros left with 2 * 3^(a+1) < 2^(a+1+z), and its class
  ends at a positive height, then

      49 * NC S (k + 1) (a + 1 + z) a <= 456 * NC S k (a + 1 + z) (a + 1).

  The same as a proportion (`zero_probability_uniform`), for the state
  (s, k) before the zero step and S = s + 1: under the same two
  hypotheses some completion from (s, k) with a + z + 2 letters, a + 1 of
  them ones, begins with a zero, and the completions that begin with a
  zero number at least 49/505 of all of them. `NC_begin_zero` says that
  the completions from (s, k) that begin with a zero are as many as the
  completions from (s + 1, k) if 2^(s+1) < 3^k, and that there are none
  otherwise.

  Everything is kernel proved: no `sorry`, no native evaluation. The small
  numerical examples at the end are evaluated by the kernel (`decide`). The
  file uses core Lean only. Nothing here is a statement about Collatz
  trajectories. Corollaries 2 and 3 of the first note are not formalised.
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

instance decGood (W : Nat → Nat) (s g : Nat) : Decidable (Good W s g) := by
  unfold Good; exact Nat.decidableBallLT _ _

/-- `g` is good and the step before it is an up-step. -/
def Good1 (W : Nat → Nat) (up : Nat → Bool) (s g : Nat) : Prop :=
  Good W s g ∧ up (g + s - 1) = true

instance decGood1 (W : Nat → Nat) (up : Nat → Bool) (s g : Nat) : Decidable (Good1 W up s g) := by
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

instance decSurv (w : List Bool) : Decidable (Surv w) := by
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

instance decRSurv (w : List Bool) : Decidable (RSurv w) := by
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

/-! ## Completions of a survivor path, between two counts for the walk read backwards -/

/-- `c` is a completion from the state `(s, k)`: when a path of length `s`
    with `k` ones is continued by `c`, then after each letter of `c` the
    length `s'` and the number of ones `k'` reached satisfy `2^s' < 3^k'`. -/
def Comp (s k : Nat) (c : List Bool) : Prop :=
  ∀ i, i < c.length → 2 ^ (s + i + 1) < 3 ^ (k + lones (c.take (i + 1)))

instance decComp (s k : Nat) (c : List Bool) : Decidable (Comp s k c) := by
  unfold Comp; exact Nat.decidableBallLT _ _

/-- The number of completions from `(s, k)` with `n` letters, `a` of them ones. -/
def NC (s k n a : Nat) : Nat := (wordsK n a).countP (fun c => decide (Comp s k c))

/-- The survivors are the completions from the empty path. -/
theorem comp_zero (w : List Bool) : Comp 0 0 w ↔ Surv w := by
  simp [Comp, Surv]

/-- A word read backwards, with ones and zeros exchanged. -/
def flipRev (c : List Bool) : List Bool := c.reverse.map (fun b => !b)

theorem lones_reverse (l : List Bool) : lones l.reverse = lones l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.reverse_cons, lones_append, ih]
    simp only [lones]
    omega

theorem lzeros_reverse (l : List Bool) : lzeros l.reverse = lzeros l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.reverse_cons, lzeros_append, ih]
    simp only [lzeros]
    omega

theorem lzeros_map_not (l : List Bool) : lzeros (l.map (fun b => !b)) = lones l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, lzeros, lones, ih]
    cases x <;> simp

theorem lones_map_not (l : List Bool) : lones (l.map (fun b => !b)) = lzeros l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, lzeros, lones, ih]
    cases x <;> simp

theorem length_flipRev (c : List Bool) : (flipRev c).length = c.length := by
  simp [flipRev]

theorem flipRev_flipRev (c : List Bool) : flipRev (flipRev c) = c := by
  simp [flipRev, List.map_reverse, Function.comp_def]

theorem lones_flipRev (c : List Bool) : lones (flipRev c) = lzeros c := by
  unfold flipRev
  rw [lones_map_not, lzeros_reverse]

/-- The zeros among the first `j` letters of `flipRev c` are the ones among
    the last `j` letters of `c`. -/
theorem lzeros_take_flipRev (c : List Bool) (j : Nat) :
    lzeros ((flipRev c).take j) + lones (c.take (c.length - j)) = lones c := by
  unfold flipRev
  rw [← List.map_take, List.take_reverse, lzeros_map_not, lones_reverse]
  have h := congrArg lones (List.take_append_drop (c.length - j) c)
  rw [lones_append] at h
  omega

theorem flipRev_mem (n x y : Nat) (hxy : x + y = n) (c : List Bool) (h : c ∈ wordsK n x) :
    flipRev c ∈ wordsK n y := by
  obtain ⟨hl, hj⟩ := (mem_wordsK n x c).mp h
  refine (mem_wordsK n y (flipRev c)).mpr ⟨by rw [length_flipRev, hl], ?_⟩
  rw [lones_flipRev]
  have := lzeros_add_lones c
  omega

/-- Reading backwards with the letters exchanged maps the words with `x` ones
    and `y` zeros onto the words with `y` ones and `x` zeros. -/
theorem perm_flipRev (n x y : Nat) (hxy : x + y = n) :
    ((wordsK n x).map flipRev).Perm (wordsK n y) := by
  have hnd := nodup_wordsK n x
  have hnd' : ((wordsK n x).map flipRev).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_map]
    refine hnd.imp ?_
    intro a b hab heq
    apply hab
    calc a = flipRev (flipRev a) := (flipRev_flipRev a).symm
      _ = flipRev (flipRev b) := by rw [heq]
      _ = b := flipRev_flipRev b
  rw [List.perm_ext_iff_of_nodup hnd' (nodup_wordsK n y)]
  intro u
  constructor
  · intro hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    exact flipRev_mem n x y hxy c hc
  · intro hu
    exact List.mem_map.mpr ⟨flipRev u, flipRev_mem n y x (by omega) u hu, flipRev_flipRev u⟩

theorem choose_symm (x y : Nat) : choose (x + y) x = choose (x + y) y := by
  have h := (perm_flipRev (x + y) x y rfl).length_eq
  rw [List.length_map, length_wordsK, length_wordsK] at h
  exact h

theorem cancel_lt (X Y U V : Nat) (h : X * V < Y * U) (hUV : U ≤ V) : X < Y := by
  apply Nat.lt_of_not_le
  intro hYX
  have := Nat.mul_le_mul hYX hUV
  omega

/-- If the reversed word is positive for the walk read backwards and the end
    state is positive, then the word is a completion. -/
theorem comp_of_rsurv (s k a z : Nat) (c : List Bool) (hl : c.length = a + z) (ha : lones c = a)
    (hend : 2 ^ (s + (a + z)) < 3 ^ (k + a)) (h : RSurv (flipRev c)) : Comp s k c := by
  intro i hi
  have hb := lzeros_take_flipRev c (c.length - (i + 1))
  have e : c.length - (c.length - (i + 1)) = i + 1 := by omega
  rw [e, ha] at hb
  by_cases hj : c.length - (i + 1) = 0
  · rw [hj, List.take_zero] at hb
    simp only [lzeros] at hb
    have e1 : s + i + 1 = s + (a + z) := by omega
    have e2 : lones (c.take (i + 1)) = a := by omega
    rw [e1, e2]
    exact hend
  · have hr := h (c.length - (i + 1) - 1) (by rw [length_flipRev]; omega)
    have e3 : c.length - (i + 1) - 1 + 1 = c.length - (i + 1) := by omega
    rw [e3] at hr
    generalize lzeros ((flipRev c).take (c.length - (i + 1))) = D at hb hr
    generalize lones (c.take (i + 1)) = L at hb ⊢
    apply cancel_lt _ _ (3 ^ D) (2 ^ (c.length - (i + 1))) _ (Nat.le_of_lt hr)
    rw [← Nat.pow_add, ← Nat.pow_add]
    have e4 : s + i + 1 + (c.length - (i + 1)) = s + (a + z) := by omega
    have e5 : k + L + D = k + a := by omega
    rw [e4, e5]
    exact hend

theorem lzeros_replicate_true (q : Nat) : lzeros (List.replicate q true) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [List.replicate_succ]; simp [lzeros, ih]

/-- A completion from a state that is not below zero, read backwards behind
    `q` ones, is positive for the walk read backwards, if `q` exceeds the end
    height. -/
theorem rsurv_of_comp (s k a z q : Nat) (c : List Bool) (hl : c.length = a + z)
    (ha : lones c = a) (hstate : 2 ^ s ≤ 3 ^ k) (hq : 3 ^ (k + a) < 2 ^ (s + (a + z) + q))
    (h : Comp s k c) : RSurv (List.replicate q true ++ flipRev c) := by
  intro i hi
  rw [List.length_append, List.length_replicate, length_flipRev] at hi
  by_cases hiq : i + 1 ≤ q
  · rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact hiq),
      List.take_replicate, lzeros_replicate_true, Nat.pow_zero]
    exact Nat.one_lt_two_pow (by omega)
  · obtain ⟨j, hj⟩ : ∃ j, i + 1 = q + j := ⟨i + 1 - q, by omega⟩
    have et : (List.replicate q true ++ flipRev c).take (q + j) =
        List.replicate q true ++ (flipRev c).take j := by
      have := @List.take_length_add_append _ (List.replicate q true) (flipRev c) j
      rwa [List.length_replicate] at this
    rw [hj, et, lzeros_append, lzeros_replicate_true, Nat.zero_add]
    have hb := lzeros_take_flipRev c j
    rw [ha] at hb
    by_cases hjn : j = c.length
    · have e0 : c.length - j = 0 := by omega
      rw [e0, List.take_zero] at hb
      simp only [lones] at hb
      have eD : lzeros ((flipRev c).take j) = a := by omega
      rw [eD]
      apply cancel_lt _ _ (2 ^ s) (3 ^ k) _ hstate
      rw [← Nat.pow_add, ← Nat.pow_add]
      have e1 : a + k = k + a := by omega
      have e2 : q + j + s = s + (a + z) + q := by omega
      rw [e1, e2]
      exact hq
    · have hc := h (c.length - j - 1) (by omega)
      have e3 : c.length - j - 1 + 1 = c.length - j := by omega
      have e4 : s + (c.length - j - 1) + 1 = s + (c.length - j) := by omega
      rw [e4, e3] at hc
      generalize lzeros ((flipRev c).take j) = D at hb ⊢
      generalize lones (c.take (c.length - j)) = L at hb hc
      apply cancel_lt _ _ (2 ^ (s + (c.length - j))) (3 ^ (k + L)) _ (Nat.le_of_lt hc)
      rw [← Nat.pow_add, ← Nat.pow_add]
      have e5 : D + (k + L) = k + a := by omega
      have e6 : q + j + (s + (c.length - j)) = s + (a + z) + q := by omega
      rw [e5, e6]
      exact hq

/-- Putting `q` ones in front of the words with `A` ones is an injection into
    the words with `A + q` ones. -/
theorem countP_prepend (p : List Bool → Bool) (q n A : Nat) :
    (wordsK n A).countP (fun w => p (List.replicate q true ++ w)) ≤
      (wordsK (n + q) (A + q)).countP p := by
  induction q generalizing p with
  | zero => simp
  | succ q ih =>
    have h1 := ih (fun w => p (true :: w))
    have h2 : (wordsK (n + q) (A + q)).countP (fun w => p (true :: w)) ≤
        (wordsK (n + q + 1) (A + q + 1)).countP p := by
      simp only [wordsK, List.countP_append, List.countP_map]
      exact Nat.le_add_right _ _
    exact Nat.le_trans h1 h2

/-- Every word that is positive for the walk read backwards gives a
    completion, if the end state is positive. -/
theorem GR_le_NC (s k a z : Nat) (hend : 2 ^ (s + (a + z)) < 3 ^ (k + a)) :
    GR z a ≤ NC s k (a + z) a := by
  unfold GR NC
  have hp := perm_flipRev (a + z) a z rfl
  have hc := List.Perm.countP_eq (fun w => decide (RSurv w)) hp
  rw [List.countP_map] at hc
  have e : z + a = a + z := by omega
  rw [e, ← hc]
  apply List.countP_mono_left
  intro c hc' hr
  obtain ⟨hl, ha⟩ := (mem_wordsK (a + z) a c).mp hc'
  simp only [Function.comp, decide_eq_true_eq] at hr ⊢
  exact comp_of_rsurv s k a z c hl ha hend hr

/-- Every completion from a state that is not below zero gives a word that is
    positive for the walk read backwards, with `q` more ones. -/
theorem NC_le_GR (s k a z q : Nat) (hstate : 2 ^ s ≤ 3 ^ k)
    (hq : 3 ^ (k + a) < 2 ^ (s + (a + z) + q)) : NC s k (a + z) a ≤ GR (z + q) a := by
  unfold GR NC
  have hp := perm_flipRev (a + z) a z rfl
  have hc := List.Perm.countP_eq (fun w => decide (RSurv (List.replicate q true ++ w))) hp
  rw [List.countP_map] at hc
  have hpre := countP_prepend (fun w => decide (RSurv w)) q (a + z) z
  have e : z + q + a = a + z + q := by omega
  rw [e]
  refine Nat.le_trans ?_ hpre
  rw [← hc]
  apply List.countP_mono_left
  intro c hc' hcomp
  obtain ⟨hl, ha⟩ := (mem_wordsK (a + z) a c).mp hc'
  simp only [Function.comp, decide_eq_true_eq] at hcomp ⊢
  exact rsurv_of_comp s k a z q c hl ha hstate hq hcomp

/-- **The completions from a state, from below.** -/
theorem completions_lower (s k a z m : Nat) (hn : 0 < a + z)
    (hend : 2 ^ (s + (a + z)) < 3 ^ (k + a)) (hm1 : 1 ≤ m)
    (hm : 2 ^ (m - 1) * 3 ^ a < 2 ^ (a + z)) :
    m * choose (a + z) a ≤ (a + z) * NC s k (a + z) a := by
  have e : z + a = a + z := by omega
  have hpos : 3 ^ a < 2 ^ (z + a) := by
    rw [e]
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    calc 3 ^ a = 1 * 3 ^ a := (Nat.one_mul _).symm
      _ ≤ 2 ^ (m - 1) * 3 ^ a := Nat.mul_le_mul_right _ h1
      _ < 2 ^ (a + z) := hm
  have hb := rballot_lower z a m (by omega) hpos hm1 (by rw [e]; exact hm)
  have hg := GR_le_NC s k a z hend
  rw [e, ← choose_symm a z] at hb
  exact Nat.le_trans hb (Nat.mul_le_mul_left _ hg)

/-- **The completions from a state, from above.** -/
theorem completions_upper (s k a z q m : Nat) (hstate : 2 ^ s ≤ 3 ^ k)
    (hq : 3 ^ (k + a) < 2 ^ (s + (a + z) + q)) (hm : 2 ^ (a + z + q) < 2 ^ m * 3 ^ a) :
    (z + q + 1) * NC s k (a + z) a ≤ m * choose (a + z + q) a := by
  have e : z + q + a = a + z + q := by omega
  have hpos : 3 ^ a < 2 ^ (z + q + a) := by
    rw [e]
    apply cancel_lt _ _ (2 ^ s) (3 ^ k) _ hstate
    rw [← Nat.pow_add, ← Nat.pow_add]
    have e1 : a + k = k + a := by omega
    have e2 : a + z + q + s = s + (a + z) + q := by omega
    rw [e1, e2]
    exact hq
  have hb := rballot_upper' (z + q) a m hpos (by rw [e]; exact hm)
  have hg := NC_le_GR s k a z q hstate hq
  have hs : choose (z + q + a) (z + q) = choose (a + z + q) a := by
    rw [choose_symm (z + q) a, e]
  rw [hs] at hb
  exact Nat.le_trans (Nat.mul_le_mul_left _ hg) hb

/-! ## The zero law: two neighbouring states at the same time -/

/-- A completion, letter by letter. -/
theorem comp_cons (s k : Nat) (b : Bool) (t : List Bool) :
    Comp s k (b :: t) ↔
      2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧
        Comp (s + 1) (k + (if b then 1 else 0)) t := by
  unfold Comp
  constructor
  · intro h
    constructor
    · have h0 := h 0 (by simp)
      simpa [lones] using h0
    · intro i hi
      have h1 := h (i + 1) (by simp; omega)
      simp only [List.take_succ_cons, lones] at h1
      have e1 : s + (i + 1) + 1 = s + 1 + i + 1 := by omega
      have e2 : k + ((if b then 1 else 0) + lones (List.take (i + 1) t)) =
          k + (if b then 1 else 0) + lones (List.take (i + 1) t) := by omega
      rw [e1, e2] at h1
      exact h1
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa [lones] using h0
    | succ i =>
      have h' := h i (by simp at hi; omega)
      simp only [List.take_succ_cons, lones]
      have e1 : s + (i + 1) + 1 = s + 1 + i + 1 := by omega
      have e2 : k + ((if b then 1 else 0) + lones (List.take (i + 1) t)) =
          k + (if b then 1 else 0) + lones (List.take (i + 1) t) := by omega
      rw [e1, e2]
      exact h'

theorem countP_and (P : Prop) [Decidable P] (Q : List Bool → Prop) [DecidablePred Q]
    (L : List (List Bool)) :
    L.countP (fun c => decide (P ∧ Q c)) = if P then L.countP (fun c => decide (Q c)) else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h]

/-- The recursion for the numbers of completions, by the first letter. -/
theorem NC_succ_zero (s k n : Nat) :
    NC s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then NC (s + 1) k n 0 else 0 := by
  unfold NC
  simp only [wordsK, List.countP_map]
  have e : ((fun c => decide (Comp s k c)) ∘ fun t => false :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ k ∧ Comp (s + 1) k c) := by
    funext c
    simp [comp_cons]
  rw [e, countP_and]

theorem NC_succ_succ (s k n a : Nat) :
    NC s k (n + 1) (a + 1) =
      (if 2 ^ (s + 1) < 3 ^ (k + 1) then NC (s + 1) (k + 1) n a else 0) +
        (if 2 ^ (s + 1) < 3 ^ k then NC (s + 1) k n (a + 1) else 0) := by
  unfold NC
  simp only [wordsK, List.countP_append, List.countP_map]
  have e1 : ((fun c => decide (Comp s k c)) ∘ fun t => true :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ (k + 1) ∧ Comp (s + 1) (k + 1) c) := by
    funext c
    simp [comp_cons]
  have e0 : ((fun c => decide (Comp s k c)) ∘ fun t => false :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ k ∧ Comp (s + 1) k c) := by
    funext c
    simp [comp_cons]
  rw [e1, e0, countP_and, countP_and]

theorem NC_congr {s s' k k' n n' a a' : Nat} (hs : s = s') (hk : k = k') (hn : n = n')
    (ha : a = a') : NC s k n a = NC s' k' n' a' := by
  subst hs hk hn ha
  rfl

theorem pow_step (x y : Nat) (h : 2 ^ x < 3 ^ y) : 2 ^ (x + 1) < 3 ^ (y + 1) := by
  have p1 : 2 ^ (x + 1) = 2 ^ x * 2 := Nat.pow_succ 2 x
  have p2 : 3 ^ (y + 1) = 3 ^ y * 3 := Nat.pow_succ 3 y
  rw [p1, p2]
  omega

theorem pow_step_le (x y : Nat) (h : 2 ^ x ≤ 3 ^ y) : 2 ^ (x + 1) ≤ 3 ^ (y + 1) := by
  have p1 : 2 ^ (x + 1) = 2 ^ x * 2 := Nat.pow_succ 2 x
  have p2 : 3 ^ (y + 1) = 3 ^ y * 3 := Nat.pow_succ 3 y
  rw [p1, p2]
  omega

theorem pow_lt_three_succ (x y : Nat) (h : x < 3 ^ y) : x < 3 ^ (y + 1) := by
  have p2 : 3 ^ (y + 1) = 3 ^ y * 3 := Nat.pow_succ 3 y
  rw [p2]
  omega

theorem gsum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    gsum f n = gsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gsum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem gsum_shift (f : Nat → Nat) (n : Nat) :
    gsum f (n + 1) = f 0 + gsum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [gsum]
  | succ n ih =>
    have e : gsum f (n + 1 + 1) = gsum f (n + 1) + f (n + 1) := rfl
    rw [e, ih]
    simp only [gsum]
    omega

/-- **Completions by their number of leading ones.** From a state from which
    a zero is allowed, a completion with `a` ones and `z + 1` zeros consists
    of `i` ones, a zero, and a completion from the state reached, for exactly
    one `i` from `0` to `a`. -/
theorem leading_ones (a : Nat) : ∀ (z s k : Nat), 2 ^ (s + 1) < 3 ^ k →
    NC s k (a + z + 1) a =
      gsum (fun i => NC (s + i + 1) (k + i) (a - i + z) (a - i)) (a + 1) := by
  induction a with
  | zero =>
    intro z s k h
    have e : 0 + z + 1 = z + 1 := by omega
    rw [e, NC_succ_zero, if_pos h]
    simp [gsum]
  | succ a ih =>
    intro z s k h
    have h1 : 2 ^ (s + 1) < 3 ^ (k + 1) := pow_lt_three_succ _ _ h
    have h2 : 2 ^ (s + 1 + 1) < 3 ^ (k + 1) := pow_step _ _ h
    have e : a + 1 + z + 1 = (a + z + 1) + 1 := by omega
    rw [e, NC_succ_succ, if_pos h1, if_pos h, ih z (s + 1) (k + 1) h2,
      gsum_shift (fun i => NC (s + i + 1) (k + i) (a + 1 - i + z) (a + 1 - i)) (a + 1)]
    have e0 : NC (s + 0 + 1) (k + 0) (a + 1 - 0 + z) (a + 1 - 0) =
        NC (s + 1) k (a + z + 1) (a + 1) :=
      NC_congr (by omega) (by omega) (by omega) (by omega)
    have es : gsum (fun i => NC (s + 1 + i + 1) (k + 1 + i) (a - i + z) (a - i)) (a + 1) =
        gsum (fun i => NC (s + (i + 1) + 1) (k + (i + 1)) (a + 1 - (i + 1) + z) (a + 1 - (i + 1)))
          (a + 1) := by
      apply gsum_congr
      intro i _
      exact NC_congr (by omega) (by omega) (by omega) (by omega)
    rw [e0, es]
    omega

/-- The completions from the state reached by `j` ones are among the
    completions from the state itself, if a one is allowed from it. -/
theorem NC_ones_le (j : Nat) : ∀ (s k n a : Nat), 2 ^ (s + 1) < 3 ^ (k + 1) →
    NC (s + j) (k + j) n a ≤ NC s k (n + j) (a + j) := by
  induction j with
  | zero => intro s k n a _; exact Nat.le_refl _
  | succ j ih =>
    intro s k n a h
    have h2 : 2 ^ (s + 1 + 1) < 3 ^ (k + 1 + 1) := pow_step _ _ h
    have e1 : NC (s + (j + 1)) (k + (j + 1)) n a = NC (s + 1 + j) (k + 1 + j) n a :=
      NC_congr (by omega) (by omega) rfl rfl
    have h3 := ih (s + 1) (k + 1) n a h2
    have h4 : NC (s + 1) (k + 1) (n + j) (a + j) ≤ NC s k (n + j + 1) (a + j + 1) := by
      rw [NC_succ_succ, if_pos h]
      exact Nat.le_add_right _ _
    rw [e1]
    exact Nat.le_trans h3 h4

/-- `(b + 1) * C(b + 1 + z, z) = (b + 1 + z) * C(b + z, z)`. -/
theorem choose_down (b z : Nat) :
    (b + 1) * choose (b + 1 + z) z = (b + 1 + z) * choose (b + z) z := by
  have h := succ_mul_choose (b + z) b
  have s1 := choose_symm b z
  have s2 := choose_symm (b + 1) z
  have e : b + z + 1 = b + 1 + z := by omega
  rw [s1, e, s2] at h
  exact h.symm

/-- `C(N + q, Z + q) / C(N, Z) ≤ ((N + q) / (Z + 1))^q`. -/
theorem choose_up_pow (q : Nat) : ∀ (N Z : Nat),
    (Z + 1) ^ q * choose (N + q) (Z + q) ≤ (N + q) ^ q * choose N Z := by
  induction q with
  | zero => intro N Z; simp
  | succ q ih =>
    intro N Z
    have h := succ_mul_choose (N + q) (Z + q)
    have ih' := ih N Z
    have mono : (N + q) ^ q ≤ (N + q + 1) ^ q := Nat.pow_le_pow_left (by omega) q
    show (Z + 1) ^ (q + 1) * choose (N + q + 1) (Z + q + 1) ≤
      (N + q + 1) ^ (q + 1) * choose N Z
    calc (Z + 1) ^ (q + 1) * choose (N + q + 1) (Z + q + 1)
        = (Z + 1) ^ q * ((Z + 1) * choose (N + q + 1) (Z + q + 1)) := by
          rw [Nat.pow_succ]; ac_rfl
      _ ≤ (Z + 1) ^ q * ((Z + q + 1) * choose (N + q + 1) (Z + q + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = (Z + 1) ^ q * ((N + q + 1) * choose (N + q) (Z + q)) := by rw [h]
      _ = (N + q + 1) * ((Z + 1) ^ q * choose (N + q) (Z + q)) := by ac_rfl
      _ ≤ (N + q + 1) * ((N + q) ^ q * choose N Z) := Nat.mul_le_mul_left _ ih'
      _ ≤ (N + q + 1) * ((N + q + 1) ^ q * choose N Z) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mono)
      _ = (N + q + 1) ^ (q + 1) * choose N Z := by rw [Nat.pow_succ]; ac_rfl

/-- `C(b + z, z) / C(j + b + z, z) ≤ ((j + b) / (j + b + z))^j`. -/
theorem choose_ratio_pow (j : Nat) : ∀ (b z : Nat),
    (j + b + z) ^ j * choose (b + z) z ≤ (j + b) ^ j * choose (j + b + z) z := by
  induction j with
  | zero => intro b z; simp
  | succ j ih =>
    intro b z
    have h := ih (b + 1) z
    have d := choose_down b z
    have e1 : j + (b + 1) + z = j + 1 + b + z := by omega
    have e2 : j + (b + 1) = j + 1 + b := by omega
    rw [e1, e2] at h
    have key : (j + 1 + b + z) * (b + 1) ≤ (j + 1 + b) * (b + 1 + z) := by
      have k1 : z * (b + 1) ≤ z * (j + 1 + b) := Nat.mul_le_mul_left z (by omega)
      have k2 : (j + 1 + b + z) * (b + 1) = (j + 1 + b) * (b + 1) + z * (b + 1) :=
        Nat.add_mul _ _ _
      have k3 : (j + 1 + b) * (b + 1 + z) = (j + 1 + b) * (b + 1) + (j + 1 + b) * z :=
        Nat.mul_add _ _ _
      have k4 : (j + 1 + b) * z = z * (j + 1 + b) := Nat.mul_comm _ _
      omega
    apply Nat.le_of_mul_le_mul_left (c := b + 1 + z) _ (by omega)
    calc (b + 1 + z) * ((j + 1 + b + z) ^ (j + 1) * choose (b + z) z)
        = (j + 1 + b + z) ^ (j + 1) * ((b + 1 + z) * choose (b + z) z) := by ac_rfl
      _ = (j + 1 + b + z) ^ (j + 1) * ((b + 1) * choose (b + 1 + z) z) := by rw [d]
      _ = ((j + 1 + b + z) * (b + 1)) * ((j + 1 + b + z) ^ j * choose (b + 1 + z) z) := by
          rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((j + 1 + b + z) * (b + 1)) * ((j + 1 + b) ^ j * choose (j + 1 + b + z) z) :=
          Nat.mul_le_mul_left _ h
      _ ≤ ((j + 1 + b) * (b + 1 + z)) * ((j + 1 + b) ^ j * choose (j + 1 + b + z) z) :=
          Nat.mul_le_mul_right _ key
      _ = (b + 1 + z) * ((j + 1 + b) ^ (j + 1) * choose (j + 1 + b + z) z) := by
          rw [Nat.pow_succ]; ac_rfl

theorem eight_le_nine_pow (z : Nat) : 2 ^ (3 * z) ≤ 3 ^ (2 * z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have p1 := Nat.pow_add 2 (3 * z) 3
    have p2 := Nat.pow_add 3 (2 * z) 2
    have e1 : 3 * (z + 1) = 3 * z + 3 := by omega
    have e2 : 2 * (z + 1) = 2 * z + 2 := by omega
    rw [e1, e2, p1, p2]
    omega

/-- If `3^a < 2^(a + z)` then `a ≤ 2 z`. -/
theorem ones_le_twice_zeros (a z : Nat) (h : 3 ^ a < 2 ^ (a + z)) : a ≤ 2 * z := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 := eight_le_nine_pow z
  have h2 : 2 ^ (a - 2 * z) ≤ 3 ^ (a - 2 * z) := Nat.pow_le_pow_left (by omega) _
  have h3 := Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add, ← Nat.pow_add] at h3
  have e1 : 3 * z + (a - 2 * z) = a + z := by omega
  have e2 : 2 * z + (a - 2 * z) = a := by omega
  rw [e1, e2] at h3
  omega

theorem three_le_four_pow (j : Nat) : 3 ^ j ≤ 2 ^ j * 2 ^ j := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) j

theorem pow_steps_le (j : Nat) : ∀ (x y : Nat), 2 ^ x ≤ 3 ^ y → 2 ^ (x + j) ≤ 3 ^ (y + j) := by
  induction j with
  | zero => intro x y h; exact h
  | succ j ih =>
    intro x y h
    exact pow_step_le _ _ (ih x y h)

theorem tail_chain (Nj N0 C1 C2 C3 u v w m M c r X aj t3 t2 e : Nat)
    (h1 : u * Nj ≤ M * C1) (h2 : v * C1 ≤ r * C2) (h3 : w * C2 ≤ aj * C3)
    (h4 : m * C3 ≤ e * N0) (h5 : M ≤ c * m) (h6 : r ≤ X * v) (h7 : t3 * aj ≤ t2 * w)
    (h8 : e ≤ 3 * u) :
    (u * v * w * m) * (t3 * Nj) ≤ (u * v * w * m) * (3 * c * X * t2 * N0) :=
  calc (u * v * w * m) * (t3 * Nj) = (v * w * m * t3) * (u * Nj) := by ac_rfl
    _ ≤ (v * w * m * t3) * (M * C1) := Nat.mul_le_mul_left _ h1
    _ = (w * m * t3 * M) * (v * C1) := by ac_rfl
    _ ≤ (w * m * t3 * M) * (r * C2) := Nat.mul_le_mul_left _ h2
    _ = (m * t3 * M * r) * (w * C2) := by ac_rfl
    _ ≤ (m * t3 * M * r) * (aj * C3) := Nat.mul_le_mul_left _ h3
    _ = (t3 * M * r * aj) * (m * C3) := by ac_rfl
    _ ≤ (t3 * M * r * aj) * (e * N0) := Nat.mul_le_mul_left _ h4
    _ = (r * e * N0 * (t3 * aj)) * M := by ac_rfl
    _ ≤ (r * e * N0 * (t3 * aj)) * (c * m) := Nat.mul_le_mul_left _ h5
    _ = (e * N0 * (t3 * aj) * c * m) * r := by ac_rfl
    _ ≤ (e * N0 * (t3 * aj) * c * m) * (X * v) := Nat.mul_le_mul_left _ h6
    _ = (e * N0 * c * m * X * v) * (t3 * aj) := by ac_rfl
    _ ≤ (e * N0 * c * m * X * v) * (t2 * w) := Nat.mul_le_mul_left _ h7
    _ = (N0 * c * m * X * v * t2 * w) * e := by ac_rfl
    _ ≤ (N0 * c * m * X * v * t2 * w) * (3 * u) := Nat.mul_le_mul_left _ h8
    _ = (u * v * w * m) * (3 * c * X * t2 * N0) := by ac_rfl

/-- **The tail of the leading ones.** From a state `(S, k)` with `j + b` ones
    and `z` zeros left, whose height exceeds the end height by `theta` with
    `m - 1 < theta < m`, `m ≥ 1`, and with `q` above the end height: the
    completions that begin with `j` ones are at most
    `3 (1 + j + q) (3 (1 + q))^q (2/3)^j` times all completions. -/
theorem tail_bound (S k j b z q m : Nat) (hn : 0 < j + b + z)
    (hend : 2 ^ (S + (j + b + z)) < 3 ^ (k + (j + b)))
    (hq : 3 ^ (k + (j + b)) < 2 ^ (S + (j + b + z) + q))
    (hm1 : 1 ≤ m) (hlo : 2 ^ (m - 1) * 3 ^ (j + b) < 2 ^ (j + b + z))
    (hhi : 2 ^ (j + b + z) < 2 ^ m * 3 ^ (j + b)) :
    3 ^ j * NC (S + j) (k + j) (b + z) b ≤
      3 * (1 + j + q) * (3 * (1 + q)) ^ q * 2 ^ j * NC S k (j + b + z) (j + b) := by
  -- `3^a < 2^(a+z)`, hence `a ≤ 2z` and the state is not below zero
  have hpos : 3 ^ (j + b) < 2 ^ (j + b + z) := by
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    calc 3 ^ (j + b) = 1 * 3 ^ (j + b) := (Nat.one_mul _).symm
      _ ≤ 2 ^ (m - 1) * 3 ^ (j + b) := Nat.mul_le_mul_right _ h1
      _ < 2 ^ (j + b + z) := hlo
  have ha2 : j + b ≤ 2 * z := ones_le_twice_zeros (j + b) z hpos
  have hS : 2 ^ S < 3 ^ k := by
    apply cancel_lt _ _ (3 ^ (j + b)) (2 ^ (j + b + z)) _ (Nat.le_of_lt hpos)
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact hend
  -- the upper bound for the completions after `j` ones
  have hstate' : 2 ^ (S + j) ≤ 3 ^ (k + j) := pow_steps_le j S k (Nat.le_of_lt hS)
  have hq' : 3 ^ (k + j + b) < 2 ^ (S + j + (b + z) + q) := by
    have e1 : k + j + b = k + (j + b) := by omega
    have e2 : S + j + (b + z) + q = S + (j + b + z) + q := by omega
    rw [e1, e2]
    exact hq
  have hm' : 2 ^ (b + z + q) < 2 ^ (m + j + q) * 3 ^ b := by
    have t := three_le_four_pow j
    have a1 : 2 ^ (b + z) * 2 ^ j < 2 ^ m * 2 ^ j * 3 ^ b * 2 ^ j := by
      have e1 : 2 ^ (b + z) * 2 ^ j = 2 ^ (j + b + z) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have e2 : 2 ^ m * 3 ^ (j + b) = 2 ^ m * 3 ^ b * 3 ^ j := by
        rw [Nat.pow_add 3 j b]
        ac_rfl
      have e3 : 2 ^ m * 2 ^ j * 3 ^ b * 2 ^ j = 2 ^ m * 3 ^ b * (2 ^ j * 2 ^ j) := by ac_rfl
      rw [e1, e3]
      calc 2 ^ (j + b + z) < 2 ^ m * 3 ^ (j + b) := hhi
        _ = 2 ^ m * 3 ^ b * 3 ^ j := e2
        _ ≤ 2 ^ m * 3 ^ b * (2 ^ j * 2 ^ j) := Nat.mul_le_mul_left _ t
    have a2 : 2 ^ (b + z) < 2 ^ m * 2 ^ j * 3 ^ b := Nat.lt_of_mul_lt_mul_right a1
    have e4 : 2 ^ (b + z + q) = 2 ^ (b + z) * 2 ^ q := Nat.pow_add 2 (b + z) q
    have e5 : 2 ^ (m + j + q) * 3 ^ b = (2 ^ m * 2 ^ j * 3 ^ b) * 2 ^ q := by
      rw [Nat.pow_add 2 (m + j) q, Nat.pow_add 2 m j]
      ac_rfl
    rw [e4, e5]
    exact (Nat.mul_lt_mul_right (Nat.pow_pos (by omega))).mpr a2
  have U := completions_upper (S + j) (k + j) b z q (m + j + q) hstate' hq' hm'
  -- the lower bound for all completions
  have L := completions_lower S k (j + b) z m hn hend hm1 hlo
  -- binomial coefficients
  have A := choose_up_pow q (b + z) z
  have sA : choose (b + z + q) b = choose (b + z + q) (z + q) := by
    have s := choose_symm b (z + q)
    have e : b + (z + q) = b + z + q := by omega
    rw [e] at s
    exact s
  have B := choose_ratio_pow j b z
  have sB : choose (j + b + z) z = choose (j + b + z) (j + b) := (choose_symm (j + b) z).symm
  rw [sA] at U
  rw [sB] at B
  -- the elementary inequalities
  have h5 : m + j + q ≤ (1 + j + q) * m := by
    have k1 : (j + q) * 1 ≤ (j + q) * m := Nat.mul_le_mul_left _ hm1
    have k2 : (1 + j + q) * m = 1 * m + (j + q) * m := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have h6 : (b + z + q) ^ q ≤ (3 * (1 + q)) ^ q * (z + 1) ^ q := by
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have k1 : (1 + q) * (z + 1) = 1 * (z + 1) + q * (z + 1) := Nat.add_mul _ _ _
    have k2 : q * 1 ≤ q * (z + 1) := Nat.mul_le_mul_left _ (by omega)
    have k3 : 3 * (1 + q) * (z + 1) = 3 * ((1 + q) * (z + 1)) := Nat.mul_assoc _ _ _
    omega
  have h7 : 3 ^ j * (j + b) ^ j ≤ 2 ^ j * (j + b + z) ^ j := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    omega
  have h8 : j + b + z ≤ 3 * (z + q + 1) := by omega
  have chain := tail_chain (NC (S + j) (k + j) (b + z) b) (NC S k (j + b + z) (j + b))
    (choose (b + z + q) (z + q)) (choose (b + z) z) (choose (j + b + z) (j + b))
    (z + q + 1) ((z + 1) ^ q) ((j + b + z) ^ j) m (m + j + q) (1 + j + q) ((b + z + q) ^ q)
    ((3 * (1 + q)) ^ q) ((j + b) ^ j) (3 ^ j) (2 ^ j) (j + b + z) U A B L h5 h6 h7 h8
  have hP : 0 < (z + q + 1) * (z + 1) ^ q * (j + b + z) ^ j * m :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      (Nat.pow_pos hn)) hm1
  exact Nat.le_of_mul_le_mul_left chain hP

theorem two_three_ne (x y n : Nat) : 2 ^ x * 3 ^ (y + 1) ≠ 2 ^ n := by
  intro h
  by_cases hx : x ≤ n
  · obtain ⟨e, he⟩ : ∃ e, n = x + e := ⟨n - x, by omega⟩
    rw [he, Nat.pow_add 2 x e] at h
    have h' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ x) h
    have o := three_pow_odd (y + 1)
    cases e with
    | zero =>
      have p3 : 3 ^ (y + 1) = 3 ^ y * 3 := Nat.pow_succ 3 y
      have p : 0 < 3 ^ y := Nat.pow_pos (by decide)
      rw [p3] at h'
      omega
    | succ e =>
      rw [h', two_pow_even (e + 1) (by omega)] at o
      omega
  · have lt : 2 ^ n < 2 ^ x := Nat.pow_lt_pow_right (by decide) (by omega)
    have p : 1 ≤ 3 ^ (y + 1) := Nat.pow_pos (by decide)
    have h2 : 2 ^ x * 1 ≤ 2 ^ x * 3 ^ (y + 1) := Nat.mul_le_mul_left _ p
    omega

/-- For `3^(A+1) < 2^n` there is `m ≥ 1` with `2^(m-1) 3^(A+1) < 2^n < 2^m 3^(A+1)`. -/
theorem exists_m (A n : Nat) (hpos : 3 ^ (A + 1) < 2 ^ n) :
    ∃ m, 1 ≤ m ∧ 2 ^ (m - 1) * 3 ^ (A + 1) < 2 ^ n ∧ 2 ^ n < 2 ^ m * 3 ^ (A + 1) := by
  have hP : 2 ^ n < 2 ^ n * 3 ^ (A + 1) := by
    have p3 : 3 ^ (A + 1) = 3 ^ A * 3 := Nat.pow_succ 3 A
    have pA : 0 < 3 ^ A := Nat.pow_pos (by decide)
    have p2 : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have h1 : 2 ^ n * 1 < 2 ^ n * 3 ^ (A + 1) := (Nat.mul_lt_mul_left p2).mpr (by omega)
    omega
  obtain ⟨m, hm, hmin⟩ := exists_least (fun m => 2 ^ n < 2 ^ m * 3 ^ (A + 1)) n hP
  cases m with
  | zero =>
    exfalso
    have hm' : 2 ^ n < 2 ^ 0 * 3 ^ (A + 1) := hm
    have h0 : 2 ^ 0 * 3 ^ (A + 1) = 3 ^ (A + 1) := by simp
    rw [h0] at hm'
    omega
  | succ m =>
    have hm' : 2 ^ n < 2 ^ (m + 1) * 3 ^ (A + 1) := hm
    have hle : 2 ^ m * 3 ^ (A + 1) ≤ 2 ^ n := Nat.le_of_not_lt (hmin m (by omega))
    have hne := two_three_ne m A n
    refine ⟨m + 1, by omega, ?_, hm'⟩
    have e : m + 1 - 1 = m := by omega
    rw [e]
    omega

theorem gsum_le_const (f : Nat → Nat) (B n : Nat) (h : ∀ i, i < n → f i ≤ B) :
    gsum f n ≤ n * B := by
  induction n with
  | zero => simp [gsum]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [gsum, Nat.succ_mul]
    omega

theorem gsum_split (f : Nat → Nat) (p r : Nat) :
    gsum f (p + r) = gsum f p + gsum (fun i => f (p + i)) r := by
  induction r with
  | zero => simp [gsum]
  | succ r ih =>
    show gsum f (p + r + 1) = _
    simp only [gsum]
    rw [ih]
    omega

theorem geo_step (T G xm r rc rM R : Nat)
    (inv : T * G + 6 * rc + 6 * rM + 18 * r ≤ R)
    (hx : 3 * T * xm ≤ 6 * rc + 6 * rM + 6 * r) :
    3 * T * (G + xm) + 6 * (2 * rc) + 6 * (2 * rM + 2 * r) + 18 * (2 * r) ≤ 3 * R := by
  have e : 3 * T * (G + xm) = 3 * (T * G) + 3 * T * xm := by
    rw [Nat.mul_add, Nat.mul_assoc]
  omega

theorem geo_inv (x : Nat → Nat) (B c : Nat) : ∀ (M : Nat),
    (∀ i, i < M →
      3 ^ (i + 1) * x i ≤ 6 * (2 ^ i * B * c) + 6 * (2 ^ i * B * i) + 6 * (2 ^ i * B)) →
    3 ^ M * gsum x M + 6 * (2 ^ M * B * c) + 6 * (2 ^ M * B * M) + 18 * (2 ^ M * B) ≤
      3 ^ (M + 1) * ((2 * c + 6) * B) := by
  intro M
  induction M with
  | zero =>
    intro _
    have e : 3 ^ (0 + 1) * ((2 * c + 6) * B) = 6 * (B * c) + 18 * B := by
      have e1 : (2 * c + 6) * B = 2 * c * B + 6 * B := Nat.add_mul _ _ _
      have e2 : 2 * c * B = 2 * (B * c) := by ac_rfl
      rw [e1, e2]
      omega
    rw [e]
    simp [gsum]
  | succ M ih =>
    intro h
    have inv := ih (fun i hi => h i (by omega))
    have hx := h M (by omega)
    have p3 : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
    have p3' : 3 ^ (M + 1 + 1) * ((2 * c + 6) * B) = 3 * (3 ^ (M + 1) * ((2 * c + 6) * B)) := by
      rw [Nat.pow_succ 3 (M + 1)]
      ac_rfl
    have q1 : 2 ^ (M + 1) * B * c = 2 * (2 ^ M * B * c) := by
      rw [Nat.pow_succ]
      ac_rfl
    have q2 : 2 ^ (M + 1) * B * (M + 1) = 2 * (2 ^ M * B * M) + 2 * (2 ^ M * B) := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have a1 : 2 ^ M * 2 * B * M = 2 * (2 ^ M * B * M) := by ac_rfl
      have a2 : 2 ^ M * 2 * B = 2 * (2 ^ M * B) := by ac_rfl
      rw [a1, a2]
    have q3 : 2 ^ (M + 1) * B = 2 * (2 ^ M * B) := by
      rw [Nat.pow_succ]
      ac_rfl
    have g : gsum x (M + 1) = gsum x M + x M := rfl
    rw [p3] at hx
    have key := geo_step (3 ^ M) (gsum x M) (x M) (2 ^ M * B) (2 ^ M * B * c) (2 ^ M * B * M)
      (3 ^ (M + 1) * ((2 * c + 6) * B)) inv hx
    have p3e : 3 ^ (M + 1) * (gsum x M + x M) = 3 * 3 ^ M * (gsum x M + x M) := by rw [p3]
    rw [g, p3', q1, q2, q3, p3e]
    exact key

/-- A sum whose terms decay like `(c + i) (2/3)^i`. -/
theorem geo_sum (x : Nat → Nat) (B c M : Nat)
    (h : ∀ i, i < M →
      3 ^ (i + 1) * x i ≤ 6 * (2 ^ i * B * c) + 6 * (2 ^ i * B * i) + 6 * (2 ^ i * B)) :
    gsum x M ≤ (6 * c + 18) * B := by
  have inv := geo_inv x B c M h
  have h1 : 3 ^ M * gsum x M ≤ 3 ^ (M + 1) * ((2 * c + 6) * B) := by omega
  have e : 3 ^ (M + 1) * ((2 * c + 6) * B) = 3 ^ M * ((6 * c + 18) * B) := by
    have e1 : (6 * c + 18) * B = 3 * ((2 * c + 6) * B) := by
      rw [← Nat.mul_assoc]
      congr 1
      omega
    rw [e1, Nat.pow_succ]
    ac_rfl
  rw [e] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))

/-- **The zero law.** Take a state `(S, k)` with `a + 1` ones and `z` zeros
    left whose class ends at a positive height, below `q`, and whose own
    height exceeds the end height by more than one (`2 * 3^(a+1) < 2^(a+1+z)`).
    Let `j0` be such that `(3 (1 + q))^q ≤ (3/2)^j0`. Then the state with one
    more one, `(S, k + 1)`, has at most `7 j0 + 6 q + 25` times as many
    completions as `(S, k)`. -/
theorem zero_law (S k a z q j0 : Nat)
    (hend : 2 ^ (S + (a + 1 + z)) < 3 ^ (k + (a + 1)))
    (hq : 3 ^ (k + (a + 1)) < 2 ^ (S + (a + 1 + z) + q))
    (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z))
    (hj0 : (3 * (1 + q)) ^ q * 2 ^ j0 ≤ 3 ^ j0) :
    NC S (k + 1) (a + 1 + z) a ≤ (7 * j0 + 6 * q + 25) * NC S k (a + 1 + z) (a + 1) := by
  have hpos : 3 ^ (a + 1) < 2 ^ (a + 1 + z) := by omega
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_m a (a + 1 + z) hpos
  -- a zero is allowed from `(S, k)`
  have hS1 : 2 ^ (S + 1) < 3 ^ k := by
    apply cancel_lt _ _ (2 * 3 ^ (a + 1)) (2 ^ (a + 1 + z)) _ (Nat.le_of_lt hth)
    have e1 : 2 ^ (S + 1) * 2 ^ (a + 1 + z) = 2 * 2 ^ (S + (a + 1 + z)) := by
      have p1 : 2 ^ (S + 1) = 2 ^ S * 2 := Nat.pow_succ 2 S
      have p2 : 2 ^ (S + (a + 1 + z)) = 2 ^ S * 2 ^ (a + 1 + z) := Nat.pow_add 2 S (a + 1 + z)
      rw [p1, p2]
      ac_rfl
    have e2 : 3 ^ k * (2 * 3 ^ (a + 1)) = 2 * 3 ^ (k + (a + 1)) := by
      rw [Nat.pow_add 3 k (a + 1)]
      ac_rfl
    rw [e1, e2]
    omega
  have hS2 : 2 ^ (S + 1) < 3 ^ (k + 1) := pow_lt_three_succ _ _ hS1
  have id := leading_ones a z S (k + 1) hS2
  have e0 : NC S (k + 1) (a + 1 + z) a = NC S (k + 1) (a + z + 1) a :=
    NC_congr rfl rfl (by omega) rfl
  rw [e0, id]
  -- each term is at most the number of completions from `(S, k)`
  have triv : ∀ i, i < a + 1 →
      NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i) ≤ NC S k (a + 1 + z) (a + 1) := by
    intro i hi
    have h := NC_ones_le (i + 1) S k (a - i + z) (a - i) hS2
    have e1 : NC (S + (i + 1)) (k + (i + 1)) (a - i + z) (a - i) =
        NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i) := NC_congr (by omega) (by omega) rfl rfl
    have e2 : NC S k (a - i + z + (i + 1)) (a - i + (i + 1)) = NC S k (a + 1 + z) (a + 1) :=
      NC_congr rfl rfl (by omega) (by omega)
    rw [e1, e2] at h
    exact h
  -- and decays geometrically
  have tail : ∀ i, i < a + 1 →
      3 ^ (i + 1) * NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i) ≤
        3 * (1 + (i + 1) + q) * (3 * (1 + q)) ^ q * 2 ^ (i + 1) * NC S k (a + 1 + z) (a + 1) := by
    intro i hi
    have e : i + 1 + (a - i) = a + 1 := by omega
    have h := tail_bound S k (i + 1) (a - i) z q m (by omega)
      (by rw [e]; exact hend) (by rw [e]; exact hq) hm1 (by rw [e]; exact hlo)
      (by rw [e]; exact hhi)
    have e1 : NC (S + (i + 1)) (k + (i + 1)) (a - i + z) (a - i) =
        NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i) := NC_congr (by omega) (by omega) rfl rfl
    rw [e, e1] at h
    exact h
  by_cases hc : a + 1 ≤ j0
  · have h1 := gsum_le_const (fun i => NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i))
      (NC S k (a + 1 + z) (a + 1)) (a + 1) triv
    have h2 : (a + 1) * NC S k (a + 1 + z) (a + 1) ≤
        (7 * j0 + 6 * q + 25) * NC S k (a + 1 + z) (a + 1) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h1 h2
  · obtain ⟨M, hM⟩ : ∃ M, a + 1 = j0 + M := ⟨a + 1 - j0, by omega⟩
    have split : gsum (fun i => NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i)) (a + 1) =
        gsum (fun i => NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i)) j0 +
          gsum (fun i => NC (S + (j0 + i) + 1) (k + 1 + (j0 + i)) (a - (j0 + i) + z)
            (a - (j0 + i))) M := by
      rw [hM]
      exact gsum_split _ j0 M
    rw [split]
    have h1 := gsum_le_const (fun i => NC (S + i + 1) (k + 1 + i) (a - i + z) (a - i))
      (NC S k (a + 1 + z) (a + 1)) j0 (fun i hi => triv i (by omega))
    have h2 : gsum (fun i => NC (S + (j0 + i) + 1) (k + 1 + (j0 + i)) (a - (j0 + i) + z)
        (a - (j0 + i))) M ≤ (6 * (1 + q + j0) + 18) * NC S k (a + 1 + z) (a + 1) := by
      apply geo_sum
      intro i hi
      have t := tail (j0 + i) (by omega)
      generalize NC (S + (j0 + i) + 1) (k + 1 + (j0 + i)) (a - (j0 + i) + z) (a - (j0 + i)) = xi
        at t ⊢
      generalize NC S k (a + 1 + z) (a + 1) = N0 at t ⊢
      -- cancel `3^j0`
      have s1 : 3 ^ j0 * (3 ^ (i + 1) * xi) ≤ 3 ^ j0 * (3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0) := by
        have l : 3 ^ j0 * (3 ^ (i + 1) * xi) = 3 ^ (j0 + i + 1) * xi := by
          have p : 3 ^ (j0 + i + 1) = 3 ^ j0 * 3 ^ (i + 1) := Nat.pow_add 3 j0 (i + 1)
          rw [p]
          ac_rfl
        have r1 : 3 * (1 + (j0 + i + 1) + q) * (3 * (1 + q)) ^ q * 2 ^ (j0 + i + 1) * N0 =
            (3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0) * ((3 * (1 + q)) ^ q * 2 ^ j0) := by
          have p : 2 ^ (j0 + i + 1) = 2 ^ j0 * 2 ^ (i + 1) := Nat.pow_add 2 j0 (i + 1)
          have c : 1 + (j0 + i + 1) + q = 1 + q + j0 + i + 1 := by omega
          rw [p, c]
          ac_rfl
        have r2 : (3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0) * ((3 * (1 + q)) ^ q * 2 ^ j0) ≤
            (3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0) * 3 ^ j0 := Nat.mul_le_mul_left _ hj0
        rw [l, Nat.mul_comm (3 ^ j0) (3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0)]
        rw [r1] at t
        exact Nat.le_trans t r2
      have s2 := Nat.le_of_mul_le_mul_left s1 (Nat.pow_pos (by decide))
      -- rewrite the bound
      have f : 3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0 =
          6 * (2 ^ i * N0 * (1 + q + j0)) + 6 * (2 ^ i * N0 * i) + 6 * (2 ^ i * N0) := by
        have f1 : 3 * (1 + q + j0 + i + 1) * 2 ^ (i + 1) * N0 =
            3 * 2 * ((1 + q + j0 + i + 1) * (2 ^ i * N0)) := by
          rw [Nat.pow_succ]
          ac_rfl
        have f2 : (1 + q + j0 + i + 1) * (2 ^ i * N0) =
            (1 + q + j0) * (2 ^ i * N0) + i * (2 ^ i * N0) + 2 ^ i * N0 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have f3 : 2 ^ i * N0 * (1 + q + j0) = (1 + q + j0) * (2 ^ i * N0) := Nat.mul_comm _ _
        have f4 : 2 ^ i * N0 * i = i * (2 ^ i * N0) := Nat.mul_comm _ _
        rw [f1, f2, f3, f4]
        omega
      rw [f] at s2
      exact s2
    have h3 : j0 * NC S k (a + 1 + z) (a + 1) +
        (6 * (1 + q + j0) + 18) * NC S k (a + 1 + z) (a + 1) ≤
        (7 * j0 + 6 * q + 25) * NC S k (a + 1 + z) (a + 1) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## The number of survivors of a length -/

/-- All words of length `n`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (fun t => true :: t) ++ (allWords n).map (fun t => false :: t)

theorem mem_allWords (n : Nat) : ∀ (w : List Bool), w ∈ allWords n ↔ w.length = n := by
  induction n with
  | zero =>
    intro w
    simp only [allWords, List.mem_singleton]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    intro w
    simp only [allWords, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · simp [(ih t).mp ht]
      · simp [(ih t).mp ht]
    · intro h
      cases w with
      | nil => simp at h
      | cons b t =>
        have ht : t ∈ allWords n := (ih t).mpr (by simpa using h)
        cases b with
        | true => exact Or.inl ⟨t, ht, rfl⟩
        | false => exact Or.inr ⟨t, ht, rfl⟩

theorem nodup_allWords (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords]
    rw [List.nodup_append]
    refine ⟨nodup_map_cons true _ ih, nodup_map_cons false _ ih, ?_⟩
    intro a ha b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
    simp

/-- The number of coefficient survivors of length `s`, summed over the number of ones. -/
def GT (s : Nat) : Nat := gsum (fun j => G s j) (s + 1)

theorem gsum_add (f g : Nat → Nat) (n : Nat) :
    gsum (fun i => f i + g i) n = gsum f n + gsum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gsum, ih]; omega

theorem gsum_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    gsum (fun i => c * f i) n = c * gsum f n := by
  induction n with
  | zero => simp [gsum]
  | succ n ih => simp only [gsum, ih, Nat.mul_add]

theorem gsum_term_le (f : Nat → Nat) (n i : Nat) (h : i < n) : f i ≤ gsum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [gsum]
    by_cases hi : i < n
    · have := ih hi
      omega
    · have e : i = n := by omega
      rw [e]
      omega

theorem gsum_eq_zero (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) : gsum f n = 0 := by
  have h1 := gsum_le_const f 0 n (fun i hi => by rw [h i hi]; exact Nat.le_refl 0)
  simpa using h1

theorem wordsK_nil_of_lt : ∀ (n a : Nat), n < a → wordsK n a = []
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, a + 1, h => by
    simp only [wordsK]
    rw [wordsK_nil_of_lt n a (by omega), wordsK_nil_of_lt n (a + 1) (by omega)]
    rfl

/-- A count over all words of a length is the sum of the counts over its classes. -/
theorem countP_allWords (n : Nat) : ∀ (p : List Bool → Bool),
    (allWords n).countP p = gsum (fun j => (wordsK n j).countP p) (n + 1) := by
  induction n with
  | zero => intro p; simp [allWords, wordsK, gsum]
  | succ n ih =>
    intro p
    simp only [allWords, List.countP_append, List.countP_map]
    rw [ih (p ∘ fun t => true :: t), ih (p ∘ fun t => false :: t),
      gsum_shift (fun j => (wordsK (n + 1) j).countP p) (n + 1)]
    have e0 : (wordsK (n + 1) 0).countP p = (wordsK n 0).countP (p ∘ fun t => false :: t) := by
      simp only [wordsK, List.countP_map]
    have es : gsum (fun i => (wordsK (n + 1) (i + 1)).countP p) (n + 1) =
        gsum (fun i => (wordsK n i).countP (p ∘ fun t => true :: t) +
          (wordsK n (i + 1)).countP (p ∘ fun t => false :: t)) (n + 1) := by
      apply gsum_congr
      intro i _
      simp only [wordsK, List.countP_append, List.countP_map]
    rw [e0, es, gsum_add]
    have fs := gsum_shift (fun j => (wordsK n j).countP (p ∘ fun t => false :: t)) (n + 1)
    have fl : gsum (fun j => (wordsK n j).countP (p ∘ fun t => false :: t)) (n + 1 + 1) =
        gsum (fun j => (wordsK n j).countP (p ∘ fun t => false :: t)) (n + 1) +
          (wordsK n (n + 1)).countP (p ∘ fun t => false :: t) := rfl
    rw [wordsK_nil_of_lt n (n + 1) (by omega)] at fl
    simp only [List.countP_nil, Nat.add_zero] at fl
    omega

/-- `GT s` is the number of words of length `s` that are coefficient survivors. -/
theorem GT_eq (s : Nat) : GT s = (allWords s).countP (fun w => decide (Surv w)) := by
  unfold GT G
  rw [countP_allWords]

/-- A class that is not positive has no survivor. -/
theorem G_eq_zero (s j : Nat) (hs : 0 < s) (h : ¬ 2 ^ s < 3 ^ j) : G s j = 0 := by
  unfold G
  rw [List.countP_eq_zero]
  intro w hw hd
  obtain ⟨hl, hj⟩ := (mem_wordsK s j w).mp hw
  have hsurv : Surv w := of_decide_eq_true hd
  have h1 := hsurv (s - 1) (by omega)
  have e : s - 1 + 1 = s := by omega
  rw [e, List.take_of_length_le (by omega), hj] at h1
  exact h h1

/-- `2^s < 3^j` implies `5 s < 8 j`, because `3^5 < 2^8`. -/
theorem five_lt_eight (s j : Nat) (h : 2 ^ s < 3 ^ j) : 5 * s < 8 * j := by
  have h1 : (2 ^ s) ^ 5 < (3 ^ j) ^ 5 := Nat.pow_lt_pow_left h (by decide)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
  have h2 : 3 ^ (j * 5) ≤ 2 ^ (j * 8) := by
    have e1 : 3 ^ (j * 5) = (3 ^ 5) ^ j := by rw [Nat.mul_comm, Nat.pow_mul]
    have e2 : 2 ^ (j * 8) = (2 ^ 8) ^ j := by rw [Nat.mul_comm, Nat.pow_mul]
    rw [e1, e2]
    exact Nat.pow_le_pow_left (by decide) j
  have h3 : 2 ^ (s * 5) < 2 ^ (j * 8) := Nat.lt_of_lt_of_le h1 h2
  have h4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
  omega

theorem three_halves_mono (y d : Nat) : 3 ^ y * 2 ^ (y + d) ≤ 3 ^ (y + d) * 2 ^ y := by
  rw [Nat.pow_add 2 y d, Nat.pow_add 3 y d]
  have h : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
  calc 3 ^ y * (2 ^ y * 2 ^ d) = (3 ^ y * 2 ^ y) * 2 ^ d := by ac_rfl
    _ ≤ (3 ^ y * 2 ^ y) * 3 ^ d := Nat.mul_le_mul_left _ h
    _ = 3 ^ y * 3 ^ d * 2 ^ y := by ac_rfl

/-- The integer `m` of the class `K + i`, where `K` is the lowest positive
    class, is at most `3 i + 3`. -/
theorem m_le (s K i m : Nat) (hK : 3 ^ K ≤ 3 * 2 ^ s)
    (hm : 3 ^ (m - 1) * 2 ^ s ≤ 3 ^ (K + i) * 2 ^ (m - 1)) : m ≤ 3 * i + 3 := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨d, hd⟩ : ∃ d, m - 1 = 3 * (i + 1) + d := ⟨m - 1 - 3 * (i + 1), by omega⟩
  rw [hd] at hm
  have p2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have s1 : 3 ^ (3 * (i + 1) + d) * 2 ^ s ≤ (3 ^ (i + 1) * 2 ^ (3 * (i + 1) + d)) * 2 ^ s := by
    calc 3 ^ (3 * (i + 1) + d) * 2 ^ s ≤ 3 ^ (K + i) * 2 ^ (3 * (i + 1) + d) := hm
      _ = (3 ^ i * 2 ^ (3 * (i + 1) + d)) * 3 ^ K := by rw [Nat.pow_add 3 K i]; ac_rfl
      _ ≤ (3 ^ i * 2 ^ (3 * (i + 1) + d)) * (3 * 2 ^ s) := Nat.mul_le_mul_left _ hK
      _ = (3 ^ (i + 1) * 2 ^ (3 * (i + 1) + d)) * 2 ^ s := by rw [Nat.pow_succ 3 i]; ac_rfl
  have s2 := Nat.le_of_mul_le_mul_right s1 p2
  have mono := three_halves_mono (3 * (i + 1)) d
  have s3 : 3 ^ (3 * (i + 1)) * 2 ^ (3 * (i + 1) + d) ≤
      (3 ^ (i + 1) * 2 ^ (3 * (i + 1))) * 2 ^ (3 * (i + 1) + d) := by
    calc 3 ^ (3 * (i + 1)) * 2 ^ (3 * (i + 1) + d)
        ≤ 3 ^ (3 * (i + 1) + d) * 2 ^ (3 * (i + 1)) := mono
      _ ≤ (3 ^ (i + 1) * 2 ^ (3 * (i + 1) + d)) * 2 ^ (3 * (i + 1)) := Nat.mul_le_mul_right _ s2
      _ = (3 ^ (i + 1) * 2 ^ (3 * (i + 1))) * 2 ^ (3 * (i + 1) + d) := by ac_rfl
  have s4 := Nat.le_of_mul_le_mul_right s3 (Nat.pow_pos (by decide))
  have e27 : 3 ^ (3 * (i + 1)) = 27 ^ (i + 1) := Nat.pow_mul 3 3 (i + 1)
  have e8 : 2 ^ (3 * (i + 1)) = 8 ^ (i + 1) := Nat.pow_mul 2 3 (i + 1)
  rw [e27, e8, ← Nat.mul_pow] at s4
  have lt : (3 * 8) ^ (i + 1) < 27 ^ (i + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

/-- The lowest positive class. -/
theorem exists_kmin (s : Nat) (hs : 0 < s) :
    ∃ K, 2 ^ s < 3 ^ K ∧ (∀ k, k < K → ¬ 2 ^ s < 3 ^ k) ∧ K ≤ s ∧ 3 ^ K ≤ 3 * 2 ^ s := by
  have hss : 2 ^ s < 3 ^ s := Nat.pow_lt_pow_left (by decide) (by omega)
  obtain ⟨K, hK, hmin⟩ := exists_least (fun k => 2 ^ s < 3 ^ k) s hss
  have hK' : 2 ^ s < 3 ^ K := hK
  have Ks : K ≤ s := by
    apply Nat.le_of_not_lt
    intro hlt
    exact hmin s hlt hss
  refine ⟨K, hK', hmin, Ks, ?_⟩
  cases K with
  | zero =>
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  | succ K' =>
    have hprev : ¬ 2 ^ s < 3 ^ K' := hmin K' (by omega)
    have p3 : 3 ^ (K' + 1) = 3 ^ K' * 3 := Nat.pow_succ 3 K'
    omega

theorem choose_eq_zero_of_lt : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    show choose n k + choose n (k + 1) = 0
    rw [choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

/-- `(j + 1) * C(s, j + 1) = (s - j) * C(s, j)`, with `s = j + 1 + d`. -/
theorem choose_succ_mul (j d : Nat) :
    (j + 1) * choose (j + 1 + d) (j + 1) = (d + 1) * choose (j + 1 + d) j := by
  have s1 := choose_symm (j + 1) d
  have s2 := choose_symm j (d + 1)
  have e : j + (d + 1) = j + 1 + d := by omega
  rw [e] at s2
  have c1 := choose_down j d
  have c2 := succ_mul_choose (j + d) d
  have e2 : j + d + 1 = j + 1 + d := by omega
  rw [e2] at c2
  rw [s1, s2, c1, c2]

/-- Above the lowest positive class the binomial coefficients decrease by
    the factor `3/5` at least. -/
theorem choose_step (s j : Nat) (h : 5 * s < 8 * j) : 5 * choose s (j + 1) ≤ 3 * choose s j := by
  by_cases hj : j < s
  · obtain ⟨d, hd⟩ : ∃ d, s = j + 1 + d := ⟨s - j - 1, by omega⟩
    have k : 5 * (d + 1) ≤ 3 * (j + 1) := by omega
    rw [hd]
    have id := choose_succ_mul j d
    apply Nat.le_of_mul_le_mul_left (c := j + 1) _ (by omega)
    calc (j + 1) * (5 * choose (j + 1 + d) (j + 1))
        = 5 * ((j + 1) * choose (j + 1 + d) (j + 1)) := by ac_rfl
      _ = 5 * ((d + 1) * choose (j + 1 + d) j) := by rw [id]
      _ = (5 * (d + 1)) * choose (j + 1 + d) j := by ac_rfl
      _ ≤ (3 * (j + 1)) * choose (j + 1 + d) j := Nat.mul_le_mul_right _ k
      _ = (j + 1) * (3 * choose (j + 1 + d) j) := by ac_rfl
  · rw [choose_eq_zero_of_lt s (j + 1) (by omega)]
    omega

theorem choose_decay (s K : Nat) (h : 5 * s < 8 * K) :
    ∀ i, 5 ^ i * choose s (K + i) ≤ 3 ^ i * choose s K := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have st := choose_step s (K + i) (by omega)
    show 5 ^ (i + 1) * choose s (K + i + 1) ≤ 3 ^ (i + 1) * choose s K
    calc 5 ^ (i + 1) * choose s (K + i + 1) = 5 ^ i * (5 * choose s (K + i + 1)) := by
          rw [Nat.pow_succ 5 i]; ac_rfl
      _ ≤ 5 ^ i * (3 * choose s (K + i)) := Nat.mul_le_mul_left _ st
      _ = 3 * (5 ^ i * choose s (K + i)) := by ac_rfl
      _ ≤ 3 * (3 ^ i * choose s K) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (i + 1) * choose s K := by rw [Nat.pow_succ 3 i]; ac_rfl

/-- The class `K + i` above the lowest positive class `K`. -/
theorem class_bound (s K i : Nat) (hK : 2 ^ s < 3 ^ K) (hK3 : 3 ^ K ≤ 3 * 2 ^ s)
    (hi : K + i ≤ s) :
    5 ^ i * (5 * s * G s (K + i)) ≤ 24 * (3 ^ i * choose s K * i) + 24 * (3 ^ i * choose s K) := by
  have hpos : 2 ^ s < 3 ^ (K + i) :=
    Nat.lt_of_lt_of_le hK (Nat.pow_le_pow_right (by decide) (by omega))
  have hend : 3 ^ (K + i) * 2 ^ (K + i + 1) < 3 ^ (K + i + 1) * 2 ^ s := by
    have h1 : 2 ^ (K + i + 1) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have p : 0 < 3 ^ (K + i) * 2 ^ s :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have a1 : 3 ^ (K + i) * 2 ^ (K + i + 1) ≤ 3 ^ (K + i) * 2 ^ (s + 1) := Nat.mul_le_mul_left _ h1
    have e1 : 3 ^ (K + i) * 2 ^ (s + 1) = 2 * (3 ^ (K + i) * 2 ^ s) := by
      rw [Nat.pow_succ 2 s]; ac_rfl
    have e2 : 3 ^ (K + i + 1) * 2 ^ s = 3 * (3 ^ (K + i) * 2 ^ s) := by
      rw [Nat.pow_succ 3 (K + i)]; ac_rfl
    omega
  obtain ⟨m, hm, hmin⟩ :=
    exists_least (fun m => 3 ^ (K + i) * 2 ^ m < 3 ^ m * 2 ^ s) (K + i + 1) hend
  have hm' : 3 ^ (K + i) * 2 ^ m < 3 ^ m * 2 ^ s := hm
  have up := ballot_upper' s (K + i) m hpos hm'
  have mle : m ≤ 3 * i + 3 := by
    cases m with
    | zero => omega
    | succ m' =>
      have hle : 3 ^ m' * 2 ^ s ≤ 3 ^ (K + i) * 2 ^ m' := Nat.le_of_not_lt (hmin m' (by omega))
      exact m_le s K i (m' + 1) hK3 hle
  have f58 := five_lt_eight s (K + i) hpos
  have dec := choose_decay s K (five_lt_eight s K hK) i
  -- 5 s G ≤ 8 (j + 1) G ≤ 8 m C(s, j) ≤ 24 (i + 1) C(s, j)
  have a1 : 5 * s * G s (K + i) ≤ 8 * (K + i + 1) * G s (K + i) := Nat.mul_le_mul_right _ (by omega)
  have a2 : 8 * (K + i + 1) * G s (K + i) = 8 * ((K + i + 1) * G s (K + i)) := Nat.mul_assoc _ _ _
  have a3 : 8 * ((K + i + 1) * G s (K + i)) ≤ 8 * (m * choose s (K + i)) := Nat.mul_le_mul_left _ up
  have a4 : m * choose s (K + i) ≤ (3 * i + 3) * choose s (K + i) := Nat.mul_le_mul_right _ mle
  have a5 : (3 * i + 3) * choose s (K + i) = 3 * ((i + 1) * choose s (K + i)) := by
    have e : 3 * i + 3 = 3 * (i + 1) := by omega
    rw [e, Nat.mul_assoc]
  have b : 5 * s * G s (K + i) ≤ 24 * ((i + 1) * choose s (K + i)) := by omega
  have e2 : (i + 1) * (3 ^ i * choose s K) = 3 ^ i * choose s K * i + 3 ^ i * choose s K := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i]
  calc 5 ^ i * (5 * s * G s (K + i)) ≤ 5 ^ i * (24 * ((i + 1) * choose s (K + i))) :=
        Nat.mul_le_mul_left _ b
    _ = (24 * (i + 1)) * (5 ^ i * choose s (K + i)) := by ac_rfl
    _ ≤ (24 * (i + 1)) * (3 ^ i * choose s K) := Nat.mul_le_mul_left _ dec
    _ = 24 * ((i + 1) * (3 ^ i * choose s K)) := Nat.mul_assoc _ _ _
    _ = 24 * (3 ^ i * choose s K * i) + 24 * (3 ^ i * choose s K) := by rw [e2, Nat.mul_add]

theorem geo35_inv (x : Nat → Nat) (B : Nat) : ∀ (M : Nat),
    (∀ i, i < M → 5 ^ i * x i ≤ 24 * (3 ^ i * B * i) + 24 * (3 ^ i * B)) →
    4 * (5 ^ M * gsum x M) + 240 * (3 ^ M * B * M) + 600 * (3 ^ M * B) ≤ 600 * (5 ^ M * B) := by
  intro M
  induction M with
  | zero => intro _; simp [gsum]
  | succ M ih =>
    intro h
    have inv := ih (fun i hi => h i (by omega))
    have hx := h M (by omega)
    have g : gsum x (M + 1) = gsum x M + x M := rfl
    have p1 : 5 ^ (M + 1) * (gsum x M + x M) = 5 * (5 ^ M * gsum x M) + 5 * (5 ^ M * x M) := by
      rw [Nat.pow_succ 5 M, Nat.mul_add]
      have a1 : 5 ^ M * 5 * gsum x M = 5 * (5 ^ M * gsum x M) := by ac_rfl
      have a2 : 5 ^ M * 5 * x M = 5 * (5 ^ M * x M) := by ac_rfl
      rw [a1, a2]
    have p2 : 3 ^ (M + 1) * B * (M + 1) = 3 * (3 ^ M * B * M) + 3 * (3 ^ M * B) := by
      rw [Nat.pow_succ 3 M, Nat.mul_add, Nat.mul_one]
      have a1 : 3 ^ M * 3 * B * M = 3 * (3 ^ M * B * M) := by ac_rfl
      have a2 : 3 ^ M * 3 * B = 3 * (3 ^ M * B) := by ac_rfl
      rw [a1, a2]
    have p3 : 3 ^ (M + 1) * B = 3 * (3 ^ M * B) := by rw [Nat.pow_succ 3 M]; ac_rfl
    have p4 : 5 ^ (M + 1) * B = 5 * (5 ^ M * B) := by rw [Nat.pow_succ 5 M]; ac_rfl
    rw [g, p1, p2, p3, p4]
    omega

/-- A sum whose terms decay like `(i + 1) (3/5)^i`. -/
theorem geo35 (x : Nat → Nat) (B M : Nat)
    (h : ∀ i, i < M → 5 ^ i * x i ≤ 24 * (3 ^ i * B * i) + 24 * (3 ^ i * B)) :
    gsum x M ≤ 150 * B := by
  have inv := geo35_inv x B M h
  have h1 : 4 * (5 ^ M * gsum x M) ≤ 600 * (5 ^ M * B) := by omega
  have e1 : 4 * (5 ^ M * gsum x M) = 5 ^ M * (4 * gsum x M) := by ac_rfl
  have e2 : 600 * (5 ^ M * B) = 5 ^ M * (600 * B) := by ac_rfl
  rw [e1, e2] at h1
  have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  omega

/-- **The number of survivors of a length.** Let `K` be the lowest positive
    class of the length `s ≥ 1`, that is the least `K` with `2^s < 3^K`. Then
    `C(s, K) ≤ s * #G_s ≤ 30 * C(s, K)`. -/
theorem survivor_count (s : Nat) (hs : 0 < s) :
    ∃ K, 2 ^ s < 3 ^ K ∧ (∀ k, k < K → ¬ 2 ^ s < 3 ^ k) ∧
      choose s K ≤ s * GT s ∧ s * GT s ≤ 30 * choose s K := by
  obtain ⟨K, hK, hmin, Ks, hK3⟩ := exists_kmin s hs
  refine ⟨K, hK, hmin, ?_, ?_⟩
  · have lb := ballot_lower s K 1 hs hK (by omega) (by simpa using hK)
    have t := gsum_term_le (fun j => G s j) (s + 1) K (by omega)
    have h2 : s * G s K ≤ s * GT s := Nat.mul_le_mul_left _ t
    omega
  · obtain ⟨M, hM⟩ : ∃ M, s + 1 = K + M := ⟨s + 1 - K, by omega⟩
    have split : GT s = gsum (fun j => G s j) K + gsum (fun i => G s (K + i)) M := by
      unfold GT
      rw [hM]
      exact gsum_split _ K M
    have low : gsum (fun j => G s j) K = 0 :=
      gsum_eq_zero _ K (fun j hj => G_eq_zero s j hs (hmin j hj))
    have geo := geo35 (fun i => 5 * s * G s (K + i)) (choose s K) M
      (fun i hi => class_bound s K i hK hK3 (by omega))
    rw [gsum_mul] at geo
    rw [split, low, Nat.zero_add]
    have e : 5 * s * gsum (fun i => G s (K + i)) M = 5 * (s * gsum (fun i => G s (K + i)) M) :=
      Nat.mul_assoc _ _ _
    omega

/-! ## The cut of a word at its minimum -/

theorem lones_take_add (c : List Bool) (i m : Nat) :
    lones (c.take (i + m)) = lones (c.take i) + lones ((c.drop i).take m) := by
  rw [List.take_add, lones_append]

theorem lones_take_take (c : List Bool) (l i : Nat) (h : l ≤ i) :
    lones ((c.take i).take l) = lones (c.take l) := by
  rw [List.take_take, Nat.min_eq_left h]

/-- Before the index `i` the path of `c` is above its state at `i`: for `l < i`,
    with `o` ones among the first `l` letters and `o'` among the first `i`,
    `3^o' < 3^o * 2^(i - l)`. -/
def DescAt (c : List Bool) (i : Nat) : Prop :=
  ∀ l, l < i → 3 ^ lones (c.take i) < 3 ^ lones (c.take l) * 2 ^ (i - l)

/-- After the index `i` the path of `c` is above its state at `i`. -/
def SurvAt (c : List Bool) (i : Nat) : Prop :=
  ∀ l, i < l → l ≤ c.length → 2 ^ (l - i) * 3 ^ lones (c.take i) < 3 ^ lones (c.take l)

/-- The first `i` letters of `c`, read backwards with the letters exchanged,
    are positive for the walk read backwards exactly when the path of `c`
    is above its state at `i` before `i`. -/
theorem desc_take_iff (c : List Bool) (i : Nat) (hi : i ≤ c.length) :
    RSurv (flipRev (c.take i)) ↔ DescAt c i := by
  have hlen : (c.take i).length = i := by rw [List.length_take]; omega
  have key : ∀ x, x < i →
      lzeros ((flipRev (c.take i)).take (x + 1)) + lones (c.take (i - (x + 1))) =
        lones (c.take i) := by
    intro x hx
    have hb := lzeros_take_flipRev (c.take i) (x + 1)
    rw [hlen, lones_take_take c (i - (x + 1)) i (by omega)] at hb
    exact hb
  constructor
  · intro hr l hl
    obtain ⟨x, hx⟩ : ∃ x, i = l + (x + 1) := ⟨i - l - 1, by omega⟩
    have h := hr x (by rw [length_flipRev, hlen]; omega)
    have hk := key x (by omega)
    have e1 : i - (x + 1) = l := by omega
    have e2 : i - l = x + 1 := by omega
    rw [e1] at hk
    rw [← hk, e2, Nat.pow_add]
    have p : 0 < 3 ^ lones (c.take l) := Nat.pow_pos (by decide)
    have := Nat.mul_lt_mul_of_pos_right h p
    rw [Nat.mul_comm (2 ^ (x + 1))] at this
    exact this
  · intro hd x hx
    rw [length_flipRev, hlen] at hx
    have hk := key x hx
    have h := hd (i - (x + 1)) (by omega)
    have e2 : i - (i - (x + 1)) = x + 1 := by omega
    rw [← hk, e2, Nat.pow_add, Nat.mul_comm (3 ^ lones (c.take (i - (x + 1))))] at h
    exact Nat.lt_of_mul_lt_mul_right h

/-- The letters of `c` after the first `i` form a survivor exactly when the
    path of `c` is above its state at `i` after `i`. -/
theorem surv_drop_iff (c : List Bool) (i : Nat) (hi : i ≤ c.length) :
    Surv (c.drop i) ↔ SurvAt c i := by
  constructor
  · intro hs l hil hl
    obtain ⟨x, hx⟩ : ∃ x, l = i + (x + 1) := ⟨l - i - 1, by omega⟩
    have h := hs x (by rw [List.length_drop]; omega)
    have e : l - i = x + 1 := by omega
    rw [hx] at *
    have e' : i + (x + 1) - i = x + 1 := by omega
    rw [e', lones_take_add, Nat.pow_add 3 (lones (c.take i)) (lones ((c.drop i).take (x + 1))),
      Nat.mul_comm (2 ^ (x + 1))]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  · intro hs x hx
    rw [List.length_drop] at hx
    have h := hs (i + (x + 1)) (by omega) (by omega)
    have e' : i + (x + 1) - i = x + 1 := by omega
    rw [e', lones_take_add, Nat.pow_add 3 (lones (c.take i)) (lones ((c.drop i).take (x + 1))),
      Nat.mul_comm (2 ^ (x + 1))] at h
    exact Nat.lt_of_mul_lt_mul_left h

/-- A word that is cut at `i`, with a positive state at `i`, is a completion. -/
theorem comp_of_cut (s k : Nat) (c : List Bool) (i : Nat) (hd : DescAt c i) (hs : SurvAt c i)
    (hst : 2 ^ (s + i) < 3 ^ (k + lones (c.take i))) : Comp s k c := by
  intro j hj
  rw [Nat.pow_add 3] at hst ⊢
  by_cases h1 : j + 1 = i
  · subst h1
    exact hst
  · by_cases h2 : i < j + 1
    · obtain ⟨e, he⟩ : ∃ e, j + 1 = i + e := ⟨j + 1 - i, by omega⟩
      have h := hs (j + 1) h2 (by omega)
      have e1 : j + 1 - i = e := by omega
      rw [e1] at h
      have e2 : s + j + 1 = s + i + e := by omega
      rw [e2, Nat.pow_add 2 (s + i) e]
      have a1 : 2 ^ (s + i) * 2 ^ e < 3 ^ k * 3 ^ lones (c.take i) * 2 ^ e :=
        Nat.mul_lt_mul_of_pos_right hst (Nat.pow_pos (by decide))
      have a2 : 3 ^ k * (2 ^ e * 3 ^ lones (c.take i)) < 3 ^ k * 3 ^ lones (c.take (j + 1)) :=
        Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
      have a3 : 3 ^ k * 3 ^ lones (c.take i) * 2 ^ e = 3 ^ k * (2 ^ e * 3 ^ lones (c.take i)) := by
        ac_rfl
      omega
    · obtain ⟨e, he⟩ : ∃ e, i = j + 1 + e := ⟨i - (j + 1), by omega⟩
      have h := hd (j + 1) (by omega)
      have e1 : i - (j + 1) = e := by omega
      rw [e1] at h
      have e2 : s + i = s + j + 1 + e := by omega
      rw [e2, Nat.pow_add 2 (s + j + 1) e] at hst
      have a2 : 3 ^ k * 3 ^ lones (c.take i) < 3 ^ k * (3 ^ lones (c.take (j + 1)) * 2 ^ e) :=
        Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
      have a3 : 3 ^ k * (3 ^ lones (c.take (j + 1)) * 2 ^ e) =
          3 ^ k * 3 ^ lones (c.take (j + 1)) * 2 ^ e := by ac_rfl
      have a4 : 2 ^ (s + j + 1) * 2 ^ e < 3 ^ k * 3 ^ lones (c.take (j + 1)) * 2 ^ e := by omega
      exact Nat.lt_of_mul_lt_mul_right a4

/-- A word has at most one cut. -/
theorem cut_unique (c : List Bool) (i j : Nat) (hj : j ≤ c.length)
    (hsi : SurvAt c i) (hdj : DescAt c j) (hij : i < j) : False := by
  have h1 := hsi j hij hj
  have h2 := hdj i hij
  rw [Nat.mul_comm] at h1
  omega

/-- Every word has a cut. -/
theorem exists_cut (c : List Bool) : ∃ i, i ≤ c.length ∧ DescAt c i ∧ SurvAt c i := by
  obtain ⟨h, _, hlt, hmin, hlast⟩ :=
    exists_last_min (fun l => 3 ^ lones (c.take l) * 2 ^ (c.length - l)) 0 (c.length + 1) (by omega)
  refine ⟨h, by omega, ?_, ?_⟩
  · intro l hl
    obtain ⟨d, hd⟩ : ∃ d, h = l + d + 1 := ⟨h - l - 1, by omega⟩
    have hm := hmin l (by omega) (by omega)
    have e1 : c.length - l = (d + 1) + (c.length - h) := by omega
    have e2 : h - l = d + 1 := by omega
    rw [e1, Nat.pow_add 2 (d + 1) (c.length - h)] at hm
    rw [e2]
    have hm' : 3 ^ lones (c.take h) * 2 ^ (c.length - h) ≤
        3 ^ lones (c.take l) * 2 ^ (d + 1) * 2 ^ (c.length - h) := by
      rw [Nat.mul_assoc]; exact hm
    have hle := Nat.le_of_mul_le_mul_right hm' (Nat.pow_pos (by decide))
    have hne : 3 ^ lones (c.take h) ≠ 3 ^ lones (c.take l) * 2 ^ (d + 1) := by
      intro heq
      have o := three_pow_odd (lones (c.take h))
      have p2 : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
      rw [heq, p2, ← Nat.mul_assoc] at o
      omega
    omega
  · intro l hl hln
    obtain ⟨d, hd⟩ : ∃ d, l = h + d + 1 := ⟨l - h - 1, by omega⟩
    have hm := hlast l hl (by omega)
    have e1 : c.length - h = (d + 1) + (c.length - l) := by omega
    have e2 : l - h = d + 1 := by omega
    rw [e1, Nat.pow_add 2 (d + 1) (c.length - l)] at hm
    rw [e2]
    have hm' : 2 ^ (d + 1) * 3 ^ lones (c.take h) * 2 ^ (c.length - l) <
        3 ^ lones (c.take l) * 2 ^ (c.length - l) := by
      have e : 2 ^ (d + 1) * 3 ^ lones (c.take h) * 2 ^ (c.length - l) =
          3 ^ lones (c.take h) * (2 ^ (d + 1) * 2 ^ (c.length - l)) := by ac_rfl
      rw [e]; exact hm
    exact Nat.lt_of_mul_lt_mul_right hm'

/-- A completion from a positive state has a cut with a positive state. -/
theorem cut_of_comp (s k : Nat) (c : List Bool) (hpos : 2 ^ s < 3 ^ k) (h : Comp s k c) :
    ∃ i, i ≤ c.length ∧ DescAt c i ∧ SurvAt c i ∧ 2 ^ (s + i) < 3 ^ (k + lones (c.take i)) := by
  obtain ⟨i, hi, hd, hs⟩ := exists_cut c
  refine ⟨i, hi, hd, hs, ?_⟩
  cases i with
  | zero => simpa [lones] using hpos
  | succ j =>
    have := h j (by omega)
    have e : s + j + 1 = s + (j + 1) := by omega
    rw [e] at this
    exact this

/-! ## Counting by the cut -/

theorem gsum_mono (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    gsum f n ≤ gsum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [gsum]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem gsum_countP_cons {α : Type} (c : α) (t : List α) (T : Nat → α → Bool) (N : Nat) :
    gsum (fun i => (c :: t).countP (T i)) N =
      gsum (fun i => t.countP (T i)) N + gsum (fun i => if T i c = true then 1 else 0) N := by
  rw [← gsum_add]
  apply gsum_congr
  intro i _
  rw [List.countP_cons]

/-- A count is at most the sum of the counts of parts that cover it. -/
theorem countP_le_gsum {α : Type} (L : List α) (R : α → Bool) (T : Nat → α → Bool) (N : Nat)
    (h : ∀ c, c ∈ L → R c = true → ∃ i, i < N ∧ T i c = true) :
    L.countP R ≤ gsum (fun i => L.countP (T i)) N := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons c t ih =>
    have ih' := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    rw [gsum_countP_cons, List.countP_cons]
    by_cases hR : R c = true
    · obtain ⟨i, hi, hT⟩ := h c (List.mem_cons_self) hR
      have h1 := gsum_term_le (fun i => if T i c = true then 1 else 0) N i hi
      simp only [hT, if_true] at h1
      rw [if_pos hR]
      omega
    · rw [if_neg hR]
      omega

theorem gsum_unique_le_one (p : Nat → Bool) (N : Nat)
    (h : ∀ i j, i < N → j < N → p i = true → p j = true → i = j) :
    gsum (fun i => if p i = true then 1 else 0) N ≤ 1 := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    simp only [gsum]
    by_cases hp : p N = true
    · have hz : gsum (fun i => if p i = true then 1 else 0) N = 0 := by
        apply gsum_eq_zero
        intro i hi
        have hn : ¬ p i = true := by
          intro hpi
          have := h i N (by omega) (by omega) hpi hp
          omega
        rw [if_neg hn]
      rw [hz, if_pos hp]
      omega
    · have h1 := ih (fun i j hi hj => h i j (by omega) (by omega))
      rw [if_neg hp]
      omega

/-- The sum of the counts of disjoint parts of a set is at most its count. -/
theorem gsum_countP_le {α : Type} (L : List α) (R : α → Bool) (T : Nat → α → Bool) (N : Nat)
    (h1 : ∀ c, c ∈ L → ∀ i, i < N → T i c = true → R c = true)
    (h2 : ∀ c, c ∈ L → ∀ i j, i < N → j < N → T i c = true → T j c = true → i = j) :
    gsum (fun i => L.countP (T i)) N ≤ L.countP R := by
  induction L with
  | nil =>
    have hz : gsum (fun i => ([] : List α).countP (T i)) N = 0 :=
      gsum_eq_zero _ N (fun i _ => rfl)
    rw [hz]
    exact Nat.zero_le _
  | cons c t ih =>
    have ih' := ih (fun d hd => h1 d (List.mem_cons_of_mem c hd))
      (fun d hd => h2 d (List.mem_cons_of_mem c hd))
    rw [gsum_countP_cons, List.countP_cons]
    have hu := gsum_unique_le_one (fun i => T i c) N (h2 c (List.mem_cons_self))
    by_cases hR : R c = true
    · rw [if_pos hR]
      omega
    · have hz : gsum (fun i => if T i c = true then 1 else 0) N = 0 := by
        apply gsum_eq_zero
        intro i hi
        have hn : ¬ T i c = true := fun hT => hR (h1 c (List.mem_cons_self) i hi hT)
        rw [if_neg hn]
      rw [hz, if_neg hR]
      omega

/-- The words with `a` ones of length `i + m`, counted by their first `i`
    letters and their other letters. -/
theorem countP_split (i : Nat) : ∀ (m a : Nat) (P Q : List Bool → Bool),
    (wordsK (i + m) a).countP (fun c => P (c.take i) && Q (c.drop i)) =
      gsum (fun j => (wordsK i j).countP P * (wordsK m (a - j)).countP Q) (a + 1) := by
  induction i with
  | zero =>
    intro m a P Q
    rw [Nat.zero_add, gsum_shift]
    have hz : gsum (fun j => (wordsK 0 (j + 1)).countP P * (wordsK m (a - (j + 1))).countP Q) a
        = 0 := by
      apply gsum_eq_zero
      intro j _
      simp [wordsK]
    rw [hz]
    simp only [List.take_zero, List.drop_zero, wordsK, Nat.sub_zero, Nat.add_zero]
    by_cases hP : P [] = true
    · simp [hP]
    · simp [hP]
  | succ i ih =>
    intro m a P Q
    have e : i + 1 + m = i + m + 1 := by omega
    rw [e]
    have eT : ((fun c => P (c.take (i + 1)) && Q (c.drop (i + 1))) ∘ fun t => true :: t) =
        fun c => (fun u => P (true :: u)) (c.take i) && Q (c.drop i) := rfl
    have eF : ((fun c => P (c.take (i + 1)) && Q (c.drop (i + 1))) ∘ fun t => false :: t) =
        fun c => (fun u => P (false :: u)) (c.take i) && Q (c.drop i) := rfl
    have w0 : (wordsK (i + 1) 0).countP P = (wordsK i 0).countP (fun u => P (false :: u)) := by
      simp only [wordsK, List.countP_map]
      rfl
    have ws : ∀ j, (wordsK (i + 1) (j + 1)).countP P =
        (wordsK i j).countP (fun u => P (true :: u)) +
          (wordsK i (j + 1)).countP (fun u => P (false :: u)) := by
      intro j
      simp only [wordsK, List.countP_append, List.countP_map]
      rfl
    cases a with
    | zero =>
      have h := ih m 0 (fun u => P (false :: u)) Q
      simp only [wordsK, List.countP_map, eF]
      rw [h]
      simp only [gsum, Nat.zero_add, Nat.sub_zero]
      rw [w0]
    | succ a =>
      have hT := ih m a (fun u => P (true :: u)) Q
      have hF := ih m (a + 1) (fun u => P (false :: u)) Q
      simp only [wordsK, List.countP_append, List.countP_map, eT, eF]
      rw [hT, hF, gsum_shift (fun j => (wordsK i j).countP (fun u => P (false :: u)) *
        (wordsK m (a + 1 - j)).countP Q) (a + 1),
        gsum_shift (fun j => (wordsK (i + 1) j).countP P * (wordsK m (a + 1 - j)).countP Q) (a + 1)]
      have e3 : gsum (fun j => (wordsK (i + 1) (j + 1)).countP P *
          (wordsK m (a + 1 - (j + 1))).countP Q) (a + 1) =
          gsum (fun j => (wordsK i j).countP (fun u => P (true :: u)) *
            (wordsK m (a - j)).countP Q) (a + 1) +
          gsum (fun j => (wordsK i (j + 1)).countP (fun u => P (false :: u)) *
            (wordsK m (a + 1 - (j + 1))).countP Q) (a + 1) := by
        rw [← gsum_add]
        apply gsum_congr
        intro j _
        rw [ws j, Nat.add_mul, Nat.add_sub_add_right]
      rw [e3, w0]
      simp only [Nat.sub_zero]
      omega

/-! ## Descending words with one zero replaced by a one -/

/-- The words with `j` ones of length `i` that are positive for the walk read
    backwards after `flipRev` are counted by `GR`. -/
theorem desc_count (i j : Nat) (h : j ≤ i) :
    (wordsK i j).countP (fun u => decide (RSurv (flipRev u))) = GR (i - j) j := by
  have hp := perm_flipRev i j (i - j) (by omega)
  have hc := List.Perm.countP_eq (fun w => decide (RSurv w)) hp
  rw [List.countP_map] at hc
  unfold GR
  have e : i - j + j = i := by omega
  rw [e, ← hc]
  rfl

/-- `2 * 3^y < 2^x` implies `12 + 19 y < 12 x`, because `2^19 < 3^12`. -/
theorem twelve_nineteen (x y : Nat) (h : 2 * 3 ^ y < 2 ^ x) : 12 + 19 * y < 12 * x := by
  have h1 : (2 * 3 ^ y) ^ 12 < (2 ^ x) ^ 12 := Nat.pow_lt_pow_left h (by decide)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  have h2 : 2 ^ (y * 19) ≤ 3 ^ (y * 12) := by
    have e1 : 3 ^ (y * 12) = (3 ^ 12) ^ y := by rw [Nat.mul_comm, Nat.pow_mul]
    have e2 : 2 ^ (y * 19) = (2 ^ 19) ^ y := by rw [Nat.mul_comm, Nat.pow_mul]
    rw [e1, e2]
    exact Nat.pow_le_pow_left (by decide) y
  have h3 : 2 ^ (12 + y * 19) < 2 ^ (x * 12) := by
    rw [Nat.pow_add 2 12 (y * 19)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) h1
  have h4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
  omega

theorem shift_arith (U V C1 C0 m a B n : Nat) (h1 : (a + 1) * U ≤ (m + 2) * C1)
    (h2 : m * C0 ≤ n * V) (h3 : a * C1 = (B + 1) * C0) (hm : 2 ≤ m) (ha : 1 ≤ a)
    (hx : 7 * (B + 1) ≤ 12 * a) (hy : 7 * n ≤ 19 * a) : 49 * U ≤ 456 * V := by
  have s1 : 49 * U * ((a + 1) * a * m) ≤ 49 * (m + 2) * (B + 1) * (n * V) := by
    calc 49 * U * ((a + 1) * a * m) = 49 * a * m * ((a + 1) * U) := by ac_rfl
      _ ≤ 49 * a * m * ((m + 2) * C1) := Nat.mul_le_mul_left _ h1
      _ = 49 * m * (m + 2) * (a * C1) := by ac_rfl
      _ = 49 * m * (m + 2) * ((B + 1) * C0) := by rw [h3]
      _ = 49 * (m + 2) * (B + 1) * (m * C0) := by ac_rfl
      _ ≤ 49 * (m + 2) * (B + 1) * (n * V) := Nat.mul_le_mul_left _ h2
  have p1 : 7 * (B + 1) * (7 * n) ≤ 12 * a * (19 * a) := Nat.mul_le_mul hx hy
  have e1 : 7 * (B + 1) * (7 * n) = 49 * ((B + 1) * n) := Nat.mul_mul_mul_comm 7 (B + 1) 7 n
  have e2 : 12 * a * (19 * a) = 228 * (a * a) := Nat.mul_mul_mul_comm 12 a 19 a
  rw [e1, e2] at p1
  have p2 : (m + 2) * (49 * ((B + 1) * n)) ≤ (2 * m) * (228 * (a * a)) :=
    Nat.mul_le_mul (by omega) p1
  have e3 : 2 * m * (228 * (a * a)) = 456 * (m * (a * a)) := Nat.mul_mul_mul_comm 2 m 228 (a * a)
  have p3 : m * (a * a) ≤ (a + 1) * a * m := by
    have h : a * a ≤ (a + 1) * a := Nat.mul_le_mul_right a (by omega)
    calc m * (a * a) ≤ m * ((a + 1) * a) := Nat.mul_le_mul_left m h
      _ = (a + 1) * a * m := by ac_rfl
  have s2 : 49 * (m + 2) * (B + 1) * n ≤ 456 * ((a + 1) * a * m) := by
    calc 49 * (m + 2) * (B + 1) * n = (m + 2) * (49 * ((B + 1) * n)) := by ac_rfl
      _ ≤ 2 * m * (228 * (a * a)) := p2
      _ = 456 * (m * (a * a)) := e3
      _ ≤ 456 * ((a + 1) * a * m) := Nat.mul_le_mul_left 456 p3
  have s3 : 49 * U * ((a + 1) * a * m) ≤ 456 * V * ((a + 1) * a * m) := by
    calc 49 * U * ((a + 1) * a * m) ≤ 49 * (m + 2) * (B + 1) * (n * V) := s1
      _ = 49 * (m + 2) * (B + 1) * n * V := by ac_rfl
      _ ≤ 456 * ((a + 1) * a * m) * V := Nat.mul_le_mul_right V s2
      _ = 456 * V * ((a + 1) * a * m) := by ac_rfl
  have hK : 0 < (a + 1) * a * m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  exact Nat.le_of_mul_le_mul_right s3 hK

/-- **One one replaced by a zero.** If `2 * 3^(B+1) < 2^(A+1+B)`, the positive
    words with `A + 1` ones and `B` zeros are at most `456/49` times those
    with `A` ones and `B + 1` zeros. -/
theorem GR_shift (A B : Nat) (h : 2 * 3 ^ (B + 1) < 2 ^ (A + 1 + B)) :
    49 * GR (A + 1) B ≤ 456 * GR A (B + 1) := by
  have e : A + 1 + B = A + (B + 1) := by omega
  have p3 : 3 ^ (B + 1) = 3 ^ B * 3 := Nat.pow_succ 3 B
  have pB : 0 < 3 ^ B := Nat.pow_pos (by decide)
  have hpos1 : 3 ^ (B + 1) < 2 ^ (A + (B + 1)) := by rw [← e]; omega
  obtain ⟨m, hm1, hlo, hhi⟩ := exists_m B (A + (B + 1)) hpos1
  rw [← e] at hhi
  have hm2 : 2 ≤ m := by
    by_cases hm : m = 1
    · subst hm
      have p1 : (2 : Nat) ^ 1 = 2 := rfl
      rw [p1] at hhi
      omega
    · omega
  have lower := rballot_lower A (B + 1) m (by omega) hpos1 hm1 hlo
  rw [← e] at lower
  have hposB : 3 ^ B < 2 ^ (A + 1 + B) := by omega
  have hup : 2 ^ (A + 1 + B) < 2 ^ (m + 2) * 3 ^ B := by
    have x1 : 2 ^ m * 3 ^ (B + 1) = 2 ^ m * 3 ^ B * 3 := by rw [p3, Nat.mul_assoc]
    have x2 : 2 ^ (m + 2) * 3 ^ B = 2 ^ m * 3 ^ B * 4 := by
      have p4 : 2 ^ (m + 2) = 2 ^ m * 4 := Nat.pow_add 2 m 2
      rw [p4]
      ac_rfl
    rw [x1] at hhi
    rw [x2]
    omega
  have upper := rballot_upper' (A + 1) B (m + 2) hposB hup
  have cs := choose_succ_mul A B
  have t := twelve_nineteen (A + 1 + B) (B + 1) h
  exact shift_arith (GR (A + 1) B) (GR A (B + 1)) (choose (A + 1 + B) (A + 1))
    (choose (A + 1 + B) A) m (A + 1) B (A + 1 + B) upper lower cs hm2 (by omega) (by omega)
    (by omega)

/-! ## The completions from a state, sorted by their cut -/

/-- The term of the cut formula for the cut after `i` letters, `j` of them
    ones: the left parts, if the state at the cut is positive, times the
    right parts. -/
def cutTerm (s k n a i j : Nat) : Nat :=
  (if 2 ^ (s + i) < 3 ^ (k + j) then
      (wordsK i j).countP (fun u => decide (RSurv (flipRev u))) else 0) * G (n - i) (a - j)

/-- The cut formula: the sum of `cutTerm` over the cuts. -/
def cutSum (s k n a : Nat) : Nat :=
  gsum (fun i => gsum (fun j => cutTerm s k n a i j) (a + 1)) (n + 1)

theorem cut_count (s k i m a : Nat) :
    (wordsK (i + m) a).countP (fun c =>
        (decide (RSurv (flipRev (c.take i))) && decide (2 ^ (s + i) < 3 ^ (k + lones (c.take i)))) &&
          decide (Surv (c.drop i))) =
      gsum (fun j => cutTerm s k (i + m) a i j) (a + 1) := by
  have h := countP_split i m a
    (fun u => decide (RSurv (flipRev u)) && decide (2 ^ (s + i) < 3 ^ (k + lones u)))
    (fun v => decide (Surv v))
  rw [h]
  apply gsum_congr
  intro j _
  unfold cutTerm G
  have e : i + m - i = m := by omega
  rw [e]
  have hc : (wordsK i j).countP
      (fun u => decide (RSurv (flipRev u)) && decide (2 ^ (s + i) < 3 ^ (k + lones u))) =
      (wordsK i j).countP
        (fun u => decide (2 ^ (s + i) < 3 ^ (k + j) ∧ RSurv (flipRev u))) := by
    apply List.countP_congr
    intro u hu
    obtain ⟨_, hj⟩ := (mem_wordsK i j u).mp hu
    rw [hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hh; exact ⟨hh.2, hh.1⟩
    · intro hh; exact ⟨hh.2, hh.1⟩
  rw [hc, countP_and]

/-- Every completion from a positive state has a cut. -/
theorem NC_le_cutSum (s k n a : Nat) (hpos : 2 ^ s < 3 ^ k) : NC s k n a ≤ cutSum s k n a := by
  unfold NC cutSum
  have hU := countP_le_gsum (wordsK n a) (fun c => decide (Comp s k c))
    (fun i c => (decide (RSurv (flipRev (c.take i))) &&
      decide (2 ^ (s + i) < 3 ^ (k + lones (c.take i)))) && decide (Surv (c.drop i))) (n + 1) (by
      intro c hc hcomp
      obtain ⟨hl, _⟩ := (mem_wordsK n a c).mp hc
      obtain ⟨i, hi, hd, hs, hst⟩ := cut_of_comp s k c hpos (of_decide_eq_true hcomp)
      refine ⟨i, by omega, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨(desc_take_iff c i hi).mpr hd, hst⟩, (surv_drop_iff c i hi).mpr hs⟩)
  refine Nat.le_trans hU (Nat.le_of_eq ?_)
  apply gsum_congr
  intro i hi
  have h := cut_count s k i (n - i) a
  have e : i + (n - i) = n := by omega
  rw [e] at h
  exact h

/-- Different cuts give different completions. -/
theorem cutSum_le_NC (s k n a : Nat) : cutSum s k n a ≤ NC s k n a := by
  unfold NC cutSum
  have hL := gsum_countP_le (wordsK n a) (fun c => decide (Comp s k c))
    (fun i c => (decide (RSurv (flipRev (c.take i))) &&
      decide (2 ^ (s + i) < 3 ^ (k + lones (c.take i)))) && decide (Surv (c.drop i))) (n + 1) (by
      intro c hc i hi hT
      obtain ⟨hl, _⟩ := (mem_wordsK n a c).mp hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
      have hic : i ≤ c.length := by omega
      exact decide_eq_true
        (comp_of_cut s k c i ((desc_take_iff c i hic).mp hT.1.1) ((surv_drop_iff c i hic).mp hT.2)
          hT.1.2)) (by
      intro c hc i j hi hj hTi hTj
      obtain ⟨hl, _⟩ := (mem_wordsK n a c).mp hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hTi hTj
      have hic : i ≤ c.length := by omega
      have hjc : j ≤ c.length := by omega
      by_cases h1 : i < j
      · exact (cut_unique c i j hjc ((surv_drop_iff c i hic).mp hTi.2)
          ((desc_take_iff c j hjc).mp hTj.1.1) h1).elim
      · by_cases h2 : j < i
        · exact (cut_unique c j i hic ((surv_drop_iff c j hjc).mp hTj.2)
            ((desc_take_iff c i hic).mp hTi.1.1) h2).elim
        · omega)
  refine Nat.le_trans (Nat.le_of_eq ?_) hL
  apply gsum_congr
  intro i hi
  have h := cut_count s k i (n - i) a
  have e : i + (n - i) = n := by omega
  rw [e] at h
  exact h.symm

/-- **The cut formula.** The number of completions from a positive state is the
    sum over the cuts. -/
theorem NC_eq_cutSum (s k n a : Nat) (hpos : 2 ^ s < 3 ^ k) : NC s k n a = cutSum s k n a :=
  Nat.le_antisymm (NC_le_cutSum s k n a hpos) (cutSum_le_NC s k n a)

/-! ## The zero law with an absolute constant -/

theorem pow_split (b x i : Nat) (h : i ≤ x) : b ^ x = b ^ i * b ^ (x - i) := by
  have e : i + (x - i) = x := by omega
  calc b ^ x = b ^ (i + (x - i)) := by rw [e]
    _ = b ^ i * b ^ (x - i) := Nat.pow_add b i (x - i)

theorem G_pos_pow (m b : Nat) (h : G m b ≠ 0) : 2 ^ m ≤ 3 ^ b := by
  by_cases hm : 0 < m
  · by_cases hlt : 2 ^ m < 3 ^ b
    · omega
    · exact absurd (G_eq_zero m b hm hlt) h
  · have e : m = 0 := by omega
    subst e
    exact Nat.pow_pos (by decide)

/-- A term of the cut formula after a one, against the term after a zero
    whose left part has one zero fewer and one one more. -/
theorem cutTerm_shift (S k a z i j : Nat) (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z))
    (hi : i ≤ a + 1 + z) (hj : j ≤ a) :
    49 * cutTerm S (k + 1) (a + 1 + z) a i j ≤ 456 * cutTerm S k (a + 1 + z) (a + 1) i (j + 1) := by
  unfold cutTerm
  have e1 : a + 1 - (j + 1) = a - j := by omega
  have e2 : k + 1 + j = k + (j + 1) := by omega
  rw [e1, e2]
  by_cases g0 : G (a + 1 + z - i) (a - j) = 0
  · rw [g0, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    exact Nat.le_refl _
  · by_cases hst : 2 ^ (S + i) < 3 ^ (k + (j + 1))
    · rw [if_pos hst, if_pos hst]
      have hG := G_pos_pow _ _ g0
      have t2 : 2 ^ (a + 1 + z) = 2 ^ i * 2 ^ (a + 1 + z - i) := pow_split 2 (a + 1 + z) i hi
      have t3 : 3 ^ (a + 1) = 3 ^ (j + 1) * 3 ^ (a - j) := by
        have h := pow_split 3 (a + 1) (j + 1) (by omega)
        rw [e1] at h
        exact h
      have h2i : 2 * 3 ^ (j + 1) < 2 ^ i := by
        have b1 : 2 ^ i * 2 ^ (a + 1 + z - i) ≤ 2 ^ i * 3 ^ (a - j) := Nat.mul_le_mul_left _ hG
        have b2 : 2 * 3 ^ (j + 1) * 3 ^ (a - j) < 2 ^ i * 3 ^ (a - j) := by
          rw [Nat.mul_assoc]; omega
        exact Nat.lt_of_mul_lt_mul_right b2
      have hij : j + 2 < i := by
        have c1 : 2 ^ (j + 1) ≤ 3 ^ (j + 1) := Nat.pow_le_pow_left (by decide) (j + 1)
        have c2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by
          rw [Nat.pow_succ 2 (j + 1), Nat.mul_comm]
        have c3 : 2 ^ (j + 2) < 2 ^ i := by omega
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp c3
      obtain ⟨A, hA⟩ : ∃ A, i = A + 1 + j := ⟨i - j - 1, by omega⟩
      have d1 := desc_count i j (by omega)
      have d2 := desc_count i (j + 1) (by omega)
      have f1 : i - j = A + 1 := by omega
      have f2 : i - (j + 1) = A := by omega
      rw [f1] at d1
      rw [f2] at d2
      rw [d1, d2]
      have hs := GR_shift A j (by rw [← hA]; exact h2i)
      calc 49 * (GR (A + 1) j * G (a + 1 + z - i) (a - j))
          = 49 * GR (A + 1) j * G (a + 1 + z - i) (a - j) := by rw [Nat.mul_assoc]
        _ ≤ 456 * GR A (j + 1) * G (a + 1 + z - i) (a - j) := Nat.mul_le_mul_right _ hs
        _ = 456 * (GR A (j + 1) * G (a + 1 + z - i) (a - j)) := by rw [Nat.mul_assoc]
    · rw [if_neg hst, if_neg hst, Nat.zero_mul]
      omega

/-- **The zero law with an absolute constant.** Let the state `(S, k)` have
    `a + 1` ones and `z` zeros left, in a class that ends at a positive
    height, with `2 * 3^(a+1) < 2^(a+1+z)`. Then the completions from
    `(S, k + 1)` are at most `456/49` times the completions from `(S, k)`. -/
theorem zero_law_uniform (S k a z : Nat)
    (hend : 2 ^ (S + (a + 1 + z)) < 3 ^ (k + (a + 1)))
    (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z)) :
    49 * NC S (k + 1) (a + 1 + z) a ≤ 456 * NC S k (a + 1 + z) (a + 1) := by
  have hpos : 2 ^ S < 3 ^ (k + 1) := by
    rw [Nat.pow_add 2 S (a + 1 + z), Nat.pow_add 3 k (a + 1)] at hend
    have b1 : 2 ^ S * (2 * 3 ^ (a + 1)) < 2 ^ S * 2 ^ (a + 1 + z) :=
      Nat.mul_lt_mul_of_pos_left hth (Nat.pow_pos (by decide))
    have b2 : 2 ^ S * 2 * 3 ^ (a + 1) < 3 ^ k * 3 ^ (a + 1) := by
      rw [Nat.mul_assoc]; omega
    have b3 := Nat.lt_of_mul_lt_mul_right b2
    have p3 : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    omega
  have hU := NC_le_cutSum S (k + 1) (a + 1 + z) a hpos
  have hL := cutSum_le_NC S k (a + 1 + z) (a + 1)
  have hmid : 49 * cutSum S (k + 1) (a + 1 + z) a ≤ 456 * cutSum S k (a + 1 + z) (a + 1) := by
    unfold cutSum
    rw [← gsum_mul, ← gsum_mul]
    apply gsum_mono
    intro i hi
    rw [← gsum_mul, ← gsum_mul,
      gsum_shift (fun j => 456 * cutTerm S k (a + 1 + z) (a + 1) i j) (a + 1)]
    have hm := gsum_mono (fun j => 49 * cutTerm S (k + 1) (a + 1 + z) a i j)
      (fun j => 456 * cutTerm S k (a + 1 + z) (a + 1) i (j + 1)) (a + 1)
      (fun j hj => cutTerm_shift S k a z i j hth (by omega) (by omega))
    omega
  calc 49 * NC S (k + 1) (a + 1 + z) a ≤ 49 * cutSum S (k + 1) (a + 1 + z) a :=
        Nat.mul_le_mul_left 49 hU
    _ ≤ 456 * cutSum S k (a + 1 + z) (a + 1) := hmid
    _ ≤ 456 * NC S k (a + 1 + z) (a + 1) := Nat.mul_le_mul_left 456 hL

theorem choose_pos (x : Nat) : ∀ y, 0 < choose (x + y) x := by
  induction x with
  | zero => intro y; rw [choose_zero]; decide
  | succ x ih =>
    intro y
    have e : x + 1 + y = (x + y) + 1 := by omega
    rw [e]
    show 0 < choose (x + y) x + choose (x + y) (x + 1)
    have := ih y
    omega

/-- The completions that begin with a zero are counted by the second term
    of `NC_succ_succ`. -/
theorem NC_begin_zero (s k n a : Nat) :
    (wordsK (n + 1) (a + 1)).countP (fun c => decide (Comp s k c ∧ c.head? = some false)) =
      if 2 ^ (s + 1) < 3 ^ k then NC (s + 1) k n (a + 1) else 0 := by
  unfold NC
  simp only [wordsK, List.countP_append, List.countP_map]
  have e1 : ((fun c => decide (Comp s k c ∧ c.head? = some false)) ∘ fun t => true :: t) =
      fun _ => false := by
    funext c
    simp
  have e0 : ((fun c => decide (Comp s k c ∧ c.head? = some false)) ∘ fun t => false :: t) =
      fun c => decide (2 ^ (s + 1) < 3 ^ k ∧ Comp (s + 1) k c) := by
    funext c
    simp [comp_cons]
  rw [e1, e0, countP_and]
  simp

/-- **The next letter is a zero with probability at least `49/505`.** Let
    the state `(s, k)` be followed by `a + z + 2` letters, `a + 1` of them
    ones; let the end state have positive height; and let the state
    `(s + 1, k)` after a zero be more than one above the end height, in the
    form `2 * 3^(a+1) < 2^(a+1+z)`. Then some completion from `(s, k)`
    begins with a zero, and the completions that begin with a zero number
    at least `49/505` of all. -/
theorem zero_probability_uniform (s k a z : Nat)
    (hend : 2 ^ (s + 1 + (a + 1 + z)) < 3 ^ (k + (a + 1)))
    (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z)) :
    0 < (wordsK (a + 1 + z + 1) (a + 1)).countP
          (fun c => decide (Comp s k c ∧ c.head? = some false)) ∧
      49 * NC s k (a + 1 + z + 1) (a + 1) ≤
        505 * (wordsK (a + 1 + z + 1) (a + 1)).countP
          (fun c => decide (Comp s k c ∧ c.head? = some false)) := by
  have hst : 2 ^ (s + 1) < 3 ^ k := by
    have hend' := hend
    rw [Nat.pow_add 2 (s + 1) (a + 1 + z), Nat.pow_add 3 k (a + 1)] at hend'
    have b1 : 2 ^ (s + 1) * (2 * 3 ^ (a + 1)) < 2 ^ (s + 1) * 2 ^ (a + 1 + z) :=
      Nat.mul_lt_mul_of_pos_left hth (Nat.pow_pos (by decide))
    have b2 : 2 ^ (s + 1) * 2 * 3 ^ (a + 1) < 3 ^ k * 3 ^ (a + 1) := by
      rw [Nat.mul_assoc]; omega
    have b3 := Nat.lt_of_mul_lt_mul_right b2
    omega
  have h3 : 2 ^ (s + 1) < 3 ^ (k + 1) := by
    have p3 : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    omega
  have hm : 2 ^ (1 - 1) * 3 ^ (a + 1) < 2 ^ (a + 1 + z) := by
    have e : (2 : Nat) ^ (1 - 1) = 1 := by decide
    rw [e, Nat.one_mul]; omega
  have hlow := completions_lower (s + 1) k (a + 1) z 1 (by omega) hend (Nat.le_refl 1) hm
  have hc := choose_pos (a + 1) z
  have hN : 0 < NC (s + 1) k (a + 1 + z) (a + 1) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at hlow
    omega
  have hz := zero_law_uniform (s + 1) k a z hend hth
  rw [NC_begin_zero, if_pos hst]
  refine ⟨hN, ?_⟩
  rw [NC_succ_succ s k (a + 1 + z) a, if_pos h3, if_pos hst]
  omega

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
example : NC 2 2 4 2 = 3 := by decide
example : NC 0 0 5 4 = G 5 4 := by decide
example : 1 * choose (2 + 2) 2 ≤ (2 + 2) * NC 2 2 (2 + 2) 2 :=
  completions_lower 2 2 2 2 1 (by decide) (by decide) (by decide) (by decide)
example : (2 + 1 + 1) * NC 2 2 (2 + 2) 2 ≤ 2 * choose (2 + 2 + 1) 2 :=
  completions_upper 2 2 2 2 1 2 (by decide) (by decide) (by decide)
example : NC 0 3 3 0 = 1 := by decide
example : NC 0 2 3 1 = 3 := by decide
example : NC 0 (2 + 1) (0 + 1 + 2) 0 ≤ (7 * 11 + 6 * 2 + 25) * NC 0 2 (0 + 1 + 2) (0 + 1) :=
  zero_law 0 2 0 2 2 11 (by decide) (by decide) (by decide) (by decide)
example : cutSum 2 2 4 2 = 3 := by decide
example : cutSum 1 1 6 4 = NC 1 1 6 4 := by decide
example : 49 * NC 0 (2 + 1) (0 + 1 + 2) 0 ≤ 456 * NC 0 2 (0 + 1 + 2) (0 + 1) :=
  zero_law_uniform 0 2 0 2 (by decide) (by decide)
example : GT 6 = 8 := by decide
example : (allWords 6).countP (fun w => decide (Surv w)) = 8 := by decide
example : choose 6 4 ≤ 6 * GT 6 ∧ 6 * GT 6 ≤ 30 * choose 6 4 := by decide
example : (wordsK 4 1).countP (fun c => decide (Comp 0 2 c ∧ c.head? = some false)) = 3 := by decide
example : NC 0 2 4 1 = 4 := by decide
example : 0 < (wordsK (0 + 1 + 2 + 1) (0 + 1)).countP
      (fun c => decide (Comp 0 2 c ∧ c.head? = some false)) ∧
    49 * NC 0 2 (0 + 1 + 2 + 1) (0 + 1) ≤
      505 * (wordsK (0 + 1 + 2 + 1) (0 + 1)).countP
        (fun c => decide (Comp 0 2 c ∧ c.head? = some false)) :=
  zero_probability_uniform 0 2 0 2 (by decide) (by decide)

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
#print axioms SurvivorBallot.choose_symm
#print axioms SurvivorBallot.comp_zero
#print axioms SurvivorBallot.GR_le_NC
#print axioms SurvivorBallot.NC_le_GR
#print axioms SurvivorBallot.completions_lower
#print axioms SurvivorBallot.completions_upper
#print axioms SurvivorBallot.comp_cons
#print axioms SurvivorBallot.NC_succ_zero
#print axioms SurvivorBallot.NC_succ_succ
#print axioms SurvivorBallot.leading_ones
#print axioms SurvivorBallot.NC_ones_le
#print axioms SurvivorBallot.choose_up_pow
#print axioms SurvivorBallot.choose_ratio_pow
#print axioms SurvivorBallot.tail_bound
#print axioms SurvivorBallot.zero_law
#print axioms SurvivorBallot.mem_allWords
#print axioms SurvivorBallot.nodup_allWords
#print axioms SurvivorBallot.GT_eq
#print axioms SurvivorBallot.G_eq_zero
#print axioms SurvivorBallot.five_lt_eight
#print axioms SurvivorBallot.choose_decay
#print axioms SurvivorBallot.class_bound
#print axioms SurvivorBallot.survivor_count
#print axioms SurvivorBallot.desc_take_iff
#print axioms SurvivorBallot.surv_drop_iff
#print axioms SurvivorBallot.exists_cut
#print axioms SurvivorBallot.cut_unique
#print axioms SurvivorBallot.comp_of_cut
#print axioms SurvivorBallot.cut_of_comp
#print axioms SurvivorBallot.countP_split
#print axioms SurvivorBallot.desc_count
#print axioms SurvivorBallot.NC_eq_cutSum
#print axioms SurvivorBallot.twelve_nineteen
#print axioms SurvivorBallot.GR_shift
#print axioms SurvivorBallot.zero_law_uniform
#print axioms SurvivorBallot.NC_begin_zero
#print axioms SurvivorBallot.zero_probability_uniform
