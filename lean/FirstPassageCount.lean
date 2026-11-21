/-
  Kernel proofs for the first-passage argument of
  docs/POWER-SAVING-DESCENT.md, described in docs/FIRST-PASSAGE-COUNT.md.

  `descent_count` is the explicit theorem: for `m ≥ 70`, `s ≥ m` and
  `50 s ≤ 2^(m+1)`, the integers `x < 2^s` whose first `50 s` shortcut
  iterates all stay at least `2^m` number at most
  `3 (1 + s (50 s)^2) 2^s (3125/3456)^⌊m/5⌋`.  Sets of starts are strictly
  increasing lists.

  Its ingredients, in order:
  `class_count`, `transfer_count`: Lemmas 2.2 and 2.3 of the note;
  `stage_descent`, `block_word_count`: the two halves of Lemma 3.1, with
  `atLeast L j` the number of binary words of length `L` with at least `j`
  ones, defined by Pascal's rule;
  `chain_count`: Proposition 4.1 as a count over a chain of stages;
  `chernoff`, `tail_three_fifths`: an exponential bound for `atLeast`,
  proved on the recursion, which replaces Hoeffding's inequality;
  `chain_valid`, `chain_total`, `block_descent`: the explicit chain with
  `k = ⌊3(σ-1)/5⌋` and next scale `⌈8(k+1)/5⌉`.

  `polylog_descent` is a corollary without real logarithms: if
  `7503 s^(A+3) ≤ 2^⌊m/35⌋`, all but `2^s / s^A` of the `x < 2^s` go below
  `2^m` within `50 s` steps.  `million_bits` and `ten_thousand_bits` are two
  instances with every parameter a numeral.

  The shortcut map, its affine lower bound and the bounded-distortion
  inequality are restated from PowerSavingDescent.lean so that this file is
  standalone.  Statements with real exponents remain written mathematics.
  Core Lean only; no external theorem or native evaluation.
-/
namespace FirstPassageCount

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

theorem odds_le (u : Nat) : ∀ x : Nat, odds u x ≤ u := by
  induction u with
  | zero => intro x; simp [odds]
  | succ u ih =>
    intro x
    have h := ih (T x)
    have hx : x % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [odds]
    omega

/-- A Bernoulli-type bound: `(1 + 1/(3h))^k ≤ 1 + k/(2h)` for `k ≤ h`. -/
theorem bern (h : Nat) : ∀ k : Nat, k ≤ h →
    (3 * h + 1) ^ k * (2 * h) ≤ (3 * h) ^ k * (2 * h + k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have key : (3 * h + 1) * (2 * h + k) ≤ 3 * h * (2 * h + (k + 1)) := by
      have e1 : (3 * h + 1) * (2 * h + k) = 3 * h * (2 * h + k) + (2 * h + k) := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : 3 * h * (2 * h + (k + 1)) = 3 * h * (2 * h + k) + 3 * h := by
        rw [← Nat.add_assoc, Nat.mul_add (3 * h) (2 * h + k) 1, Nat.mul_one]
      omega
    calc (3 * h + 1) ^ (k + 1) * (2 * h)
        = (3 * h + 1) * ((3 * h + 1) ^ k * (2 * h)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (3 * h + 1) * ((3 * h) ^ k * (2 * h + k)) := Nat.mul_le_mul_left _ h1
      _ = (3 * h) ^ k * ((3 * h + 1) * (2 * h + k)) := by ac_rfl
      _ ≤ (3 * h) ^ k * (3 * h * (2 * h + (k + 1))) := Nat.mul_le_mul_left _ key
      _ = (3 * h) ^ (k + 1) * (2 * h + (k + 1)) := by rw [Nat.pow_succ]; ac_rfl

/-- Common core of the two comparisons below.  If `x` stays at least `h`
    before time `u`, with `k ≤ h` odd steps, and `c * 3^k * x' ≤ 2^u T^u(x)`,
    then `2h * (c * x') ≤ (2h + k) * x`. -/
theorem squeeze (h u c x x' : Nat) (hpos : 0 < h)
    (hx : ∀ i, i < u → h ≤ iter i x) (hk : odds u x ≤ h)
    (a : c * 3 ^ odds u x * x' ≤ 2 ^ u * iter u x) :
    2 * h * (c * x') ≤ (2 * h + odds u x) * x := by
  have d := distortion_upper h u x hx
  have b := bern h (odds u x) hk
  generalize odds u x = k at a d b
  generalize iter u x = y at a d
  have c1 : ((3 * h) ^ k * 3 ^ k) * (2 * h * (c * x'))
      ≤ ((3 * h) ^ k * 3 ^ k) * ((2 * h + k) * x) := by
    calc ((3 * h) ^ k * 3 ^ k) * (2 * h * (c * x'))
        = (3 * h) ^ k * (c * 3 ^ k * x') * (2 * h) := by ac_rfl
      _ ≤ (3 * h) ^ k * (2 ^ u * y) * (2 * h) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
      _ ≤ ((3 * h + 1) ^ k * (3 ^ k * x)) * (2 * h) := Nat.mul_le_mul_right _ d
      _ = ((3 * h + 1) ^ k * (2 * h)) * (3 ^ k * x) := by ac_rfl
      _ ≤ ((3 * h) ^ k * (2 * h + k)) * (3 ^ k * x) := Nat.mul_le_mul_right _ b
      _ = ((3 * h) ^ k * 3 ^ k) * ((2 * h + k) * x) := by ac_rfl
  have pos : 0 < (3 * h) ^ k * 3 ^ k :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_left c1 pos

/-- In a dyadic block, a start with more odd steps cannot share time and image. -/
theorem odds_not_lt (h u x x' B : Nat) (hpos : 0 < h) (hu : u ≤ h)
    (hx : ∀ i, i < u → h ≤ iter i x) (hy : iter u x' = iter u x)
    (hB : x < B) (hB' : B ≤ 2 * x') : ¬ (odds u x < odds u x') := by
  intro hlt
  have a := affine_lower u x'
  rw [hy] at a
  have p : 3 ^ (odds u x + 1) ≤ 3 ^ odds u x' := Nat.pow_le_pow_right (by decide) hlt
  have a' : 3 * 3 ^ odds u x * x' ≤ 2 ^ u * iter u x := by
    have e : 3 * 3 ^ odds u x = 3 ^ (odds u x + 1) := by rw [Nat.pow_succ]; ac_rfl
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_right _ p) a
  have hk : odds u x ≤ h := Nat.le_trans (odds_le u x) hu
  have s := squeeze h u 3 x x' hpos hx hk a'
  have c3 : (2 * h + odds u x) * x ≤ 3 * h * x := Nat.mul_le_mul_right _ (by omega)
  have c4 : h * (6 * x') ≤ h * (3 * x) := by
    have e1 : 2 * h * (3 * x') = h * (6 * x') := by
      have : 6 * x' = 2 * (3 * x') := by omega
      rw [this]; ac_rfl
    have e2 : 3 * h * x = h * (3 * x) := by ac_rfl
    omega
  have c5 := Nat.le_of_mul_le_mul_left c4 hpos
  omega

/-- The largest member of a strictly increasing list. -/
theorem span : ∀ (l : List Nat) (x : Nat), (x :: l).Pairwise (· < ·) →
    ∃ x', x' ∈ x :: l ∧ x + l.length ≤ x' := by
  intro l
  induction l with
  | nil => intro x _; exact ⟨x, by simp, by simp⟩
  | cons z l ih =>
    intro x hp
    have hp' : (z :: l).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    have hxz : x < z := (List.pairwise_cons.mp hp).1 z (by simp)
    obtain ⟨x', hmem, hle⟩ := ih z hp'
    refine ⟨x', List.mem_cons_of_mem _ hmem, ?_⟩
    simp only [List.length_cons]
    omega

/-- Lemma 2.2 in a dyadic block: starts with one time and one image. -/
theorem class_count (h u y B : Nat) (l : List Nat) (hpos : 0 < h) (hu : u ≤ h)
    (hl : l.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l → (∀ i, i < u → h ≤ iter i x) ∧ iter u x = y ∧ x < B ∧ B ≤ 2 * x) :
    2 * h * l.length ≤ 2 * h + u * B := by
  cases l with
  | nil => simp
  | cons x l =>
    obtain ⟨x', hmem, hle⟩ := span l x hl
    have hxm := hm x (by simp)
    have hx'm := hm x' hmem
    have hyy : iter u x' = iter u x := by rw [hx'm.2.1, hxm.2.1]
    have n1 := odds_not_lt h u x x' B hpos hu hxm.1 hyy hxm.2.2.1 hx'm.2.2.2
    have n2 := odds_not_lt h u x' x B hpos hu hx'm.1 hyy.symm hx'm.2.2.1 hxm.2.2.2
    have hk : odds u x' = odds u x := by omega
    have a := affine_lower u x'
    rw [hk, hyy] at a
    have a' : 1 * 3 ^ odds u x * x' ≤ 2 ^ u * iter u x := by rw [Nat.one_mul]; exact a
    have s := squeeze h u 1 x x' hpos hxm.1 (Nat.le_trans (odds_le u x) hu) a'
    rw [Nat.one_mul] at s
    have e1 : 2 * h * (x + l.length) ≤ 2 * h * x' := Nat.mul_le_mul_left _ hle
    have e2 : (2 * h + odds u x) * x = 2 * h * x + odds u x * x := Nat.add_mul _ _ _
    have e3 : 2 * h * (x + l.length) = 2 * h * x + 2 * h * l.length := Nat.mul_add _ _ _
    have e4 : odds u x * x ≤ u * B := Nat.mul_le_mul (odds_le u x) (Nat.le_of_lt hxm.2.2.1)
    have e5 : 2 * h * (l.length + 1) = 2 * h * l.length + 2 * h := by
      rw [Nat.mul_add, Nat.mul_one]
    simp only [List.length_cons]
    omega

theorem filter_split (p : Nat → Bool) : ∀ l : List Nat,
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter, h]; omega
    · simp [List.filter, h]; omega

theorem filter_filter_le (p q : Nat → Bool) (l : List Nat) :
    ((l.filter q).filter p).length ≤ (l.filter p).length :=
  (List.Sublist.filter p (List.filter_sublist (p := q) (l := l))).length_le

/-- A list whose members fall into the classes of a list `A`, each class
    having weighted size at most `c`, has weighted size at most `|A| c`. -/
theorem fibres (w c : Nat) (g : Nat → Nat) : ∀ (A l : List Nat), (∀ x, x ∈ l → g x ∈ A) →
    (∀ a, a ∈ A → w * (l.filter (fun x => g x == a)).length ≤ c) →
    w * l.length ≤ A.length * c := by
  intro A
  induction A with
  | nil =>
    intro l hmem _
    cases l with
    | nil => simp
    | cons x l => exact absurd (hmem x (by simp)) (by simp)
  | cons a A ih =>
    intro l hmem hc
    have h1 := hc a (by simp)
    have h2 : w * (l.filter (fun x => !(g x == a))).length ≤ A.length * c := by
      apply ih
      · intro x hx
        have hx' := List.mem_filter.mp hx
        have hga : g x ≠ a := by simpa using hx'.2
        rcases List.mem_cons.mp (hmem x hx'.1) with h | h
        · exact absurd h hga
        · exact h
      · intro a' ha'
        exact Nat.le_trans (Nat.mul_le_mul_left _ (filter_filter_le _ _ l))
          (hc a' (List.mem_cons_of_mem _ ha'))
    have h3 := filter_split (fun x => g x == a) l
    have e1 : w * l.length = w * (l.filter (fun x => g x == a)).length
        + w * (l.filter (fun x => !(g x == a))).length := by rw [h3, Nat.mul_add]
    have e2 : (a :: A).length * c = A.length * c + c := by
      simp only [List.length_cons]; rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Lemma 2.3: the first-passage transfer count.  `τ x` is a time between
    `1` and `N` before which the orbit of `x` stays at least `2^μ`, and
    `loc x` is its image at that time. -/
theorem transfer_count (s μ N : Nat) (A l : List Nat) (τ loc : Nat → Nat)
    (hN : N ≤ 2 ^ μ) (hl : l.Pairwise (· < ·))
    (hx : ∀ x, x ∈ l → x < 2 ^ s ∧ 2 ^ s ≤ 2 * x)
    (hp : ∀ x, x ∈ l → 1 ≤ τ x ∧ τ x ≤ N ∧ (∀ i, i < τ x → 2 ^ μ ≤ iter i x)
      ∧ iter (τ x) x = loc x ∧ loc x ∈ A) :
    2 * 2 ^ μ * l.length ≤ N * (A.length * (2 * 2 ^ μ + N * 2 ^ s)) := by
  have hpos : 0 < 2 ^ μ := Nat.pow_pos (by decide)
  have step := fibres (2 * 2 ^ μ) (A.length * (2 * 2 ^ μ + N * 2 ^ s)) (fun x => τ x - 1)
    (List.range N) l
    (by
      intro x hxl
      have := hp x hxl
      exact List.mem_range.mpr (by omega))
    (by
      intro a ha
      have haN : a < N := List.mem_range.mp ha
      -- the starts with passage time a + 1
      apply fibres (2 * 2 ^ μ) (2 * 2 ^ μ + N * 2 ^ s) loc A
      · intro x hxf
        exact (hp x (List.mem_filter.mp hxf).1).2.2.2.2
      · intro y _
        have hsub : (List.filter (fun x => loc x == y)
            (List.filter (fun x => τ x - 1 == a) l)).Pairwise (· < ·) :=
          List.Pairwise.sublist (List.filter_sublist) (List.Pairwise.sublist (List.filter_sublist) hl)
        have cc := class_count (2 ^ μ) (a + 1) y (2 ^ s) _ hpos (by omega) hsub
          (by
            intro x hxf
            have h1 := List.mem_filter.mp hxf
            have h2 := List.mem_filter.mp h1.1
            have hloc : loc x = y := by simpa using h1.2
            have hτ' : τ x - 1 = a := by simpa using h2.2
            have hpx := hp x h2.1
            have hτ : τ x = a + 1 := by omega
            refine ⟨?_, ?_, (hx x h2.1).1, (hx x h2.1).2⟩
            · rw [← hτ]; exact hpx.2.2.1
            · rw [← hτ, hpx.2.2.2.1, hloc])
        have e : (a + 1) * 2 ^ s ≤ N * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        omega)
  simpa [List.length_range] using step

/-- The deterministic half of Lemma 3.1: with at most `k` odd steps among the
    first `L`, a start below `2^(L+1)` cannot stay at least `h ≥ 3^(k+1)`
    through time `L`. -/
theorem stage_descent (h L k y : Nat) (hpos : 0 < h) (hkh : k ≤ h) (hk : odds L y ≤ k)
    (hy : y < 2 * 2 ^ L) (hh : 3 * 3 ^ k ≤ h) : ¬ (∀ i, i ≤ L → h ≤ iter i y) := by
  intro hall
  have d := distortion_upper h L y (fun i hi => hall i (Nat.le_of_lt hi))
  have hz := hall L (Nat.le_refl L)
  have hκ : odds L y ≤ h := Nat.le_trans hk hkh
  have b := bern h (odds L y) hκ
  have p : 3 ^ odds L y ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  generalize odds L y = κ at d b p hκ
  generalize iter L y = z at d hz
  have c1 : (3 * h) ^ κ * (2 * h * (2 ^ L * z)) ≤ (3 * h) ^ κ * ((2 * h + κ) * (3 ^ κ * y)) := by
    calc (3 * h) ^ κ * (2 * h * (2 ^ L * z))
        = ((3 * h) ^ κ * (2 ^ L * z)) * (2 * h) := by ac_rfl
      _ ≤ ((3 * h + 1) ^ κ * (3 ^ κ * y)) * (2 * h) := Nat.mul_le_mul_right _ d
      _ = ((3 * h + 1) ^ κ * (2 * h)) * (3 ^ κ * y) := by ac_rfl
      _ ≤ ((3 * h) ^ κ * (2 * h + κ)) * (3 ^ κ * y) := Nat.mul_le_mul_right _ b
      _ = (3 * h) ^ κ * ((2 * h + κ) * (3 ^ κ * y)) := by ac_rfl
  have c2 := Nat.le_of_mul_le_mul_left c1 (Nat.pow_pos (by omega))
  have c3 : (2 * h + κ) * (3 ^ κ * y) ≤ (3 * h) * (3 ^ κ * y) :=
    Nat.mul_le_mul_right _ (by omega)
  have c4 : h * (2 * (2 ^ L * z)) ≤ h * (3 * (3 ^ κ * y)) := by
    have e1 : 2 * h * (2 ^ L * z) = h * (2 * (2 ^ L * z)) := by ac_rfl
    have e2 : 3 * h * (3 ^ κ * y) = h * (3 * (3 ^ κ * y)) := by ac_rfl
    omega
  have c5 := Nat.le_of_mul_le_mul_left c4 hpos
  have c6 : 3 * 3 ^ κ ≤ z :=
    Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 3 p) hh) hz
  have c7 : 2 * (2 ^ L * (3 * 3 ^ κ)) ≤ 2 * (2 ^ L * z) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c6)
  have c8 : 3 * (3 ^ κ * y) < 3 * (3 ^ κ * (2 * 2 ^ L)) := by
    have pos : 0 < 3 ^ κ := Nat.pow_pos (by decide)
    have : 3 ^ κ * y < 3 ^ κ * (2 * 2 ^ L) := Nat.mul_lt_mul_of_pos_left hy pos
    omega
  have e : 2 * (2 ^ L * (3 * 3 ^ κ)) = 3 * (3 ^ κ * (2 * 2 ^ L)) := by ac_rfl
  omega

/-! ### Counting parity words -/

/-- The number of `r < n` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count p n + (if p n then 1 else 0)

/-- Binary words of length `L` with at least `j` ones, by Pascal's rule. -/
def atLeast : Nat → Nat → Nat
  | L, 0 => 2 ^ L
  | 0, _ + 1 => 0
  | L + 1, j + 1 => atLeast L (j + 1) + atLeast L j

theorem atLeast_zero (L : Nat) : atLeast L 0 = 2 ^ L := by
  cases L <;> simp [atLeast]

theorem count_add (p : Nat → Bool) (m : Nat) : ∀ n : Nat,
    count p (m + n) = count p m + count (fun r => p (r + m)) n := by
  intro n
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e : m + (n + 1) = (m + n) + 1 := by omega
    rw [e]
    simp only [count, ih, Nat.add_comm n m]
    omega

theorem count_congr (p q : Nat → Bool) : ∀ n : Nat, (∀ r, r < n → p r = q r) →
    count p n = count q n := by
  intro n
  induction n with
  | zero => intro _; simp [count]
  | succ n ih =>
    intro h
    simp only [count]
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]

theorem count_true (p : Nat → Bool) : ∀ n : Nat, (∀ r, r < n → p r = true) → count p n = n := by
  intro n
  induction n with
  | zero => intro _; simp [count]
  | succ n ih =>
    intro h
    simp only [count]
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]
    simp

theorem count_pair (p q p' q' : Nat → Bool) : ∀ n : Nat,
    (∀ r, r < n → (if p r then 1 else 0) + (if q r then 1 else 0)
      = (if p' r then 1 else 0) + (if q' r then (1 : Nat) else 0)) →
    count p n + count q n = count p' n + count q' n := by
  intro n
  induction n with
  | zero => intro _; simp [count]
  | succ n ih =>
    intro h
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h n (by omega)
    simp only [count]
    omega

theorem pow3_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Adding a multiple of `2^L` keeps the first `L` parities and shifts the image. -/
theorem shift (L : Nat) : ∀ y m : Nat,
    odds L (y + 2 ^ L * m) = odds L y ∧
    iter L (y + 2 ^ L * m) = iter L y + 3 ^ odds L y * m := by
  induction L with
  | zero => intro y m; simp [odds, iter]
  | succ L ih =>
    intro y m
    have e : y + 2 ^ (L + 1) * m = y + 2 * (2 ^ L * m) := by rw [Nat.pow_succ]; ac_rfl
    by_cases hy : y % 2 = 0
    · have hT := T_even y hy
      have hy' : (y + 2 * (2 ^ L * m)) % 2 = 0 := by omega
      have hT' := T_even _ hy'
      have hTT : T (y + 2 * (2 ^ L * m)) = T y + 2 ^ L * m := by omega
      have h := ih (T y) m
      rw [e]
      simp only [odds, iter, hy, hy', hTT, Nat.zero_add]
      exact h
    · have hy1 : y % 2 = 1 := by omega
      have hT := T_odd y hy1
      have hy' : (y + 2 * (2 ^ L * m)) % 2 = 1 := by omega
      have hT' := T_odd _ hy'
      have e3 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ac_rfl
      have hTT : T (y + 2 * (2 ^ L * m)) = T y + 2 ^ L * (3 * m) := by rw [e3]; omega
      have h := ih (T y) (3 * m)
      rw [e]
      simp only [odds, iter, hy1, hy', hTT]
      refine ⟨by rw [h.1], ?_⟩
      rw [h.2]
      have e4 : 3 ^ (1 + odds L (T y)) * m = 3 ^ odds L (T y) * (3 * m) := by
        rw [Nat.add_comm, Nat.pow_succ]; ac_rfl
      rw [e4]

/-- The last of `L + 1` parities is the parity of the `L`-th iterate. -/
theorem odds_last (L : Nat) : ∀ y : Nat, odds (L + 1) y = odds L y + iter L y % 2 := by
  induction L with
  | zero => intro y; simp [odds, iter]
  | succ L ih =>
    intro y
    have h := ih (T y)
    have e1 : odds (L + 1 + 1) y = y % 2 + odds (L + 1) (T y) := rfl
    have e2 : odds (L + 1) y = y % 2 + odds L (T y) := rfl
    have e3 : iter (L + 1) y = iter L (T y) := rfl
    rw [e1, e2, e3, h]
    omega

/-- The two lifts of a residue modulo `2^L` have one more odd step between them. -/
theorem pair_lift (L j r : Nat) :
    (if decide (j + 1 ≤ odds (L + 1) r) then 1 else 0)
      + (if decide (j + 1 ≤ odds (L + 1) (r + 2 ^ L)) then 1 else 0)
    = (if decide (j + 1 ≤ odds L r) then 1 else 0)
      + (if decide (j ≤ odds L r) then (1 : Nat) else 0) := by
  have s := shift L r 1
  rw [Nat.mul_one, Nat.mul_one] at s
  have h1 := odds_last L r
  have h2 := odds_last L (r + 2 ^ L)
  rw [s.1, s.2] at h2
  have h3 := pow3_odd (odds L r)
  have hb : iter L r % 2 < 2 := Nat.mod_lt _ (by decide)
  have h4 : (iter L r + 3 ^ odds L r) % 2 = 1 - iter L r % 2 := by omega
  rw [h4] at h2
  rw [h1, h2]
  simp only [decide_eq_true_eq]
  generalize odds L r = a
  generalize iter L r % 2 = b at hb
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with hb' | hb' <;> subst hb' <;> simp <;> repeat' split <;> omega

/-- Residues modulo `2^L` with at least `j` odd steps among the first `L`. -/
theorem word_count (L : Nat) : ∀ j : Nat,
    count (fun y => decide (j ≤ odds L y)) (2 ^ L) = atLeast L j := by
  induction L with
  | zero =>
    intro j
    cases j with
    | zero => simp [count, atLeast, odds]
    | succ j => simp [count, atLeast, odds]
  | succ L ih =>
    intro j
    cases j with
    | zero =>
      rw [atLeast_zero]
      exact count_true _ _ (by intro r _; simp)
    | succ j =>
      have e : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      rw [e, count_add]
      rw [count_pair _ _ (fun y => decide (j + 1 ≤ odds L y)) (fun y => decide (j ≤ odds L y))
        (2 ^ L) (fun r _ => pair_lift L j r)]
      rw [ih (j + 1), ih j]
      simp [atLeast]

theorem block_count (L j : Nat) :
    count (fun r => decide (j ≤ odds L (r + 2 ^ L))) (2 ^ L) = atLeast L j := by
  rw [← word_count L j]
  apply count_congr
  intro r _
  have h := (shift L r 1).1
  rw [Nat.mul_one] at h
  simp [h]

theorem inc_bound (l : List Nat) (a b : Nat) (hl : l.Pairwise (· < ·))
    (hm : ∀ y, y ∈ l → a ≤ y ∧ y ≤ b) : l.length ≤ b + 1 - a := by
  cases l with
  | nil => simp
  | cons y t =>
    obtain ⟨y', hmem, hle⟩ := span t y hl
    have g1 := hm y (by simp)
    have g2 := hm y' hmem
    simp only [List.length_cons]
    omega

theorem length_zero (l : List Nat) (h : ∀ y, y ∈ l → False) : l.length = 0 := by
  cases l with
  | nil => rfl
  | cons y t => exact absurd (by simp) (h y)

/-- A strictly increasing list inside `[a, a + n)` is no longer than the count there. -/
theorem inc_count (p : Nat → Bool) (a : Nat) : ∀ (n : Nat) (l : List Nat),
    l.Pairwise (· < ·) → (∀ y, y ∈ l → a ≤ y ∧ y < a + n ∧ p y = true) →
    l.length ≤ count (fun r => p (r + a)) n := by
  intro n
  induction n with
  | zero =>
    intro l _ hm
    have := length_zero l (by intro y hy; have := hm y hy; omega)
    omega
  | succ n ih =>
    intro l hl hm
    have hs := filter_split (fun y => decide (y < a + n)) l
    have h1 : (l.filter (fun y => decide (y < a + n))).length
        ≤ count (fun r => p (r + a)) n := by
      apply ih
      · exact List.Pairwise.sublist List.filter_sublist hl
      · intro y hy
        have h := List.mem_filter.mp hy
        have g := hm y h.1
        have h2 : y < a + n := by simpa using h.2
        exact ⟨g.1, h2, g.2.2⟩
    have hp2 : (l.filter (fun y => !decide (y < a + n))).Pairwise (· < ·) :=
      List.Pairwise.sublist List.filter_sublist hl
    have hm2 : ∀ y, y ∈ l.filter (fun y => !decide (y < a + n)) → y = n + a ∧ p y = true := by
      intro y hy
      have h := List.mem_filter.mp hy
      have g := hm y h.1
      have h2 : ¬ y < a + n := by simpa using h.2
      exact ⟨by omega, g.2.2⟩
    have h2 : (l.filter (fun y => !decide (y < a + n))).length
        ≤ (if p (n + a) then 1 else 0) := by
      by_cases hp : p (n + a) = true
      · rw [if_pos hp]
        have := inc_bound _ (n + a) (n + a) hp2 (by
          intro y hy
          have := (hm2 y hy).1
          omega)
        omega
      · rw [if_neg hp]
        have := length_zero _ (by
          intro y hy
          have g := hm2 y hy
          rw [g.1] at g
          exact hp g.2)
        omega
    simp only [count]
    omega

/-- The counting half of Lemma 3.1 in the block `[2^L, 2^(L+1))`. -/
theorem block_word_count (L j : Nat) (l : List Nat) (hl : l.Pairwise (· < ·))
    (hm : ∀ y, y ∈ l → 2 ^ L ≤ y ∧ y < 2 * 2 ^ L ∧ j ≤ odds L y) :
    l.length ≤ atLeast L j := by
  have h := inc_count (fun y => decide (j ≤ odds L y)) (2 ^ L) (2 ^ L) l hl (by
    intro y hy
    have g := hm y hy
    exact ⟨g.1, by omega, by simpa using g.2.2⟩)
  exact Nat.le_trans h (Nat.le_of_eq (block_count L j))

/-! ### The chain of stages -/

theorem two_pow_pred (σ : Nat) (h : 1 ≤ σ) : 2 * 2 ^ (σ - 1) = 2 ^ σ := by
  cases σ with
  | zero => omega
  | succ n =>
    have e : n + 1 - 1 = n := by omega
    rw [e, Nat.pow_succ, Nat.mul_comm]

theorem pow_lt_pow_two (a b : Nat) (h : a < b) : 2 * 2 ^ a ≤ 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ] at h1
  omega

theorem lt_pow3 (k : Nat) : k < 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem iter_add (a : Nat) : ∀ b x : Nat, iter (a + b) x = iter b (iter a x) := by
  induction a with
  | zero => intro b x; simp [iter]
  | succ a ih =>
    intro b x
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    exact ih b (T x)

theorem iter_succ_last (v x : Nat) : iter (v + 1) x = T (iter v x) := by
  rw [iter_add v 1 x]
  rfl

/-- First time below `h` within `n` steps (`n` if there is none). -/
def fp (h : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x < h then 0 else 1 + fp h n (T x)

theorem fp_floor (h : Nat) : ∀ n x i : Nat, i < fp h n x → h ≤ iter i x := by
  intro n
  induction n with
  | zero => intro x i hi; simp [fp] at hi
  | succ n ih =>
    intro x i hi
    by_cases hx : x < h
    · simp [fp, hx] at hi
    · simp only [fp, hx, if_false] at hi
      cases i with
      | zero => simp only [iter]; omega
      | succ i => exact ih (T x) i (by omega)

theorem fp_hit (h : Nat) : ∀ n x : Nat, fp h n x < n → iter (fp h n x) x < h := by
  intro n
  induction n with
  | zero => intro x hlt; omega
  | succ n ih =>
    intro x hlt
    by_cases hx : x < h
    · simp [fp, hx, iter]
    · simp only [fp, hx, if_false] at hlt ⊢
      have h1 := ih (T x) (by omega)
      rw [Nat.add_comm]
      exact h1

theorem fp_min (h : Nat) : ∀ n x m : Nat, m < n → iter m x < h → fp h n x ≤ m := by
  intro n
  induction n with
  | zero => intro x m hm _; omega
  | succ n ih =>
    intro x m hm hlt
    by_cases hx : x < h
    · simp [fp, hx]
    · simp only [fp, hx, if_false]
      cases m with
      | zero => simp only [iter] at hlt; omega
      | succ m =>
        have h1 := ih (T x) m (by omega) hlt
        omega

theorem fp_lt (h n x : Nat) (hx : x < h) : fp h (n + 1) x = 0 := by simp [fp, hx]

/-- A first passage from above lands in the upper half below the threshold. -/
theorem fp_location (h n x : Nat) (hx : h ≤ x) (hf : fp h n x < n) :
    h ≤ 2 * iter (fp h n x) x := by
  have hhit := fp_hit h n x hf
  cases hu : fp h n x with
  | zero =>
    rw [hu] at hhit
    simp only [iter] at hhit
    omega
  | succ v =>
    have hfl := fp_floor h n x v (by omega)
    rw [iter_succ_last]
    have h2 := half_le_T (iter v x)
    omega

theorem exists_below (h : Nat) (f : Nat → Nat) : ∀ L : Nat,
    ¬ (∀ i, i ≤ L → h ≤ f i) → ∃ i, i ≤ L ∧ f i < h := by
  intro L
  induction L with
  | zero =>
    intro hn
    refine ⟨0, Nat.le_refl 0, ?_⟩
    apply Nat.lt_of_not_le
    intro hle
    apply hn
    intro i hi
    have e : i = 0 := by omega
    rw [e]; exact hle
  | succ L ih =>
    intro hn
    by_cases hlast : h ≤ f (L + 1)
    · have hn' : ¬ (∀ i, i ≤ L → h ≤ f i) := by
        intro hall
        apply hn
        intro i hi
        by_cases hi' : i ≤ L
        · exact hall i hi'
        · have e : i = L + 1 := by omega
          rw [e]; exact hlast
      obtain ⟨i, hi, hfi⟩ := ih hn'
      exact ⟨i, by omega, hfi⟩
    · exact ⟨L + 1, Nat.le_refl _, by omega⟩

/-- Time allowed for a list of stages `(σ, k)`: the sum of `σ - 1`. -/
def total : List (Nat × Nat) → Nat
  | [] => 0
  | p :: r => (p.1 - 1) + total r

/-- The scale after a stage: that of the next stage, or the bottom scale. -/
def nextScale (bottom : Nat) : List (Nat × Nat) → Nat
  | [] => bottom
  | p :: _ => p.1

/-- A chain of stages `(σ, k)` that ends at `bottom`: scales decrease and
    `3^(k+1)` is at most the next height. -/
def valid (bottom : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: r => 1 ≤ p.1 ∧ nextScale bottom r < p.1 ∧ 3 * 3 ^ p.2 ≤ 2 ^ nextScale bottom r
      ∧ valid bottom r

/-- The start passes below `2^σ` by time `N`, at a location with more than
    `k` odd steps among its first `σ - 1`. -/
def bad (N : Nat) (p : Nat × Nat) (x : Nat) : Bool :=
  decide (fp (2 ^ p.1) (N + 1) x ≤ N)
    && decide (p.2 < odds (p.1 - 1) (iter (fp (2 ^ p.1) (N + 1) x) x))

/-- One stage: a passage location that is not bad leads below the next height. -/
theorem stage_step (N x σ k σ' t : Nat) (hσ : 1 ≤ σ) (hk3 : 3 * 3 ^ k ≤ 2 ^ σ')
    (hu : fp (2 ^ σ) (N + 1) x ≤ t) (htN : t + (σ - 1) ≤ N)
    (hb : ¬ k < odds (σ - 1) (iter (fp (2 ^ σ) (N + 1) x) x)) :
    ∃ m, m ≤ t + (σ - 1) ∧ iter m x < 2 ^ σ' := by
  have hlt : fp (2 ^ σ) (N + 1) x < N + 1 := by omega
  have hy := fp_hit (2 ^ σ) (N + 1) x hlt
  have hk : odds (σ - 1) (iter (fp (2 ^ σ) (N + 1) x) x) ≤ k := by omega
  have hkh : k ≤ 2 ^ σ' := by
    have h3 := lt_pow3 k
    omega
  have hneg := stage_descent (2 ^ σ') (σ - 1) k (iter (fp (2 ^ σ) (N + 1) x) x)
    (Nat.pow_pos (by decide)) hkh hk (by rw [two_pow_pred σ hσ]; exact hy) hk3
  obtain ⟨i, hi, hlt'⟩ := exists_below (2 ^ σ')
    (fun i => iter i (iter (fp (2 ^ σ) (N + 1) x) x)) (σ - 1) hneg
  refine ⟨fp (2 ^ σ) (N + 1) x + i, by omega, ?_⟩
  rw [iter_add]
  exact hlt'

/-- A start that stays at least `2^bottom` through time `N` is bad at some stage. -/
theorem chain_orbit (bottom N x : Nat) (hsurv : ∀ i, i ≤ N → 2 ^ bottom ≤ iter i x) :
    ∀ (r : List (Nat × Nat)) (p : Nat × Nat) (t : Nat),
    valid bottom (p :: r) → t + total (p :: r) ≤ N →
    fp (2 ^ p.1) (N + 1) x ≤ t →
    2 ^ p.1 ≤ 2 * x →
    ∃ q, q ∈ p :: r ∧ bad N q x = true := by
  intro r
  induction r with
  | nil =>
    intro p t hv ht hu hx2
    have hv' : 1 ≤ p.1 ∧ bottom < p.1 ∧ 3 * 3 ^ p.2 ≤ 2 ^ bottom ∧ True := hv
    have ht' : t + ((p.1 - 1) + 0) ≤ N := ht
    by_cases hb : p.2 < odds (p.1 - 1) (iter (fp (2 ^ p.1) (N + 1) x) x)
    · refine ⟨p, by simp, ?_⟩
      simp only [bad, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hb⟩
    · obtain ⟨m, hm, hlt⟩ := stage_step N x p.1 p.2 bottom t hv'.1 hv'.2.2.1 hu (by omega) hb
      have := hsurv m (by omega)
      omega
  | cons p' r' ih =>
    intro p t hv ht hu hx2
    have hv' : 1 ≤ p.1 ∧ p'.1 < p.1 ∧ 3 * 3 ^ p.2 ≤ 2 ^ p'.1 ∧ valid bottom (p' :: r') := hv
    have ht' : t + ((p.1 - 1) + total (p' :: r')) ≤ N := ht
    by_cases hb : p.2 < odds (p.1 - 1) (iter (fp (2 ^ p.1) (N + 1) x) x)
    · refine ⟨p, by simp, ?_⟩
      simp only [bad, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hb⟩
    · obtain ⟨m, hm, hlt⟩ := stage_step N x p.1 p.2 p'.1 t hv'.1 hv'.2.2.1 hu (by omega) hb
      have hpow := pow_lt_pow_two p'.1 p.1 hv'.2.1
      have hmin := fp_min (2 ^ p'.1) (N + 1) x m (by omega) hlt
      obtain ⟨q, hq, hbq⟩ := ih p' (t + (p.1 - 1)) hv'.2.2.2 (by omega) (by omega) (by omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, hbq⟩

/-- A sum over the stages. -/
def sumOver (c : Nat × Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => c p + sumOver c ps

theorem union_bound (f : Nat × Nat → Nat → Bool) (c : Nat × Nat → Nat) :
    ∀ (ps : List (Nat × Nat)) (l : List Nat),
    (∀ x, x ∈ l → ∃ q, q ∈ ps ∧ f q x = true) →
    (∀ q, q ∈ ps → (l.filter (f q)).length ≤ c q) →
    l.length ≤ sumOver c ps := by
  intro ps
  induction ps with
  | nil =>
    intro l hex _
    have h0 := length_zero l (by
      intro x hx
      obtain ⟨q, hq, _⟩ := hex x hx
      simp at hq)
    omega
  | cons p ps ih =>
    intro l hex hc
    have h1 := hc p (by simp)
    have h2 : (l.filter (fun x => !f p x)).length ≤ sumOver c ps := by
      apply ih
      · intro x hx
        have hm := List.mem_filter.mp hx
        have hfp : f p x = false := by simpa using hm.2
        obtain ⟨q, hq, hfq⟩ := hex x hm.1
        rcases List.mem_cons.mp hq with h | h
        · rw [h, hfp] at hfq
          exact absurd hfq (by simp)
        · exact ⟨q, h, hfq⟩
      · intro q hq
        exact Nat.le_trans (filter_filter_le _ _ l) (hc q (List.mem_cons_of_mem _ hq))
    have h3 := filter_split (f p) l
    show l.length ≤ c p + sumOver c ps
    omega

/-- The bound of Lemma 2.3 for one stage, with the count of bad locations. -/
def cost (s N : Nat) (p : Nat × Nat) : Nat :=
  (N * (atLeast (p.1 - 1) (p.2 + 1) * (2 * 2 ^ p.1 + N * 2 ^ s))) / (2 * 2 ^ p.1)

/-- The bad passage locations at one scale. -/
def badList (p : Nat × Nat) : List Nat :=
  (List.range (2 ^ p.1)).filter
    (fun y => decide (2 ^ (p.1 - 1) ≤ y) && decide (p.2 < odds (p.1 - 1) y))

theorem badList_length (p : Nat × Nat) (h : 1 ≤ p.1) :
    (badList p).length ≤ atLeast (p.1 - 1) (p.2 + 1) := by
  apply block_word_count
  · exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
  · intro y hy
    have hm := List.mem_filter.mp hy
    have hr : y < 2 ^ p.1 := List.mem_range.mp hm.1
    have hc : 2 ^ (p.1 - 1) ≤ y ∧ p.2 < odds (p.1 - 1) y := by simpa using hm.2
    have e := two_pow_pred p.1 h
    exact ⟨hc.1, by omega, by omega⟩

/-- Starts of a block that are bad at one later stage. -/
theorem stage_count (s N : Nat) (p : Nat × Nat) (l : List Nat)
    (h1 : 1 ≤ p.1) (hlt : p.1 < s) (hN : N ≤ 2 ^ p.1) (hl : l.Pairwise (· < ·))
    (hx : ∀ x, x ∈ l → x < 2 ^ s ∧ 2 ^ s ≤ 2 * x) :
    (l.filter (bad N p)).length ≤ cost s N p := by
  have hpos : 0 < 2 * 2 ^ p.1 := by
    have h2 : 0 < 2 ^ p.1 := Nat.pow_pos (by decide)
    omega
  have key := transfer_count s p.1 N (badList p) (l.filter (bad N p))
    (fun x => fp (2 ^ p.1) (N + 1) x) (fun x => iter (fp (2 ^ p.1) (N + 1) x) x) hN
    (List.Pairwise.sublist List.filter_sublist hl)
    (by intro x hxf; exact hx x (List.mem_filter.mp hxf).1)
    (by
      intro x hxf
      have hm := List.mem_filter.mp hxf
      have hb : fp (2 ^ p.1) (N + 1) x ≤ N
          ∧ p.2 < odds (p.1 - 1) (iter (fp (2 ^ p.1) (N + 1) x) x) := by
        simpa [bad] using hm.2
      have hxx := hx x hm.1
      have hpow := pow_lt_pow_two p.1 s hlt
      have hge : 2 ^ p.1 ≤ x := by omega
      have hf : fp (2 ^ p.1) (N + 1) x < N + 1 := by omega
      have hhit := fp_hit (2 ^ p.1) (N + 1) x hf
      have hloc := fp_location (2 ^ p.1) (N + 1) x hge hf
      have hpos1 : 1 ≤ fp (2 ^ p.1) (N + 1) x := by
        cases hu : fp (2 ^ p.1) (N + 1) x with
        | zero =>
          rw [hu] at hhit
          simp only [iter] at hhit
          omega
        | succ v => omega
      have e := two_pow_pred p.1 h1
      refine ⟨hpos1, hb.1, fun i hi => fp_floor _ _ x i hi, rfl, ?_⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hhit, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hb.2⟩)
  have hA := badList_length p h1
  have key2 : (l.filter (bad N p)).length * (2 * 2 ^ p.1)
      ≤ N * (atLeast (p.1 - 1) (p.2 + 1) * (2 * 2 ^ p.1 + N * 2 ^ s)) := by
    have m1 : N * ((badList p).length * (2 * 2 ^ p.1 + N * 2 ^ s))
        ≤ N * (atLeast (p.1 - 1) (p.2 + 1) * (2 * 2 ^ p.1 + N * 2 ^ s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    have m2 : (l.filter (bad N p)).length * (2 * 2 ^ p.1)
        = 2 * 2 ^ p.1 * (l.filter (bad N p)).length := Nat.mul_comm _ _
    omega
  exact (Nat.le_div_iff_mul_le hpos).mpr key2

theorem valid_scales (bottom : Nat) : ∀ (r : List (Nat × Nat)) (p : Nat × Nat),
    valid bottom (p :: r) → ∀ q, q ∈ r → 1 ≤ q.1 ∧ q.1 < p.1 := by
  intro r
  induction r with
  | nil => intro p _ q hq; simp at hq
  | cons p' r' ih =>
    intro p hv q hq
    have hv' : 1 ≤ p.1 ∧ p'.1 < p.1 ∧ 3 * 3 ^ p.2 ≤ 2 ^ p'.1 ∧ valid bottom (p' :: r') := hv
    have hv'' : 1 ≤ p'.1 ∧ nextScale bottom r' < p'.1
        ∧ 3 * 3 ^ p'.2 ≤ 2 ^ nextScale bottom r' ∧ valid bottom r' := hv'.2.2.2
    rcases List.mem_cons.mp hq with h | h
    · rw [h]; exact ⟨hv''.1, hv'.2.1⟩
    · have h3 := ih p' hv'.2.2.2 q h
      omega

/-- Proposition 4.1 as a count.  A strictly increasing list of starts in
    `[2^(s-1), 2^s)` that stay at least `2^bottom` through time `N` has at most
    `atLeast (s-1) (k0+1) + Σ cost` members, the sum over the later stages. -/
theorem chain_count (s k0 bottom N : Nat) (r : List (Nat × Nat)) (l : List Nat)
    (hv : valid bottom ((s, k0) :: r)) (ht : total ((s, k0) :: r) ≤ N)
    (hN : ∀ q, q ∈ r → N ≤ 2 ^ q.1) (hl : l.Pairwise (· < ·))
    (hx : ∀ x, x ∈ l → x < 2 ^ s ∧ 2 ^ s ≤ 2 * x ∧ ∀ i, i ≤ N → 2 ^ bottom ≤ iter i x) :
    l.length ≤ atLeast (s - 1) (k0 + 1) + sumOver (cost s N) r := by
  have hs : 1 ≤ s := hv.1
  have hsplit := filter_split (bad N (s, k0)) l
  have htop : (l.filter (bad N (s, k0))).length ≤ atLeast (s - 1) (k0 + 1) := by
    apply block_word_count
    · exact List.Pairwise.sublist List.filter_sublist hl
    · intro x hxf
      have hm := List.mem_filter.mp hxf
      have hxx := hx x hm.1
      have hfp : fp (2 ^ s) (N + 1) x = 0 := fp_lt _ _ _ hxx.1
      have hb : fp (2 ^ s) (N + 1) x ≤ N
          ∧ k0 < odds (s - 1) (iter (fp (2 ^ s) (N + 1) x) x) := by
        simpa [bad] using hm.2
      rw [hfp] at hb
      have hb2 : k0 < odds (s - 1) x := hb.2
      have e := two_pow_pred s hs
      exact ⟨by omega, by omega, by omega⟩
  have hrest : (l.filter (fun x => !bad N (s, k0) x)).length ≤ sumOver (cost s N) r := by
    apply union_bound (bad N) (cost s N) r
    · intro x hxf
      have hm := List.mem_filter.mp hxf
      have hnb : bad N (s, k0) x = false := by simpa using hm.2
      have hxx := hx x hm.1
      have hfp : fp (2 ^ s) (N + 1) x = 0 := fp_lt _ _ _ hxx.1
      obtain ⟨q, hq, hbq⟩ := chain_orbit bottom N x hxx.2.2 r (s, k0) 0 hv (by omega)
        (by show fp (2 ^ s) (N + 1) x ≤ 0; omega) hxx.2.1
      rcases List.mem_cons.mp hq with h | h
      · rw [h, hnb] at hbq
        exact absurd hbq (by simp)
      · exact ⟨q, h, hbq⟩
    · intro q hq
      have hsc := valid_scales bottom r (s, k0) hv q hq
      have h4 := stage_count s N q l hsc.1 hsc.2 (hN q hq) hl
        (fun x hxl => ⟨(hx x hxl).1, (hx x hxl).2.1⟩)
      exact Nat.le_trans (filter_filter_le _ _ l) h4
  omega

/-! ### An explicit tail bound and an explicit chain -/

theorem atLeast_gt (L : Nat) : ∀ j : Nat, L < j → atLeast L j = 0 := by
  induction L with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => simp [atLeast]
  | succ L ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      have h1 := ih (j + 1) (by omega)
      have h2 := ih j (by omega)
      simp [atLeast, h1, h2]

theorem atLeast_succ_le (L : Nat) : ∀ j : Nat, atLeast L (j + 1) ≤ atLeast L j := by
  induction L with
  | zero => intro j; simp [atLeast]
  | succ L ih =>
    intro j
    cases j with
    | zero =>
      have h1 := ih 0
      have h2 := atLeast_zero L
      have h3 := atLeast_zero (L + 1)
      have e : atLeast (L + 1) (0 + 1) = atLeast L (0 + 1) + atLeast L 0 := rfl
      have e2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      have e1 : atLeast (L + 1) (j + 1 + 1) = atLeast L (j + 1 + 1) + atLeast L (j + 1) := rfl
      have e2 : atLeast (L + 1) (j + 1) = atLeast L (j + 1) + atLeast L j := rfl
      omega

theorem atLeast_mono (L j : Nat) : ∀ d : Nat, atLeast L (j + d) ≤ atLeast L j := by
  intro d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (atLeast_succ_le L (j + d)) ih

/-- Chernoff's bound on the Pascal recursion: for `q ≤ p` and `i + j = L`,
    `atLeast L j * p^j * q^i ≤ (p + q)^L`. -/
theorem chernoff (p q : Nat) (hq : q ≤ p) : ∀ L j i : Nat, i + j = L →
    atLeast L j * (p ^ j * q ^ i) ≤ (p + q) ^ L := by
  intro L
  induction L with
  | zero =>
    intro j i h
    have hj : j = 0 := by omega
    have hi : i = 0 := by omega
    subst hj; subst hi
    simp [atLeast]
  | succ L ih =>
    intro j i h
    cases j with
    | zero =>
      have hi : i = L + 1 := by omega
      subst hi
      rw [atLeast_zero]
      have e : 2 ^ (L + 1) * (p ^ 0 * q ^ (L + 1)) = (2 * q) ^ (L + 1) := by
        rw [Nat.mul_pow]; simp
      rw [e]
      exact Nat.pow_le_pow_left (by omega) _
    | succ j =>
      have e0 : atLeast (L + 1) (j + 1) = atLeast L (j + 1) + atLeast L j := rfl
      have h2 := ih j i (by omega)
      have t2 : atLeast L j * (p ^ (j + 1) * q ^ i) ≤ p * (p + q) ^ L := by
        calc atLeast L j * (p ^ (j + 1) * q ^ i)
            = p * (atLeast L j * (p ^ j * q ^ i)) := by rw [Nat.pow_succ]; ac_rfl
          _ ≤ p * (p + q) ^ L := Nat.mul_le_mul_left _ h2
      have t1 : atLeast L (j + 1) * (p ^ (j + 1) * q ^ i) ≤ q * (p + q) ^ L := by
        cases i with
        | zero =>
          have hz := atLeast_gt L (j + 1) (by omega)
          rw [hz]; simp
        | succ i =>
          have h1 := ih (j + 1) i (by omega)
          calc atLeast L (j + 1) * (p ^ (j + 1) * q ^ (i + 1))
              = q * (atLeast L (j + 1) * (p ^ (j + 1) * q ^ i)) := by
                rw [Nat.pow_succ q i]; ac_rfl
            _ ≤ q * (p + q) ^ L := Nat.mul_le_mul_left _ h1
      have e1 : (p + q) ^ (L + 1) = p * (p + q) ^ L + q * (p + q) ^ L := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
      rw [e0, Nat.add_mul, e1]
      omega

/-- The tail at three fifths: `atLeast L (3L/5 + 1) ≤ 3 * 2^L * (3125/3456)^(L/5)`. -/
theorem tail_three_fifths (L : Nat) :
    atLeast L (3 * L / 5 + 1) * 3456 ^ (L / 5) ≤ 3 * 2 ^ L * 3125 ^ (L / 5) := by
  have hmono : atLeast L (3 * L / 5 + 1) ≤ atLeast L (3 * (L / 5)) := by
    have e : 3 * L / 5 + 1 = 3 * (L / 5) + (3 * L / 5 + 1 - 3 * (L / 5)) := by omega
    rw [e]
    exact atLeast_mono L _ _
  have hc := chernoff 3 2 (by decide) L (3 * (L / 5)) (L - 3 * (L / 5)) (by omega)
  generalize hn : L / 5 = n at hmono hc ⊢
  have hr : L % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize hrr : L % 5 = r at hr
  have hL : L = 5 * n + r := by omega
  subst hL
  have ei : 5 * n + r - 3 * n = 2 * n + r := by omega
  rw [ei] at hc
  have e3456 : 3456 ^ n = 2 ^ (7 * n) * 3 ^ (3 * n) := by
    have : (3456 : Nat) = 2 ^ 7 * 3 ^ 3 := by decide
    rw [this, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have e3125 : 3125 ^ n = 5 ^ (5 * n) := by
    have : (3125 : Nat) = 5 ^ 5 := by decide
    rw [this, ← Nat.pow_mul]
  have hsmall : 5 ^ r ≤ 3 * 4 ^ r := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h <;> decide
  -- multiply through by 2^r and cancel
  have key : (atLeast (5 * n + r) (3 * n) * 3456 ^ n) * 2 ^ r
      ≤ (3 * 2 ^ (5 * n + r) * 3125 ^ n) * 2 ^ r := by
    calc (atLeast (5 * n + r) (3 * n) * 3456 ^ n) * 2 ^ r
        = (atLeast (5 * n + r) (3 * n) * (3 ^ (3 * n) * 2 ^ (2 * n + r))) * 2 ^ (5 * n) := by
          have e1 : 2 ^ (7 * n) * 2 ^ r = 2 ^ (2 * n + r) * 2 ^ (5 * n) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            have : 7 * n + r = 2 * n + r + 5 * n := by omega
            rw [this]
          rw [e3456]
          calc atLeast (5 * n + r) (3 * n) * (2 ^ (7 * n) * 3 ^ (3 * n)) * 2 ^ r
              = atLeast (5 * n + r) (3 * n) * 3 ^ (3 * n) * (2 ^ (7 * n) * 2 ^ r) := by ac_rfl
            _ = atLeast (5 * n + r) (3 * n) * 3 ^ (3 * n) * (2 ^ (2 * n + r) * 2 ^ (5 * n)) := by
                rw [e1]
            _ = _ := by ac_rfl
      _ ≤ 5 ^ (5 * n + r) * 2 ^ (5 * n) := Nat.mul_le_mul_right _ hc
      _ = 5 ^ (5 * n) * 2 ^ (5 * n) * 5 ^ r := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 5 ^ (5 * n) * 2 ^ (5 * n) * (3 * 4 ^ r) := Nat.mul_le_mul_left _ hsmall
      _ = (3 * 2 ^ (5 * n + r) * 3125 ^ n) * 2 ^ r := by
          have e4 : (4 : Nat) ^ r = 2 ^ r * 2 ^ r := by
            have : (4 : Nat) = 2 * 2 := by decide
            rw [this, Nat.mul_pow]
          rw [e3125, e4, Nat.pow_add]
          ac_rfl
  have key2 := Nat.le_of_mul_le_mul_right key (Nat.pow_pos (by decide))
  exact Nat.le_trans (Nat.mul_le_mul_right _ hmono) key2

/-- The same tail with any smaller exponent. -/
theorem tail_rate (L M : Nat) (hM : M ≤ L / 5) :
    atLeast L (3 * L / 5 + 1) * 3456 ^ M ≤ 3 * 2 ^ L * 3125 ^ M := by
  have h := tail_three_fifths L
  obtain ⟨d, hd⟩ : ∃ d, L / 5 = M + d := ⟨L / 5 - M, by omega⟩
  rw [hd, Nat.pow_add, Nat.pow_add] at h
  have hle : (3125 : Nat) ^ d ≤ 3456 ^ d := Nat.pow_le_pow_left (by decide) d
  have key : (atLeast L (3 * L / 5 + 1) * 3456 ^ M) * 3456 ^ d
      ≤ (3 * 2 ^ L * 3125 ^ M) * 3456 ^ d := by
    calc (atLeast L (3 * L / 5 + 1) * 3456 ^ M) * 3456 ^ d
        = atLeast L (3 * L / 5 + 1) * (3456 ^ M * 3456 ^ d) := by ac_rfl
      _ ≤ 3 * 2 ^ L * (3125 ^ M * 3125 ^ d) := h
      _ = (3 * 2 ^ L * 3125 ^ M) * 3125 ^ d := by ac_rfl
      _ ≤ (3 * 2 ^ L * 3125 ^ M) * 3456 ^ d := Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right key (Nat.pow_pos (by decide))

/-- `3^j ≤ 2^⌈8j/5⌉`, from `3^5 ≤ 2^8`. -/
theorem pow3_le_aux : ∀ n r : Nat, r < 5 → 3 ^ (5 * n + r) ≤ 2 ^ ((8 * (5 * n + r) + 4) / 5) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h <;> decide
  | succ n ih =>
    intro r hr
    have h := ih r hr
    have e1 : 5 * (n + 1) + r = (5 * n + r) + 5 := by omega
    have e2 : (8 * (5 * n + r + 5) + 4) / 5 = (8 * (5 * n + r) + 4) / 5 + 8 := by omega
    have e3 : 3 ^ (5 * n + r + 5) = 3 ^ (5 * n + r) * 3 ^ 5 := Nat.pow_add _ _ _
    have e4 : 2 ^ ((8 * (5 * n + r) + 4) / 5 + 8)
        = 2 ^ ((8 * (5 * n + r) + 4) / 5) * 2 ^ 8 := Nat.pow_add _ _ _
    rw [e1, e2, e3, e4]
    exact Nat.mul_le_mul h (by decide)

theorem pow3_le (j : Nat) : 3 ^ j ≤ 2 ^ ((8 * j + 4) / 5) := by
  have h := pow3_le_aux (j / 5) (j % 5) (Nat.mod_lt _ (by decide))
  have e : 5 * (j / 5) + j % 5 = j := by omega
  rw [e] at h
  exact h

/-- The scale after a stage at scale `σ` with `k = ⌊3(σ-1)/5⌋`. -/
def nxt (σ : Nat) : Nat := (8 * (3 * (σ - 1) / 5 + 1) + 4) / 5

theorem stage_ok (σ : Nat) : 3 * 3 ^ (3 * (σ - 1) / 5) ≤ 2 ^ nxt σ := by
  have h := pow3_le (3 * (σ - 1) / 5 + 1)
  rw [Nat.pow_succ] at h
  unfold nxt
  omega

theorem nxt_lt (σ : Nat) (h : 37 ≤ σ) : nxt σ < σ := by
  unfold nxt
  omega

theorem nxt_bound (σ : Nat) (h : 1 ≤ σ) : 25 * nxt σ ≤ 24 * σ + 36 := by
  unfold nxt
  omega

/-- The chain of the explicit theorem: stages `(σ, ⌊3(σ-1)/5⌋)` followed by
    the scale `nxt σ`, while `σ > m`. -/
def chain (m : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, σ => if σ ≤ m then [] else (σ, 3 * (σ - 1) / 5) :: chain m fuel (nxt σ)

/-- The scale at which that chain stops. -/
def bottomOf (m : Nat) : Nat → Nat → Nat
  | 0, σ => σ
  | fuel + 1, σ => if σ ≤ m then σ else bottomOf m fuel (nxt σ)

theorem chain_next (m : Nat) (fuel σ : Nat) :
    nextScale (bottomOf m fuel σ) (chain m fuel σ) = σ := by
  cases fuel with
  | zero => simp [chain, bottomOf, nextScale]
  | succ fuel =>
    by_cases h : σ ≤ m
    · simp [chain, bottomOf, nextScale, h]
    · simp [chain, nextScale, h]

theorem chain_valid (m : Nat) (hm : 36 ≤ m) : ∀ fuel σ : Nat,
    valid (bottomOf m fuel σ) (chain m fuel σ) := by
  intro fuel
  induction fuel with
  | zero => intro σ; simp [chain, valid]
  | succ fuel ih =>
    intro σ
    by_cases h : σ ≤ m
    · simp [chain, valid, h]
    · have e1 : chain m (fuel + 1) σ = (σ, 3 * (σ - 1) / 5) :: chain m fuel (nxt σ) := by
        simp [chain, h]
      have e2 : bottomOf m (fuel + 1) σ = bottomOf m fuel (nxt σ) := by simp [bottomOf, h]
      rw [e1, e2]
      show 1 ≤ σ ∧ nextScale (bottomOf m fuel (nxt σ)) (chain m fuel (nxt σ)) < σ
        ∧ 3 * 3 ^ (3 * (σ - 1) / 5)
          ≤ 2 ^ nextScale (bottomOf m fuel (nxt σ)) (chain m fuel (nxt σ))
        ∧ valid (bottomOf m fuel (nxt σ)) (chain m fuel (nxt σ))
      rw [chain_next]
      exact ⟨by omega, nxt_lt σ (by omega), stage_ok σ, ih (nxt σ)⟩

theorem bottomOf_le (m : Nat) (hm : 36 ≤ m) : ∀ fuel σ : Nat,
    σ ≤ m + fuel → bottomOf m fuel σ ≤ m := by
  intro fuel
  induction fuel with
  | zero => intro σ h; simp only [bottomOf]; omega
  | succ fuel ih =>
    intro σ h
    by_cases hσ : σ ≤ m
    · simp [bottomOf, hσ]
    · have e : bottomOf m (fuel + 1) σ = bottomOf m fuel (nxt σ) := by simp [bottomOf, hσ]
      rw [e]
      have h2 := nxt_lt σ (by omega)
      exact ih (nxt σ) (by omega)

theorem chain_total (m : Nat) (hm : 70 ≤ m) : ∀ fuel σ : Nat,
    total (chain m fuel σ) ≤ 50 * σ := by
  intro fuel
  induction fuel with
  | zero => intro σ; simp [chain, total]
  | succ fuel ih =>
    intro σ
    by_cases h : σ ≤ m
    · simp [chain, total, h]
    · have e1 : chain m (fuel + 1) σ = (σ, 3 * (σ - 1) / 5) :: chain m fuel (nxt σ) := by
        simp [chain, h]
      rw [e1]
      show (σ - 1) + total (chain m fuel (nxt σ)) ≤ 50 * σ
      have h1 := ih (nxt σ)
      have h2 := nxt_bound σ (by omega)
      omega

theorem chain_mem (m : Nat) (hm : 36 ≤ m) : ∀ fuel σ : Nat, ∀ q, q ∈ chain m fuel σ →
    q.2 = 3 * (q.1 - 1) / 5 ∧ m < q.1 ∧ q.1 ≤ σ := by
  intro fuel
  induction fuel with
  | zero => intro σ q hq; simp [chain] at hq
  | succ fuel ih =>
    intro σ q hq
    by_cases h : σ ≤ m
    · simp [chain, h] at hq
    · have e1 : chain m (fuel + 1) σ = (σ, 3 * (σ - 1) / 5) :: chain m fuel (nxt σ) := by
        simp [chain, h]
      rw [e1] at hq
      rcases List.mem_cons.mp hq with hq | hq
      · rw [hq]
        exact ⟨rfl, by omega, Nat.le_refl _⟩
      · have h3 := ih (nxt σ) q hq
        have h4 := nxt_lt σ (by omega)
        exact ⟨h3.1, h3.2.1, by omega⟩

theorem chain_length (m : Nat) (hm : 36 ≤ m) : ∀ fuel σ : Nat,
    (chain m fuel σ).length ≤ σ := by
  intro fuel
  induction fuel with
  | zero => intro σ; simp [chain]
  | succ fuel ih =>
    intro σ
    by_cases h : σ ≤ m
    · simp [chain, h]
    · have e1 : chain m (fuel + 1) σ = (σ, 3 * (σ - 1) / 5) :: chain m fuel (nxt σ) := by
        simp [chain, h]
      rw [e1]
      have h3 := ih (nxt σ)
      have h4 := nxt_lt σ (by omega)
      simp only [List.length_cons]
      omega

/-- One later stage costs at most `(3/2) N^2 2^s (3125/3456)^M`. -/
theorem cost_bound (s N M : Nat) (q : Nat × Nat) (hk : q.2 = 3 * (q.1 - 1) / 5)
    (h1 : 1 ≤ q.1) (hqs : q.1 ≤ s) (hM : M ≤ (q.1 - 1) / 5) (hN : 2 ≤ N) :
    2 * cost s N q * 3456 ^ M ≤ 3 * N ^ 2 * 2 ^ s * 3125 ^ M := by
  have ht := tail_rate (q.1 - 1) M hM
  rw [← hk] at ht
  have hdiv : cost s N q * (2 * 2 ^ q.1)
      ≤ N * (atLeast (q.1 - 1) (q.2 + 1) * (2 * 2 ^ q.1 + N * 2 ^ s)) :=
    Nat.div_mul_le_self _ _
  have e2 := two_pow_pred q.1 h1
  have hpow : 2 ^ q.1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hqs
  have hsum : 2 * 2 ^ q.1 + N * 2 ^ s ≤ 2 * N * 2 ^ s := by
    have h3 : 2 * 2 ^ s ≤ N * 2 ^ s := Nat.mul_le_mul_right _ hN
    have e : 2 * N * 2 ^ s = N * 2 ^ s + N * 2 ^ s := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  generalize atLeast (q.1 - 1) (q.2 + 1) = a at ht hdiv
  generalize cost s N q = c at hdiv
  have key : (2 * c * 3456 ^ M) * 2 ^ q.1 ≤ (3 * N ^ 2 * 2 ^ s * 3125 ^ M) * 2 ^ q.1 := by
    calc (2 * c * 3456 ^ M) * 2 ^ q.1 = (c * (2 * 2 ^ q.1)) * 3456 ^ M := by ac_rfl
      _ ≤ (N * (a * (2 * 2 ^ q.1 + N * 2 ^ s))) * 3456 ^ M := Nat.mul_le_mul_right _ hdiv
      _ ≤ (N * (a * (2 * N * 2 ^ s))) * 3456 ^ M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum))
      _ = (a * 3456 ^ M) * (2 * (N * N) * 2 ^ s) := by ac_rfl
      _ ≤ (3 * 2 ^ (q.1 - 1) * 3125 ^ M) * (2 * (N * N) * 2 ^ s) :=
          Nat.mul_le_mul_right _ ht
      _ = (3 * (N * N) * 2 ^ s * 3125 ^ M) * (2 * 2 ^ (q.1 - 1)) := by ac_rfl
      _ = (3 * N ^ 2 * 2 ^ s * 3125 ^ M) * 2 ^ q.1 := by rw [e2, Nat.pow_two]
  exact Nat.le_of_mul_le_mul_right key (Nat.pow_pos (by decide))

theorem sum_cost_bound (s N M : Nat) (hN : 2 ≤ N) : ∀ r : List (Nat × Nat),
    (∀ q, q ∈ r → q.2 = 3 * (q.1 - 1) / 5 ∧ 1 ≤ q.1 ∧ q.1 ≤ s ∧ M ≤ (q.1 - 1) / 5) →
    2 * sumOver (cost s N) r * 3456 ^ M ≤ r.length * (3 * N ^ 2 * 2 ^ s * 3125 ^ M) := by
  intro r
  induction r with
  | nil => intro _; simp [sumOver]
  | cons q r ih =>
    intro h
    have hq := h q (by simp)
    have h1 := cost_bound s N M q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hN
    have h2 := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have e1 : 2 * sumOver (cost s N) (q :: r) * 3456 ^ M
        = 2 * cost s N q * 3456 ^ M + 2 * sumOver (cost s N) r * 3456 ^ M := by
      show 2 * (cost s N q + sumOver (cost s N) r) * 3456 ^ M = _
      rw [Nat.mul_add, Nat.add_mul]
    have e2 : (q :: r).length * (3 * N ^ 2 * 2 ^ s * 3125 ^ M)
        = (3 * N ^ 2 * 2 ^ s * 3125 ^ M) + r.length * (3 * N ^ 2 * 2 ^ s * 3125 ^ M) := by
      simp only [List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- The explicit theorem in a dyadic block.  For `70 ≤ m < s` and
    `50 s ≤ 2^(m+1)`, the starts `x` in `[2^(s-1), 2^s)` with `T^i(x) ≥ 2^m`
    for all `i ≤ 50 s` number at most
    `(3/2) (1 + s (50 s)^2) 2^s (3125/3456)^⌊m/5⌋`. -/
theorem block_descent (s m : Nat) (l : List Nat) (hm : 70 ≤ m) (hsm : m < s)
    (hN : 50 * s ≤ 2 ^ (m + 1)) (hl : l.Pairwise (· < ·))
    (hx : ∀ x, x ∈ l → x < 2 ^ s ∧ 2 ^ s ≤ 2 * x ∧ ∀ i, i ≤ 50 * s → 2 ^ m ≤ iter i x) :
    2 * l.length * 3456 ^ (m / 5)
      ≤ 3 * (1 + s * (50 * s) ^ 2) * 2 ^ s * 3125 ^ (m / 5) := by
  have hm36 : 36 ≤ m := by omega
  have hsm' : ¬ s ≤ m := by omega
  have e1 : chain m (s + 1) s = (s, 3 * (s - 1) / 5) :: chain m s (nxt s) := by
    simp [chain, hsm']
  have e2 : bottomOf m (s + 1) s = bottomOf m s (nxt s) := by simp [bottomOf, hsm']
  have hv := chain_valid m hm36 (s + 1) s
  rw [e1, e2] at hv
  have ht := chain_total m hm (s + 1) s
  rw [e1] at ht
  have hnx := nxt_lt s (by omega)
  have hbot := bottomOf_le m hm36 s (nxt s) (by omega)
  have hmem := chain_mem m hm36 s (nxt s)
  have hcount := chain_count s (3 * (s - 1) / 5) (bottomOf m s (nxt s)) (50 * s)
    (chain m s (nxt s)) l hv ht
    (by
      intro q hq
      have h3 := (hmem q hq).2.1
      have h4 : 2 ^ (m + 1) ≤ 2 ^ q.1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    hl
    (by
      intro x hxl
      have h3 := hx x hxl
      refine ⟨h3.1, h3.2.1, ?_⟩
      intro i hi
      have h4 : 2 ^ bottomOf m s (nxt s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hbot
      have h5 := h3.2.2 i hi
      omega)
  have htop := tail_rate (s - 1) (m / 5) (by omega)
  have hsum := sum_cost_bound s (50 * s) (m / 5) (by omega) (chain m s (nxt s)) (by
    intro q hq
    have h3 := hmem q hq
    exact ⟨h3.1, by omega, by omega, by omega⟩)
  have hlen := chain_length m hm36 s (nxt s)
  have hcs : (chain m s (nxt s)).length ≤ s := by omega
  have e2pow := two_pow_pred s (by omega)
  generalize 3456 ^ (m / 5) = D at htop hsum ⊢
  generalize 3125 ^ (m / 5) = R at htop hsum ⊢
  generalize atLeast (s - 1) (3 * (s - 1) / 5 + 1) = top at hcount htop
  generalize sumOver (cost s (50 * s)) (chain m s (nxt s)) = S at hcount hsum
  generalize (chain m s (nxt s)).length = c at hsum hcs
  have ea : 2 * (3 * 2 ^ (s - 1) * R) = 3 * 2 ^ s * R := by rw [← e2pow]; ac_rfl
  have eb : 3 * (1 + s * (50 * s) ^ 2) * 2 ^ s * R
      = 3 * 2 ^ s * R + s * (3 * (50 * s) ^ 2 * 2 ^ s * R) := by
    have e0 : 3 * (1 + s * (50 * s) ^ 2) = 3 + s * (3 * (50 * s) ^ 2) := by
      rw [Nat.mul_add, Nat.mul_one]
      congr 1
      ac_rfl
    rw [e0, Nat.add_mul, Nat.add_mul]
    congr 1
    ac_rfl
  calc 2 * l.length * D ≤ 2 * (top + S) * D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)
    _ = 2 * (top * D) + 2 * S * D := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    _ ≤ 2 * (3 * 2 ^ (s - 1) * R) + c * (3 * (50 * s) ^ 2 * 2 ^ s * R) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ htop) hsum
    _ ≤ 2 * (3 * 2 ^ (s - 1) * R) + s * (3 * (50 * s) ^ 2 * 2 ^ s * R) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hcs) _
    _ = 3 * (1 + s * (50 * s) ^ 2) * 2 ^ s * R := by rw [ea, eb]

/-- The explicit theorem for all starts below `2^s`, `s = m + d`.  For
    `m ≥ 70` and `50 s ≤ 2^(m+1)`, the `x < 2^s` with `T^i(x) ≥ 2^m` for all
    `i ≤ 50 s` number at most `3 (1 + s (50 s)^2) 2^s (3125/3456)^⌊m/5⌋`. -/
theorem descent_count (m : Nat) (hm : 70 ≤ m) : ∀ (d : Nat) (l : List Nat),
    50 * (m + d) ≤ 2 ^ (m + 1) → l.Pairwise (· < ·) →
    (∀ x, x ∈ l → x < 2 ^ (m + d) ∧ ∀ i, i ≤ 50 * (m + d) → 2 ^ m ≤ iter i x) →
    l.length * 3456 ^ (m / 5)
      ≤ 3 * (1 + (m + d) * (50 * (m + d)) ^ 2) * 2 ^ (m + d) * 3125 ^ (m / 5) := by
  intro d
  induction d with
  | zero =>
    intro l _ _ hx
    have h0 := length_zero l (by
      intro x hxl
      have h := hx x hxl
      have h2 := h.2 0 (Nat.zero_le _)
      have h3 : x < 2 ^ m := h.1
      have h4 : iter 0 x = x := rfl
      omega)
    rw [h0]
    simp
  | succ d ih =>
    intro l hN hl hx
    have es : m + (d + 1) = (m + d) + 1 := by omega
    have epow : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by rw [es, Nat.pow_succ, Nat.mul_comm]
    have hsplit := filter_split (fun x => decide (x < 2 ^ (m + d))) l
    have hlo := ih (l.filter (fun x => decide (x < 2 ^ (m + d)))) (by omega)
      (List.Pairwise.sublist List.filter_sublist hl)
      (by
        intro x hxf
        have hm' := List.mem_filter.mp hxf
        have h := hx x hm'.1
        have h2 : x < 2 ^ (m + d) := by simpa using hm'.2
        exact ⟨h2, fun i hi => h.2 i (by omega)⟩)
    have hhi := block_descent (m + (d + 1)) m (l.filter (fun x => !decide (x < 2 ^ (m + d))))
      hm (by omega) hN (List.Pairwise.sublist List.filter_sublist hl)
      (by
        intro x hxf
        have hm' := List.mem_filter.mp hxf
        have h := hx x hm'.1
        have h2 : ¬ x < 2 ^ (m + d) := by simpa using hm'.2
        exact ⟨h.1, by omega, h.2⟩)
    have hmono : 1 + (m + d) * (50 * (m + d)) ^ 2
        ≤ 1 + (m + (d + 1)) * (50 * (m + (d + 1))) ^ 2 :=
      Nat.add_le_add_left (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 50 (by omega)) 2)) 1
    generalize 3456 ^ (m / 5) = D at hlo hhi ⊢
    generalize 3125 ^ (m / 5) = R at hlo hhi ⊢
    generalize 1 + (m + d) * (50 * (m + d)) ^ 2 = P0 at hlo hmono
    generalize 1 + (m + (d + 1)) * (50 * (m + (d + 1))) ^ 2 = P1 at hhi hmono ⊢
    generalize (l.filter (fun x => decide (x < 2 ^ (m + d)))).length = a at hsplit hlo
    generalize (l.filter (fun x => !decide (x < 2 ^ (m + d)))).length = b at hsplit hhi
    rw [epow] at hhi ⊢
    have h1 : a * D ≤ 3 * P1 * 2 ^ (m + d) * R :=
      Nat.le_trans hlo (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hmono)))
    have e1 : 3 * P1 * (2 * 2 ^ (m + d)) * R = 2 * (3 * P1 * 2 ^ (m + d) * R) := by ac_rfl
    have e2 : 2 * b * D = 2 * (b * D) := by ac_rfl
    have e3 : l.length * D = a * D + b * D := by rw [hsplit, Nat.add_mul]
    rw [e1] at hhi ⊢
    rw [e2] at hhi
    omega

/-! ### A polylogarithmic threshold -/

theorem pow_ratio (j : Nat) : 2 ^ j * 3125 ^ (7 * j) ≤ 3456 ^ (7 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : 7 * (j + 1) = 7 * j + 7 := by omega
    have base : 2 * 3125 ^ 7 ≤ 3456 ^ 7 := by decide
    rw [e1, Nat.pow_succ, Nat.pow_add, Nat.pow_add]
    calc 2 ^ j * 2 * (3125 ^ (7 * j) * 3125 ^ 7)
        = (2 ^ j * 3125 ^ (7 * j)) * (2 * 3125 ^ 7) := by ac_rfl
      _ ≤ 3456 ^ (7 * j) * 3456 ^ 7 := Nat.mul_le_mul ih base

/-- `(3456/3125)^M ≥ 2^⌊M/7⌋`. -/
theorem rate_two (M : Nat) : 2 ^ (M / 7) * 3125 ^ M ≤ 3456 ^ M := by
  have h := pow_ratio (M / 7)
  obtain ⟨r, hr⟩ : ∃ r, M = 7 * (M / 7) + r := ⟨M % 7, by omega⟩
  generalize M / 7 = j at h hr ⊢
  subst hr
  have hle : (3125 : Nat) ^ r ≤ 3456 ^ r := Nat.pow_le_pow_left (by decide) r
  rw [Nat.pow_add, Nat.pow_add]
  calc 2 ^ j * (3125 ^ (7 * j) * 3125 ^ r) = (2 ^ j * 3125 ^ (7 * j)) * 3125 ^ r := by ac_rfl
    _ ≤ 3456 ^ (7 * j) * 3456 ^ r := Nat.mul_le_mul h hle

theorem cubic_bound (s : Nat) (hs : 1 ≤ s) : 3 * (1 + s * (50 * s) ^ 2) ≤ 7503 * s ^ 3 := by
  have e1 : (50 * s) ^ 2 = 2500 * (s * s) := by rw [Nat.pow_two, Nat.mul_mul_mul_comm]
  have e2 : s ^ 3 = s * (s * s) := by
    have : s ^ 3 = s * s * s := by rw [Nat.pow_succ, Nat.pow_two]
    rw [this]; ac_rfl
  have e3 : s * (2500 * (s * s)) = 2500 * (s * (s * s)) := by ac_rfl
  have hpos : 1 ≤ s * (s * s) := Nat.mul_pos hs (Nat.mul_pos hs hs)
  rw [e1, e2, e3]
  omega

/-- A polylogarithmic threshold.  For `m ≥ 70`, `s = m + d` and
    `7503 s^(A+3) ≤ 2^⌊m/35⌋`, all but `2^s / s^A` of the `x < 2^s` go below
    `2^m` within `50 s` steps. -/
theorem polylog_descent (A m : Nat) (hm : 70 ≤ m) : ∀ (d : Nat) (l : List Nat),
    7503 * (m + d) ^ (A + 3) ≤ 2 ^ (m / 35) → l.Pairwise (· < ·) →
    (∀ x, x ∈ l → x < 2 ^ (m + d) ∧ ∀ i, i ≤ 50 * (m + d) → 2 ^ m ≤ iter i x) →
    l.length * (m + d) ^ A ≤ 2 ^ (m + d) := by
  intro d l hpoly hl hx
  have hs1 : 1 ≤ m + d := by omega
  have hself : m + d ≤ (m + d) ^ (A + 3) := Nat.le_self_pow (by omega) _
  have hpow : 2 ^ (m / 35) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h50 : 50 * (m + d) ≤ 2 ^ (m + 1) := by omega
  have h := descent_count m hm d l h50 hl hx
  have hr := rate_two (m / 5)
  have e35 : m / 5 / 7 = m / 35 := by omega
  rw [e35] at hr
  have key : (l.length * 2 ^ (m / 35)) * 3125 ^ (m / 5)
      ≤ (3 * (1 + (m + d) * (50 * (m + d)) ^ 2) * 2 ^ (m + d)) * 3125 ^ (m / 5) := by
    calc (l.length * 2 ^ (m / 35)) * 3125 ^ (m / 5)
        = l.length * (2 ^ (m / 35) * 3125 ^ (m / 5)) := by ac_rfl
      _ ≤ l.length * 3456 ^ (m / 5) := Nat.mul_le_mul_left _ hr
      _ ≤ 3 * (1 + (m + d) * (50 * (m + d)) ^ 2) * 2 ^ (m + d) * 3125 ^ (m / 5) := h
  have key2 := Nat.le_of_mul_le_mul_right key (Nat.pow_pos (by decide))
  have hc := cubic_bound (m + d) hs1
  have e3 : (m + d) ^ (A + 3) = (m + d) ^ A * (m + d) ^ 3 := Nat.pow_add _ _ _
  have hpos : 0 < 7503 * (m + d) ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hs1)
  have fin : (l.length * (m + d) ^ A) * (7503 * (m + d) ^ 3)
      ≤ 2 ^ (m + d) * (7503 * (m + d) ^ 3) := by
    calc (l.length * (m + d) ^ A) * (7503 * (m + d) ^ 3)
        = l.length * (7503 * (m + d) ^ (A + 3)) := by rw [e3]; ac_rfl
      _ ≤ l.length * 2 ^ (m / 35) := Nat.mul_le_mul_left _ hpoly
      _ ≤ 3 * (1 + (m + d) * (50 * (m + d)) ^ 2) * 2 ^ (m + d) := key2
      _ ≤ (7503 * (m + d) ^ 3) * 2 ^ (m + d) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (m + d) * (7503 * (m + d) ^ 3) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right fin hpos

/-! ### Two concrete instances -/

theorem cancel_rate (len D R C P Q : Nat) (h : len * D ≤ C * P * R) (hnum : C * Q * R ≤ D)
    (hC : 0 < C) (hR : 0 < R) : len * Q ≤ P := by
  have key : (len * Q) * (C * R) ≤ P * (C * R) := by
    calc (len * Q) * (C * R) = len * (C * Q * R) := by ac_rfl
      _ ≤ len * D := Nat.mul_le_mul_left _ hnum
      _ ≤ C * P * R := h
      _ = P * (C * R) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hC hR)

/-- Among the integers below `2^1048576`, at most one in `1048576` stays at
    or above `2^3255` during its first `52428800` steps. -/
theorem million_bits (l : List Nat) (hl : l.Pairwise (· < ·))
    (hx : ∀ x, x ∈ l → x < 2 ^ 1048576 ∧ ∀ i, i ≤ 52428800 → 2 ^ 3255 ≤ iter i x) :
    l.length * 1048576 ≤ 2 ^ 1048576 := by
  have e : (3255 + 1045321 : Nat) = 1048576 := rfl
  have e50 : (50 * 1048576 : Nat) = 52428800 := rfl
  have h := polylog_descent 1 3255 (by decide) 1045321 l (by decide) hl (by
    rw [e, e50]
    exact hx)
  rw [e, Nat.pow_one] at h
  exact h

set_option exponentiation.threshold 20000 in
/-- Among the integers below `2^10000`, at most `2^9908` stay at or above
    `2^5000` during their first `500000` steps. -/
theorem ten_thousand_bits (l : List Nat) (hl : l.Pairwise (· < ·))
    (hx : ∀ x, x ∈ l → x < 2 ^ 10000 ∧ ∀ i, i ≤ 500000 → 2 ^ 5000 ≤ iter i x) :
    l.length * 2 ^ 92 ≤ 2 ^ 10000 := by
  have e : (5000 + 5000 : Nat) = 10000 := rfl
  have e50 : (50 * 10000 : Nat) = 500000 := rfl
  have h := descent_count 5000 (by decide) 5000 l (by decide) hl (by
    rw [e, e50]
    exact hx)
  rw [e] at h
  have hnum : 3 * (1 + 10000 * (50 * 10000) ^ 2) * 2 ^ 92 * 3125 ^ (5000 / 5)
      ≤ 3456 ^ (5000 / 5) := by decide
  exact cancel_rate l.length (3456 ^ (5000 / 5)) (3125 ^ (5000 / 5))
    (3 * (1 + 10000 * (50 * 10000) ^ 2)) (2 ^ 10000) (2 ^ 92) h hnum (by decide)
    (Nat.pow_pos (by decide))

end FirstPassageCount
