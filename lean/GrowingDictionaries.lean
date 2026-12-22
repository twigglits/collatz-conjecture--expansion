import DictionaryCost

/- Arithmetic for docs/GROWING-DICTIONARIES.md. The subspace theorem,
   the construction of the quotient and the real estimates are external
   or written. No native computation is used here. -/
namespace GrowingDictionaries

open DictionaryCost

/-- Equal parities force a multiple of the full power of two, including
    for trajectories that merge before the end of the word. -/
theorem path_difference {x y u v : Nat} {w : List Bool}
    (p : Path x w u) (q : Path y w v) : 2^w.length ∣ x - y := by
  have hd : 2^w.length ∣ 3^(wt w) * (x-y) := by
    have h := Nat.dvd_sub (Nat.dvd_mul_right (2^w.length) u)
      (Nat.dvd_mul_right (2^w.length) v)
    rwa [affine p, affine q, Nat.add_sub_add_right, ← Nat.mul_sub] at h
  have co : Nat.Coprime 2 3 := by decide
  exact ((co.pow_left w.length).pow_right (wt w)).dvd_of_dvd_mul_left hd

theorem low_inputs_unique {x y u v : Nat} {w : List Bool}
    (p : Path x w u) (q : Path y w v)
    (hx : x < 2^w.length) (hy : y < 2^w.length) : x = y := by
  by_cases h : x = y
  · exact h
  by_cases h' : y < x
  · have := Nat.le_of_dvd (show 0 < x-y by omega) (path_difference p q)
    omega
  · have := Nat.le_of_dvd (show 0 < y-x by omega) (path_difference q p)
    omega

/-- Keeping the translated state x+1 gives an exact upper bound
    with multiplier 3/2 in both branches. -/
theorem path_upper {x y : Nat} {w : List Bool} (p : Path x w y) :
    2^w.length * (y+1) ≤ 3^w.length * (x+1) := by
  rw [Nat.mul_add, Nat.mul_one, affine p, Nat.add_assoc, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 3) (weight_bound w))) (offset_bound w)

theorem low_to_restart {x y n : Nat} {w : List Bool} (p : Path x w y)
    (positive : 0 < n) (lo : x < 2^(n/16)) (hi : 2^n ≤ y) :
    3*n < 2*w.length := by
  have h : 2^(w.length+n) ≤ 3^w.length * 2^(n/16) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_trans (path_upper p)
      (Nat.mul_le_mul_left _ lo))
  have h5 := Nat.pow_le_pow_left h 5
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm w.length,
      Nat.pow_mul 3, ← Nat.pow_mul 2] at h5
  have step := Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) w.length
  have bound := Nat.le_trans h5 (Nat.mul_le_mul_right _ step)
  rw [← Nat.pow_mul, ← Nat.pow_add] at bound
  have e : (w.length+n)*5 ≤ 8*w.length + n/16*5 :=
    Nat.le_of_not_gt (fun bad => Nat.not_le_of_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) bad) bound)
  omega

/-- R completed restarts, at most R+2 test windows including the tail.
    Of the low states at most n-1 can lack a full block. -/
theorem restart_budget {K n N R len low count : Nat}
    (many : 128 ≤ K) (positive : 1 ≤ n) (scale : N = K*n)
    (long : K*N ≤ 2*len) (recovery : 3*(R*n) ≤ 2*low)
    (rest : len ≤ (R+2)*N + low) (ends : low+1 ≤ count+n) :
    3*N < 5*count := by
  have big : 128*n ≤ N := scale ▸ Nat.mul_le_mul_right n many
  by_cases frequent : 5*K ≤ 12*R
  · have h := Nat.mul_le_mul_right n frequent
    rw [Nat.mul_assoc, Nat.mul_assoc 12, ← scale] at h
    omega
  · have h := Nat.mul_le_mul_right N (show 12*R ≤ 5*K by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc 5] at h
    rw [Nat.add_mul] at rest
    have := Nat.mul_le_mul_right N many
    omega

/-- An increasing sequence bounded by D-1 has an adjacent equality
    among its first D inclusions. -/
theorem stable_dimension (f : Nat → Nat) {D : Nat}
    (mono : ∀ i < D, f i ≤ f (i+1)) (bound : f D < D) :
    ∃ i < D, f i = f (i+1) := by
  apply Classical.byContradiction
  intro bad
  have lower : ∀ j ≤ D, j ≤ f j := by
    intro j
    induction j with
    | zero => intro; omega
    | succ j ih =>
      intro hj
      have h := mono j (by omega)
      have ne : f j ≠ f (j+1) := fun e => bad ⟨j, by omega, e⟩
      have := ih (by omega)
      omega
  exact Nat.not_le_of_lt bound (lower D (by omega))

/-- The dimension estimate for one layer of products. -/
theorem rank_step (f : Nat → Nat) {r : Nat}
    (hr : 0 < r) (first : f 0 = 1) (last : f (2048*r) ≤ 2^(16*r)) :
    ∃ i < 2048*r, 127*f (i+1) ≤ 128*f i := by
  apply Classical.byContradiction
  intro bad
  have grows : ∀ j ≤ 2048*r, 128^j ≤ 127^j * f j := by
    intro j
    induction j with
    | zero => intro; simp [first]
    | succ j ih =>
      intro hj
      have h : 128*f j ≤ 127*f (j+1) := by
        apply Nat.le_of_not_gt
        exact fun h => bad ⟨j, by omega, Nat.le_of_lt h⟩
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      have h1 := Nat.mul_le_mul_right 128 (ih (by omega))
      rw [Nat.mul_assoc, Nat.mul_comm (f j)] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h)
  have gt : 127^(2048*r) * 2^(16*r) < 128^(2048*r) := by
    rw [show 2048*r = 128*(16*r) by omega, Nat.pow_mul, Nat.pow_mul 128,
        ← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide +kernel) (by omega)
  exact Nat.not_le_of_lt gt (Nat.le_trans (grows _ (by omega))
    (Nat.mul_le_mul_left _ last))

/-- With earlier columns ordered by increasing size, a simultaneous
    replacement by the identity plus strictly lower rows is injective.
    A row's correction depends only on values at earlier indices. -/
theorem triangular {α : Type} (corr : Nat → (Nat → α) → α)
    (prior : ∀ i x y, (∀ j < i, x j = y j) → corr i x = corr i y)
    (add : α → α → α) (cancel : ∀ a b c, add a c = add b c → a = b)
    (x y : Nat → α) (n : Nat)
    (same : ∀ i < n, add (x i) (corr i x) = add (y i) (corr i y)) :
    ∀ i < n, x i = y i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have e := same i hi
    rw [prior i x y (fun j hj => ih j hj (by omega))] at e
    exact cancel _ _ _ e

/-- Cleared product inequality, in units of 1/Q bits. A is the cost
    excluding v2(x), V the initial valuation, W = N + v2(x_N).
    a and m are the inner and outer dimensions. -/
theorem product_saving {A V W a m : Nat}
    (ratio : 127*m ≤ 128*a) (ord : V ≤ W)
    (fails : 64*(A+V) ≤ 63*W) :
    128*(m*A+a*V) + m*(W+V) ≤ 128*(a*W) := by
  have hr := Nat.mul_le_mul_right (W-V) ratio
  rw [Nat.mul_sub, Nat.mul_sub] at hr
  have hm := Nat.mul_le_mul_left m fails
  have left : 127*m*V ≤ 127*m*W := Nat.mul_le_mul_left _ ord
  have right : 128*a*V ≤ 128*a*W := Nat.mul_le_mul_left _ ord
  rw [Nat.mul_left_comm m 64, Nat.mul_add, Nat.mul_left_comm m 63] at hm
  simp only [Nat.mul_assoc] at hr left right
  rw [Nat.mul_add m W]
  omega

/-- Put an image [a,a+l) on the grid of spacing g. The two end
    fragments each have length below g, including the one-cell case. -/
theorem grid_cut (a l g : Nat) (hg : 0 < g) :
    ∃ u t v, u < g ∧ v < g ∧ l = u + t*g + v ∧
      (t = 0 ∨ g ∣ a+u) := by
  let b := (g - a%g) % g
  have hb : b < g := Nat.mod_lt _ hg
  by_cases small : l < b
  · exact ⟨l, 0, 0, by omega, hg, by simp, Or.inl rfl⟩
  have multiple : g ∣ a+b := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    have h := Nat.mod_lt a hg
    rw [Nat.mod_eq_of_lt hb]
    by_cases zero : a%g = 0
    · simp [b, zero]
    · have e : b = g-a%g := Nat.mod_eq_of_lt (by omega)
      rw [e, Nat.add_sub_of_le (by omega : a%g ≤ g), Nat.mod_self]
  refine ⟨b, (l-b)/g, (l-b)%g, hb, Nat.mod_lt _ hg, ?_, Or.inr multiple⟩
  have h := Nat.mod_add_div (l-b) g
  rw [Nat.mul_comm g] at h
  omega

theorem pieces_per_block {l n t u v : Nat}
    (big : 4096 ≤ n) (short : 2*l ≤ n+1)
    (cut : l = u + t*(n/512) + v) : t + 2 ≤ 512 := by
  by_cases ok : t+2 ≤ 512
  · exact ok
  have h := Nat.mul_le_mul_right (n/512) (show 511 ≤ t by omega)
  omega

theorem grid_budget {p K n used blocks full fragments pieces : Nat}
    (count : blocks ≤ 2*K) (covered : full + 1 ≤ p+n)
    (reused : used ≤ full + fragments)
    (edges : fragments ≤ blocks * (2*(n/512)))
    (parts : pieces ≤ blocks * 512) :
    pieces ≤ 1024*K ∧ 128*used ≤ 128*(p+n) + K*n := by
  have h := Nat.le_trans edges (Nat.mul_le_mul_right _ count)
  rw [Nat.mul_assoc 2 K, Nat.mul_left_comm K 2] at h
  have e := Nat.mul_le_mul_left K (show 512*(n/512) ≤ n by omega)
  rw [Nat.mul_left_comm K 512] at e
  omega

theorem slope_bound : 3^41 < 2^65 := by decide +kernel

/-- Theorem 1 after inserting the dictionary cost, in units of 1/41
    bits. Keep N as a variable to make the final comparison linear. -/
theorem richness {p N n used : Nat}
    (big : 4096 ≤ n) (many : 128*n ≤ N)
    (budget : 128*used ≤ 128*(p+n)+N)
    (cost : 63*41*N < 64*(41*(n+1) + 65*used)) : 3*N < 5*p := by
  omega

theorem unique_count {p N n u : Nat}
    (rich : 3*N < 5*p) (occurrences : 2*p+n ≤ N+1+u)
    (positive : 1 ≤ n) : N < 5*u := by omega

/-- All equal row lengths. The right side is the cost of s offsets
    of length n and an initial value below 2^(n+1). -/
theorem rank_margin {s K n : Nat} (hn : 4096 ≤ n) (hK : 128 ≤ K)
    (cost : 63*41*(K*n) < 64*(41*(n+1) + 65*(s*n))) : 3*K < 5*s := by
  have long := Nat.mul_le_mul_right n hK
  have h : 3*(K*n) < 5*(s*n) := by omega
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem code_rank (a : Nat) (start : 7 ≤ a) : 16*(a+1) ≤ 2^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases first : a = 6
    · subst a; decide
    have := ih (by omega)
    rw [Nat.pow_succ]
    omega

/-- The two upper estimates in the height test contradict the
    input from the dictionary bound, with and without the first row. -/
theorem height_margins {K s : Nat} (large : 128 ≤ K) (small : 16*s ≤ K) :
    64*(41*7*K + 8*65*s) < 8*63*41*K ∧
    64*(41*2 + 65*s) < 63*41*(K-1) := by omega

def header : List Bool := [true,true,true,true,false,false,true,true]

def symbol (b : Bool) : List Bool := [true,b,!b,true]

theorem header_slope :
    (∀ i, 1 ≤ i → i ≤ 8 → 2^i < 3^wt (header.take i)) ∧
    (4*2^8 < 3*3^wt header) := by
  constructor
  · intro i hi hj
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      omega
    rcases this with h|h|h|h|h|h|h|h <;> subst i <;> decide
  · decide

theorem symbol_slope (b : Bool) :
    wt (symbol b) = 3 ∧ 2^4 < 3^wt (symbol b) ∧
    ∀ i, i ≤ 4 → 3*2^i ≤ 4*3^wt ((symbol b).take i) := by
  cases b <;> refine ⟨by decide, by decide, ?_⟩ <;>
    intro i hi <;>
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals rcases this with h|h|h|h|h <;> subst i <;> decide

/-- A single flip has a fixed offset difference, depending on
    the prefix length and suffix weight only. -/
theorem symbol_flip (p q : List Bool) :
    offset (p ++ symbol false ++ q) =
    offset (p ++ symbol true ++ q) + 3^(wt q) * (2^p.length * 6) := by
  simp only [offset_append, List.length_append]
  have h : offset (symbol false) = offset (symbol true) + 6 := by decide
  have hwt : wt (symbol false) = wt (symbol true) := by decide
  have hlen : (symbol false).length = (symbol true).length := by decide
  rw [h, hwt, hlen]
  simp only [Nat.mul_add]
  omega

/-- Decoding a prescribed offset needs no choice once length and
    weight are fixed. The low bit recovers the first parity. -/
theorem offset_injective {u v : List Bool} (len : u.length = v.length)
    (weight : wt u = wt v) (val : offset u = offset v) : u = v := by
  have odd (k : Nat) : 3^k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      have := odd (wt u)
      have := odd (wt v)
      cases b <;> cases c <;>
        simp only [wt, offset, List.length_cons] at len weight val
      · exact congrArg (List.cons false) (ih (by omega) weight (by omega))
      · omega
      · omega
      · have e : wt u = wt v := by omega
        rw [e] at val
        exact congrArg (List.cons true) (ih (by omega) e (by omega))

/-- If the retained lengths are paid to within 12 bits per piece
    and the cost test fails, many four-bit symbols must be omitted.
    At most two initial symbols have no data bit. -/
theorem omitted_symbols {t r kept cost free : Nat}
    (paid : kept ≤ cost + 12*r) (fails : 64*cost ≤ 63*(t+2))
    (ends : t ≤ kept + 4*(free+2) + 6*r) :
    t ≤ 256*(free + 5*r + 3) := by omega

theorem initial_excess : 2^11 < 3^7 := by decide

#print axioms path_difference
#print axioms low_inputs_unique
#print axioms path_upper
#print axioms low_to_restart
#print axioms restart_budget
#print axioms stable_dimension
#print axioms rank_step
#print axioms triangular
#print axioms product_saving
#print axioms grid_cut
#print axioms pieces_per_block
#print axioms grid_budget
#print axioms slope_bound
#print axioms richness
#print axioms unique_count
#print axioms rank_margin
#print axioms code_rank
#print axioms height_margins
#print axioms header_slope
#print axioms symbol_slope
#print axioms symbol_flip
#print axioms offset_injective
#print axioms omitted_symbols
#print axioms initial_excess

end GrowingDictionaries
