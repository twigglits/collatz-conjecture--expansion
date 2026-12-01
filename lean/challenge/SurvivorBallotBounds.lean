/-
  CHALLENGE FILE for lean/SurvivorBallotBounds.lean.

  This file proves nothing. It contains the definitions that the root theorems of the proof
  file are about, word for word as in the proof file, and the statement of every root
  theorem with `sorry` in place of its proof. To know what is proved, read this file.

  The comparison program tools/lean-compare/Compare.lean checks that the proof file contains
  the same definitions and, for every theorem here, a theorem of the same name with the same
  statement, as kernel terms; that the Lean kernel accepts every declaration of the proof
  file that is not marked unsafe or partial; and that the root theorems depend on no axioms
  other than propext, Classical.choice and Quot.sound. A change of a definition or of a
  statement in the proof file therefore has to be made here too, where it can be seen. The
  comparison is not a defence against a proof file that runs code of its own while it is
  compiled; the header of the program says why.
-/
namespace SurvivorBallot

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

section Core

variable {W : Nat → Nat} {up : Nat → Bool} {N s p q P Q : Nat}

theorem Walk.good_count_lower (hw : Walk W up N s p q P Q) (hs : 0 < s) (hN : 3 * s ≤ N) :
    Q * q ^ cnt (Good W s) 0 s ≤ p ^ cnt (Good W s) 0 s * P := sorry

theorem Walk.good1_count_upper (hw : Walk W up N s p q P Q) (hs : 0 < s) (hN : 3 * s ≤ N) :
    p ^ cnt (Good1 W up s) 0 s * P ≤ Q * q ^ cnt (Good1 W up s) 0 s := sorry

end Core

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

/-- The number of rotations of `w` that are survivors. -/
def goodRot (w : List Bool) : Nat := cnt (fun g => Surv (rot g w)) 0 w.length

/-- The number of rotations of `w` that are survivors and end in a one. -/
def goodRot1 (w : List Bool) : Nat :=
  cnt (fun g => Surv (rot g w) ∧ (rot g w).getD (w.length - 1) false = true) 0 w.length

theorem goodRot_lower (w : List Bool) (hs : 0 < w.length) (hpos : 2 ^ w.length < 3 ^ lones w) :
    3 ^ lones w * 2 ^ goodRot w ≤ 3 ^ goodRot w * 2 ^ w.length := sorry

theorem goodRot1_upper (w : List Bool) (hs : 0 < w.length) (hpos : 2 ^ w.length < 3 ^ lones w) :
    3 ^ goodRot1 w * 2 ^ w.length ≤ 3 ^ lones w * 2 ^ goodRot1 w := sorry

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

/-- The sum of `f g` over `g < n`. -/
def gsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => gsum f n + f n

/-- The number of survivors of length `s` with `j` ones. -/
def G (s j : Nat) : Nat := (wordsK s j).countP (fun w => decide (Surv w))

theorem goodRot_ge (w : List Bool) (m : Nat) (hs : 0 < w.length)
    (hpos : 2 ^ w.length < 3 ^ lones w) (hm1 : 1 ≤ m)
    (hm : 3 ^ (m - 1) * 2 ^ w.length < 3 ^ lones w * 2 ^ (m - 1)) : m ≤ goodRot w := sorry

theorem goodRot1_le (w : List Bool) (m s j : Nat) (hl : w.length = s + 1) (hj : lones w = j + 1)
    (hpos : 2 ^ s < 3 ^ j) (hm : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) : goodRot1 w ≤ m := sorry

theorem ballot_lower (s j m : Nat) (hs : 0 < s) (hpos : 2 ^ s < 3 ^ j) (hm1 : 1 ≤ m)
    (hm : 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1)) : m * choose s j ≤ s * G s j := sorry

theorem ballot_upper (s j m : Nat) (hpos : 2 ^ s < 3 ^ j)
    (hm : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) : (s + 1) * G s j ≤ m * choose (s + 1) (j + 1) := sorry

theorem ballot_upper' (s j m : Nat) (hpos : 2 ^ s < 3 ^ j)
    (hm : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) : (j + 1) * G s j ≤ m * choose s j := sorry

theorem ballot_bounds (s j : Nat) (hj : j < s) (hpos : 2 ^ s < 3 ^ j) :
    ∃ m, 1 ≤ m ∧ 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) ∧ 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s ∧
      m * choose s j ≤ s * G s j ∧ (j + 1) * G s j ≤ m * choose s j := sorry

theorem m_unique (s j m m' : Nat) (h1 : 1 ≤ m) (h1' : 1 ≤ m')
    (hl : 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1)) (hu : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s)
    (hl' : 3 ^ (m' - 1) * 2 ^ s < 3 ^ j * 2 ^ (m' - 1))
    (hu' : 3 ^ j * 2 ^ m' < 3 ^ m' * 2 ^ s) : m = m' := sorry

theorem m_is_largest (s j m n : Nat) (hu : 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s) (hn : 1 ≤ n)
    (hP : 3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1)) : n ≤ m := sorry

theorem m_note_form (s j n : Nat) (hn : 1 ≤ n) (hj : n ≤ j + 1) (hs : n ≤ s + 1) :
    3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1) ↔ 2 ^ (s + 1 - n) < 3 ^ (j + 1 - n) := sorry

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

/-- The number of rotation positions of `w` that give a positive word for the
    walk read backwards. -/
def goodRotR (w : List Bool) : Nat := cnt (fun g => RSurv (rot g w)) 0 w.length

/-- The number of those whose rotation ends in a one. -/
def goodRotR1 (w : List Bool) : Nat :=
  cnt (fun g => RSurv (rot g w) ∧ (rot g w).getD (w.length - 1) false = true) 0 w.length

theorem goodRotR_lower (w : List Bool) (hs : 0 < w.length) (hpos : 3 ^ lzeros w < 2 ^ w.length) :
    2 ^ w.length ≤ 2 ^ goodRotR w * 3 ^ lzeros w := sorry

theorem goodRotR1_upper (w : List Bool) (hs : 0 < w.length)
    (hpos : 3 ^ lzeros w < 2 ^ w.length) :
    2 ^ goodRotR1 w * 3 ^ lzeros w ≤ 2 ^ w.length := sorry

theorem goodRotR_ge (w : List Bool) (m : Nat) (hs : 0 < w.length)
    (hpos : 3 ^ lzeros w < 2 ^ w.length) (hm1 : 1 ≤ m)
    (hm : 2 ^ (m - 1) * 3 ^ lzeros w < 2 ^ w.length) : m ≤ goodRotR w := sorry

theorem goodRotR1_le (w : List Bool) (m n B : Nat) (hl : w.length = n + 1) (hz : lzeros w = B)
    (hpos : 3 ^ B < 2 ^ n) (hm : 2 ^ n < 2 ^ m * 3 ^ B) : goodRotR1 w ≤ m := sorry

/-- The number of words with `A` ones and `B` zeros that are positive for the
    walk read backwards. -/
def GR (A B : Nat) : Nat := (wordsK (A + B) A).countP (fun w => decide (RSurv w))

theorem rballot_lower (A B m : Nat) (hn : 0 < A + B) (hpos : 3 ^ B < 2 ^ (A + B))
    (hm1 : 1 ≤ m) (hm : 2 ^ (m - 1) * 3 ^ B < 2 ^ (A + B)) :
    m * choose (A + B) A ≤ (A + B) * GR A B := sorry

theorem rballot_upper (A B m : Nat) (hpos : 3 ^ B < 2 ^ (A + B))
    (hm : 2 ^ (A + B) < 2 ^ m * 3 ^ B) :
    (A + B + 1) * GR A B ≤ m * choose (A + B + 1) (A + 1) := sorry

theorem rballot_upper' (A B m : Nat) (hpos : 3 ^ B < 2 ^ (A + B))
    (hm : 2 ^ (A + B) < 2 ^ m * 3 ^ B) : (A + 1) * GR A B ≤ m * choose (A + B) A := sorry

/-- `c` is a completion from the state `(s, k)`: when a path of length `s`
    with `k` ones is continued by `c`, then after each letter of `c` the
    length `s'` and the number of ones `k'` reached satisfy `2^s' < 3^k'`. -/
def Comp (s k : Nat) (c : List Bool) : Prop :=
  ∀ i, i < c.length → 2 ^ (s + i + 1) < 3 ^ (k + lones (c.take (i + 1)))

instance decComp (s k : Nat) (c : List Bool) : Decidable (Comp s k c) := by
  unfold Comp; exact Nat.decidableBallLT _ _

/-- The number of completions from `(s, k)` with `n` letters, `a` of them ones. -/
def NC (s k n a : Nat) : Nat := (wordsK n a).countP (fun c => decide (Comp s k c))

theorem comp_zero (w : List Bool) : Comp 0 0 w ↔ Surv w := sorry

/-- A word read backwards, with ones and zeros exchanged. -/
def flipRev (c : List Bool) : List Bool := c.reverse.map (fun b => !b)

theorem choose_symm (x y : Nat) : choose (x + y) x = choose (x + y) y := sorry

theorem GR_le_NC (s k a z : Nat) (hend : 2 ^ (s + (a + z)) < 3 ^ (k + a)) :
    GR z a ≤ NC s k (a + z) a := sorry

theorem NC_le_GR (s k a z q : Nat) (hstate : 2 ^ s ≤ 3 ^ k)
    (hq : 3 ^ (k + a) < 2 ^ (s + (a + z) + q)) : NC s k (a + z) a ≤ GR (z + q) a := sorry

theorem completions_lower (s k a z m : Nat) (hn : 0 < a + z)
    (hend : 2 ^ (s + (a + z)) < 3 ^ (k + a)) (hm1 : 1 ≤ m)
    (hm : 2 ^ (m - 1) * 3 ^ a < 2 ^ (a + z)) :
    m * choose (a + z) a ≤ (a + z) * NC s k (a + z) a := sorry

theorem completions_upper (s k a z q m : Nat) (hstate : 2 ^ s ≤ 3 ^ k)
    (hq : 3 ^ (k + a) < 2 ^ (s + (a + z) + q)) (hm : 2 ^ (a + z + q) < 2 ^ m * 3 ^ a) :
    (z + q + 1) * NC s k (a + z) a ≤ m * choose (a + z + q) a := sorry

theorem comp_cons (s k : Nat) (b : Bool) (t : List Bool) :
    Comp s k (b :: t) ↔
      2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧
        Comp (s + 1) (k + (if b then 1 else 0)) t := sorry

theorem NC_succ_zero (s k n : Nat) :
    NC s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then NC (s + 1) k n 0 else 0 := sorry

theorem NC_succ_succ (s k n a : Nat) :
    NC s k (n + 1) (a + 1) =
      (if 2 ^ (s + 1) < 3 ^ (k + 1) then NC (s + 1) (k + 1) n a else 0) +
        (if 2 ^ (s + 1) < 3 ^ k then NC (s + 1) k n (a + 1) else 0) := sorry

theorem leading_ones (a : Nat) : ∀ (z s k : Nat), 2 ^ (s + 1) < 3 ^ k →
    NC s k (a + z + 1) a =
      gsum (fun i => NC (s + i + 1) (k + i) (a - i + z) (a - i)) (a + 1) := sorry

theorem NC_ones_le (j : Nat) : ∀ (s k n a : Nat), 2 ^ (s + 1) < 3 ^ (k + 1) →
    NC (s + j) (k + j) n a ≤ NC s k (n + j) (a + j) := sorry

theorem choose_up_pow (q : Nat) : ∀ (N Z : Nat),
    (Z + 1) ^ q * choose (N + q) (Z + q) ≤ (N + q) ^ q * choose N Z := sorry

theorem choose_ratio_pow (j : Nat) : ∀ (b z : Nat),
    (j + b + z) ^ j * choose (b + z) z ≤ (j + b) ^ j * choose (j + b + z) z := sorry

theorem tail_bound (S k j b z q m : Nat) (hn : 0 < j + b + z)
    (hend : 2 ^ (S + (j + b + z)) < 3 ^ (k + (j + b)))
    (hq : 3 ^ (k + (j + b)) < 2 ^ (S + (j + b + z) + q))
    (hm1 : 1 ≤ m) (hlo : 2 ^ (m - 1) * 3 ^ (j + b) < 2 ^ (j + b + z))
    (hhi : 2 ^ (j + b + z) < 2 ^ m * 3 ^ (j + b)) :
    3 ^ j * NC (S + j) (k + j) (b + z) b ≤
      3 * (1 + j + q) * (3 * (1 + q)) ^ q * 2 ^ j * NC S k (j + b + z) (j + b) := sorry

theorem zero_law (S k a z q j0 : Nat)
    (hend : 2 ^ (S + (a + 1 + z)) < 3 ^ (k + (a + 1)))
    (hq : 3 ^ (k + (a + 1)) < 2 ^ (S + (a + 1 + z) + q))
    (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z))
    (hj0 : (3 * (1 + q)) ^ q * 2 ^ j0 ≤ 3 ^ j0) :
    NC S (k + 1) (a + 1 + z) a ≤ (7 * j0 + 6 * q + 25) * NC S k (a + 1 + z) (a + 1) := sorry

/-- All words of length `n`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (fun t => true :: t) ++ (allWords n).map (fun t => false :: t)

theorem mem_allWords (n : Nat) : ∀ (w : List Bool), w ∈ allWords n ↔ w.length = n := sorry

theorem nodup_allWords (n : Nat) : (allWords n).Nodup := sorry

/-- The number of coefficient survivors of length `s`, summed over the number of ones. -/
def GT (s : Nat) : Nat := gsum (fun j => G s j) (s + 1)

theorem GT_eq (s : Nat) : GT s = (allWords s).countP (fun w => decide (Surv w)) := sorry

theorem G_eq_zero (s j : Nat) (hs : 0 < s) (h : ¬ 2 ^ s < 3 ^ j) : G s j = 0 := sorry

theorem five_lt_eight (s j : Nat) (h : 2 ^ s < 3 ^ j) : 5 * s < 8 * j := sorry

theorem choose_decay (s K : Nat) (h : 5 * s < 8 * K) :
    ∀ i, 5 ^ i * choose s (K + i) ≤ 3 ^ i * choose s K := sorry

theorem class_bound (s K i : Nat) (hK : 2 ^ s < 3 ^ K) (hK3 : 3 ^ K ≤ 3 * 2 ^ s)
    (hi : K + i ≤ s) :
    5 ^ i * (5 * s * G s (K + i)) ≤ 24 * (3 ^ i * choose s K * i) + 24 * (3 ^ i * choose s K) := sorry

theorem survivor_count (s : Nat) (hs : 0 < s) :
    ∃ K, 2 ^ s < 3 ^ K ∧ (∀ k, k < K → ¬ 2 ^ s < 3 ^ k) ∧
      choose s K ≤ s * GT s ∧ s * GT s ≤ 30 * choose s K := sorry

/-- Before the index `i` the path of `c` is above its state at `i`: for `l < i`,
    with `o` ones among the first `l` letters and `o'` among the first `i`,
    `3^o' < 3^o * 2^(i - l)`. -/
def DescAt (c : List Bool) (i : Nat) : Prop :=
  ∀ l, l < i → 3 ^ lones (c.take i) < 3 ^ lones (c.take l) * 2 ^ (i - l)

/-- After the index `i` the path of `c` is above its state at `i`. -/
def SurvAt (c : List Bool) (i : Nat) : Prop :=
  ∀ l, i < l → l ≤ c.length → 2 ^ (l - i) * 3 ^ lones (c.take i) < 3 ^ lones (c.take l)

theorem desc_take_iff (c : List Bool) (i : Nat) (hi : i ≤ c.length) :
    RSurv (flipRev (c.take i)) ↔ DescAt c i := sorry

theorem surv_drop_iff (c : List Bool) (i : Nat) (hi : i ≤ c.length) :
    Surv (c.drop i) ↔ SurvAt c i := sorry

theorem comp_of_cut (s k : Nat) (c : List Bool) (i : Nat) (hd : DescAt c i) (hs : SurvAt c i)
    (hst : 2 ^ (s + i) < 3 ^ (k + lones (c.take i))) : Comp s k c := sorry

theorem cut_unique (c : List Bool) (i j : Nat) (hj : j ≤ c.length)
    (hsi : SurvAt c i) (hdj : DescAt c j) (hij : i < j) : False := sorry

theorem exists_cut (c : List Bool) : ∃ i, i ≤ c.length ∧ DescAt c i ∧ SurvAt c i := sorry

theorem cut_of_comp (s k : Nat) (c : List Bool) (hpos : 2 ^ s < 3 ^ k) (h : Comp s k c) :
    ∃ i, i ≤ c.length ∧ DescAt c i ∧ SurvAt c i ∧ 2 ^ (s + i) < 3 ^ (k + lones (c.take i)) := sorry

theorem countP_split (i : Nat) : ∀ (m a : Nat) (P Q : List Bool → Bool),
    (wordsK (i + m) a).countP (fun c => P (c.take i) && Q (c.drop i)) =
      gsum (fun j => (wordsK i j).countP P * (wordsK m (a - j)).countP Q) (a + 1) := sorry

theorem desc_count (i j : Nat) (h : j ≤ i) :
    (wordsK i j).countP (fun u => decide (RSurv (flipRev u))) = GR (i - j) j := sorry

theorem twelve_nineteen (x y : Nat) (h : 2 * 3 ^ y < 2 ^ x) : 12 + 19 * y < 12 * x := sorry

theorem GR_shift (A B : Nat) (h : 2 * 3 ^ (B + 1) < 2 ^ (A + 1 + B)) :
    49 * GR (A + 1) B ≤ 456 * GR A (B + 1) := sorry

/-- The term of the cut formula for the cut after `i` letters, `j` of them
    ones: the left parts, if the state at the cut is positive, times the
    right parts. -/
def cutTerm (s k n a i j : Nat) : Nat :=
  (if 2 ^ (s + i) < 3 ^ (k + j) then
      (wordsK i j).countP (fun u => decide (RSurv (flipRev u))) else 0) * G (n - i) (a - j)

/-- The cut formula: the sum of `cutTerm` over the cuts. -/
def cutSum (s k n a : Nat) : Nat :=
  gsum (fun i => gsum (fun j => cutTerm s k n a i j) (a + 1)) (n + 1)

theorem NC_eq_cutSum (s k n a : Nat) (hpos : 2 ^ s < 3 ^ k) : NC s k n a = cutSum s k n a := sorry

theorem zero_law_uniform (S k a z : Nat)
    (hend : 2 ^ (S + (a + 1 + z)) < 3 ^ (k + (a + 1)))
    (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z)) :
    49 * NC S (k + 1) (a + 1 + z) a ≤ 456 * NC S k (a + 1 + z) (a + 1) := sorry

theorem NC_begin_zero (s k n a : Nat) :
    (wordsK (n + 1) (a + 1)).countP (fun c => decide (Comp s k c ∧ c.head? = some false)) =
      if 2 ^ (s + 1) < 3 ^ k then NC (s + 1) k n (a + 1) else 0 := sorry

theorem zero_probability_uniform (s k a z : Nat)
    (hend : 2 ^ (s + 1 + (a + 1 + z)) < 3 ^ (k + (a + 1)))
    (hth : 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z)) :
    0 < (wordsK (a + 1 + z + 1) (a + 1)).countP
          (fun c => decide (Comp s k c ∧ c.head? = some false)) ∧
      49 * NC s k (a + 1 + z + 1) (a + 1) ≤
        505 * (wordsK (a + 1 + z + 1) (a + 1)).countP
          (fun c => decide (Comp s k c ∧ c.head? = some false)) := sorry

end SurvivorBallot
