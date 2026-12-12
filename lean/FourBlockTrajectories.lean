import Std.Data.HashMap

/-
  Integer parts of docs/FOUR-BLOCK-TRAJECTORIES.md. The carry identity
  and numerical margins are kernel lemmas. The 49 finite energies use
  native evaluation. The analytic and counting arguments are written.
-/
namespace FourBlockTrajectories

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- Prefix a word of n odd positions and b total clock to a suffix
    of h positions. The suffix's signed offset is 3^h * u. -/
theorem carry_identity (n b h : Nat) (d u v : Int) :
    (3:Int)^h*d + 2^b*(3^h*u) = 3^(n+h)*v ↔
    d + 2^b*u = 3^n*v := by
  rw [Int.pow_add, Int.mul_comm ((3:Int)^n), Int.mul_assoc _ _ v,
      Int.mul_left_comm ((2:Int)^b), ← Int.mul_add]
  exact Int.mul_eq_mul_left_iff (Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<3)))

/-- Each singleton clock 2 is followed by two or three
    visits to the clock pair (1,2) before the next singleton. -/
theorem group_lengths (q g t : Int)
    (lo : 11*t < 7*g) (hi : 5*g < 8*t)
    (hq : 0 ≤ q) (bound : q < 2*g-3*t) :
    let s := 2*g-3*t
    let p := 2*t-g
    let d := p-2*s
    0 < d ∧ d < s ∧ q+s < p ∧
    (if q < d then
        q+2*s < p ∧ p ≤ q+3*s ∧ q+3*s < p+s ∧ q+3*s-p = q-d+s
      else
        p ≤ q+2*s ∧ q+2*s < p+s ∧ q+2*s-p = q-d) := by
  dsimp
  split <;> omega

/-- Bound the cost per log2(X) by 2487/5000 for the longer groups.
    The multiplier 15 counts the ordinary pair at the end of A. -/
theorem constants :
    (2:Nat)^1054 < 3^665 ∧ 3^306 < 2^485 ∧ 15^100 < 2^391 ∧
    5000*(585*(2*485-3*306)*665*100 + (8*665-5*1054)*391*306*48)
      < 2487*3*1054*306*100*48 ∧
    2487*400 < 199*5000 := by decide

theorem four_constants :
    (15:Nat)^1000 < 2^3907 ∧
    2000*((2*665-1054)*3907*306^2 + (2*485-3*306)*(485+306)*665*1000)
      < 867*3*1054*306^2*1000 := by decide

theorem phase_ratio (g t : Int)
    (lo : 1054*t < 665*g) (hi : 306*g < 485*t) :
    52*(8*t-5*g) > 23*(2*g-3*t) ∧
    113*(8*t-5*g) < 50*(2*g-3*t) := by omega

/-- Neither endpoint of the phase-ratio bracket crosses a cut in
    the 48-letter rotation. The table uses the right endpoint. -/
theorem cut_order : (List.range 48).all (fun j =>
    decide (23*(j+1)/52 = 50*(j+1)/113 ∧ (50*(j+1))%113 ≠ 0)) = true := by decide

/-- The five multipliers at the singleton and the first two following
    pairs. A one requires a preceding two. A four at the first place
    of a pair requires another four. -/
def core : List Int := Id.run do
  let mut w := []
  for a in [2,4] do
    for b in [1,2,4] do
      if a ≤ 2*b then
        for c in [2,4] do
          if b ≤ c then
            for d in [1,2,4] do
              if c ≤ 2*d then
                for e in [2,4] do
                  if d ≤ e then
                    w := (81*a+108*b+72*c+96*d+64*e) :: w
  return w

def pair : List Int := [10,14,20]
abbrev Counts := Std.HashMap Int Nat
abbrev Table := Array (List (Int × Nat))

/-- For a given required residue, retain the multiplicities at each
    possible exact signed sum of four offsets. -/
def makeTable (w : List Int) (m : Nat) : Table := Id.run do
  let mut hist : Counts := {}
  for a in w do
    for b in w do
      for c in w do
        for d in w do
          let v := a+b-c-d
          hist := hist.insert v (hist.getD v 0 + 1)
  let mut tab : Table := Array.replicate m []
  for (v,h) in hist do
    tab := tab.modify (v%m).toNat ((v,h) :: ·)
  return tab

def coreTable := makeTable core 243
def pairTable := makeTable pair 9

def backward (m r : Int) (tab : Table) (w : Counts) : Counts := Id.run do
  let mut z : Counts := {}
  for (u,h) in w do
    for (v,c) in tab[((-r*u)%m).toNat]! do
      let t := (v+r*u)/m
      z := z.insert t (z.getD t 0 + h*c)
  return z

def mass (w : Counts) := w.fold (fun a _ b => a+b) 0

def window (j : Nat) : Nat × Nat := Id.run do
  let mut w : Counts := ({} : Counts).insert 0 1
  let mut extra := 0
  for i in [:48] do
    let pos := 47-i
    if (50*(j+113-pos))%113 < 50 then
      w := backward 9 8 pairTable w
      extra := extra+1
    w := backward 243 256 coreTable w
  return (mass w, extra)

theorem core_size : core.length = 30 := by decide

def histEnergy (m : Nat) (xs : List Nat) : Nat :=
  let sums := xs.flatMap fun a => xs.map fun b => (a+b)%m
  (sums.map fun z => sums.count z).sum

/-- Ordered quadruples for a singleton, a pair allowing the upper layer
    only at its first position, and a fully eligible pair. -/
theorem band_energies :
    histEnergy 3 [2,4] = 6 ∧ histEnergy 9 [14,20] = 6 ∧
    histEnergy 9 [10,14,20] = 15 := by decide

def cost : Nat → List Nat → Nat
  | _, [] => 0
  | a, b :: bs => (a+1-b) + 1 + cost b bs

def admissible : Nat → List Nat → Prop
  | _, [] => True
  | a, b :: bs => b ≤ a+1 ∧ admissible b bs

theorem flagged_length {a : Nat} {bs : List Nat} (h : admissible a bs) :
    cost a bs ≤ 2*bs.length + a := by
  induction bs generalizing a with
  | nil => simp [cost]
  | cons b bs ih =>
    obtain ⟨_, h'⟩ := h
    have := ih h'
    simp only [cost, List.length_cons]
    omega

-- In each row upper-bound log_2(6) by 791/306 and gamma by 485/306,
-- with the lower bound 1054/665 in the denominator of the final ratio.
def below (u v a b c d : Nat) : Prop :=
  d * 665 * (179*791*v*500*b + u*661*306^2*b + 4*a*306^2*v*500)
    < c * 3*1054*306^2*v*500*b

set_option exponentiation.threshold 5000 in
theorem fixed_fractions :
    (779:Nat)^4000 < 2^219*750^4000 ∧ 5^500 < 2^1161 ∧
    896 < 2^10 ∧ 896+2 < 900 ∧ 2^20+2 < 1050000 ∧
    below 0 1 31 1792 333 1000 ∧
    below 219 4000 51 2097152 3333 10000 ∧
    333*10000 < 3333*1000 ∧ 3333*30001 < 10000^2 := by
  unfold below
  decide

#print axioms carry_identity
#print axioms group_lengths
#print axioms constants
#print axioms four_constants
#print axioms phase_ratio
#print axioms cut_order
#print axioms core_size
#print axioms band_energies
#print axioms flagged_length
#print axioms fixed_fractions

theorem energy_windows :
    (List.range 49).all (fun j =>
      let (v,a) := window j
      decide (0 < v ∧ (a = 21 ∨ a = 22) ∧ v < 2^585 * 15^a)) = true := by
  native_decide

#print axioms energy_windows
end FourBlockTrajectories
