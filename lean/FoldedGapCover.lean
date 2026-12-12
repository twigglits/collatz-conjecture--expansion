import MaskResonance

/-
  Finite gap and logarithm certificate for docs/STRICT-FOLDED-CONVEXITY.md.
  No correctness assumption about the bracket or window generators.
  The only native evaluation in this file is the concrete cover instance.
-/
namespace FoldedGapCover
open MaskResonance
set_option exponentiation.threshold 65536
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

structure Logs where
  scale : Nat
  lo2 : Nat
  hi2 : Nat
  lo3 : Nat
  hi3 : Nat

def left (z : Logs) (f : Bracket) : Nat := f.b*z.lo2 - f.a*z.hi3
def right (z : Logs) (f : Bracket) : Nat := f.c*z.lo3 - f.d*z.hi2

def count (l : Nat) : Nat :=
  let r := 127*(l-1)/306
  7^r * 3^(l-2*r)

def price (z : Logs) (s : Nat) (f : Bracket) (l : Nat) : Nat :=
  3 * left z f * s * 3^l

def fits (z : Logs) (s : Nat) (f : Bracket) (l : Nat) : Prop :=
  0 < l ∧
    (l+1)*price z s f l + count l*((l+1)*price z s f l + 2*f.a*z.scale) <
      s*price z s f l

instance (z : Logs) (s : Nat) (f : Bracket) (l : Nat) : Decidable (fits z s f l) := by
  unfold fits
  infer_instance

def accepted (z : Logs) (s : Nat) (f : Bracket) (l : Nat) : Prop :=
  0 < s ∧ 0 < f.a ∧ 0 < f.b ∧ 0 < f.c ∧ 0 < f.d ∧
  f.b * f.c = f.a * f.d + 1 ∧ 0 < left z f ∧ 0 < right z f ∧
  (f.a*z.scale ≤ 3*left z f * 2^71 ∨ fits z s f l)

instance (z : Logs) (s : Nat) (f : Bracket) (l : Nat) :
    Decidable (accepted z s f l) := by
  unfold accepted
  infer_instance

/-- A proposal only. Arithmetic on every proposed length gets rechecked. -/
def lengthFor (z : Logs) (s : Nat) (f : Bracket) : Nat := Id.run do
  if f.a*z.scale ≤ 3*left z f * 2^71 then return 0
  let t := s.log2
  if 256 ≤ t then return 2*t/3
  for j in [:t] do
    if fits z s f (j+1) then return j+1
  return 0

def propose (z : Logs) (f : Bracket) : Bracket :=
  if right z f < left z f then
    let q := left z f / (f.c*z.hi3 - f.d*z.lo2)
    let cap := if f.a < 2^256 then 1 else max 1 (f.a/f.c)
    advance true (min q cap) f
  else
    advance false (right z f / (f.b*z.hi2 - f.a*z.lo3)) f

def checkRows (z : Logs) (stop : Nat) : Nat → Nat → Bracket → Bool
  | 0, s, _ => decide (stop ≤ s)
  | fuel+1, s, f =>
    if stop ≤ s then true
    else decide (accepted z s f (lengthFor z s f)) &&
      checkRows z stop fuel (f.a + f.c) (propose z f)

theorem extract (z : Logs) (stop fuel s : Nat) (f : Bracket)
    (h : checkRows z stop fuel s f = true) (k : Nat) (hk : s ≤ k) (hend : k < stop) :
    ∃ (b : Bracket) (u l : Nat), u ≤ k ∧ k < b.a+b.c ∧ accepted z u b l := by
  induction fuel generalizing s f with
  | zero =>
    simp only [checkRows, decide_eq_true_eq] at h
    omega
  | succ fuel ih =>
    have hs : ¬ stop ≤ s := by omega
    simp only [checkRows, if_neg hs, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : k < f.a + f.c
    · exact ⟨f, s, lengthFor z s f, hk, he, h.1⟩
    · exact ih _ _ h.2 (by omega)

/-- Reciprocal version of the Farey bound. Here k counts odd values.
    N is the total halving count, possibly sharing factors with k. -/
theorem slope (z : Logs) (s : Nat) (f : Bracket) (l : Nat) (hg : accepted z s f l)
    (k N : Nat) (hk : k < f.a+f.c) (hu : f.d*k < N*f.c) : f.b*k ≤ N*f.a := by
  have hd := hg.2.2.2.2.2.1
  have hh := below_farey_lower (a := f.d) (b := f.c) (c := f.b) (d := f.a)
    (p := N) (N := k)
  by_cases h : f.b*k ≤ N*f.a
  · exact h
  have he : f.c*f.b = f.d*f.a+1 := by rw [Nat.mul_comm f.c, hd, Nat.mul_comm f.a]
  have := hh he (by omega) (by omega)
  omega

def precision : Nat := 32768
def termsUsed : Nat := 16384
def logs : Logs :=
  let x := dyadicSum 3 termsUsed precision
  let y := dyadicSum 2 termsUsed precision
  ⟨2^precision,x,x+termsUsed+1,y,y+termsUsed+1⟩

theorem fixed_bounds :
    (3*2^18 + 1)^306 < 2^(485+18*306) ∧
    2^(precision+1) < (2*termsUsed+1)*(2^2-1)*2^(2*termsUsed-1) ∧
    2^(precision+1) < (2*termsUsed+1)*(3^2-1)*3^(2*termsUsed-1) := by decide

def start : Bracket := ⟨1,2,1,1⟩

#print axioms extract
#print axioms slope
#print axioms fixed_bounds

theorem verified : checkRows logs (2^16000+1) 20000 1 start = true := by native_decide

theorem all_odd_periods (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 2^16000) :
    ∃ (b : Bracket) (u l : Nat), u ≤ k ∧ k < b.a+b.c ∧ accepted logs u b l :=
  extract logs _ _ _ _ verified k lo (Nat.lt_succ_of_le hi)

#print axioms verified
#print axioms all_odd_periods
end FoldedGapCover
