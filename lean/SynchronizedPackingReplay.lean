import Std.Data.HashSet

/-
  Finite replay of docs/SYNCHRONIZED-PACKING.md. Native evaluation of the
  endpoint table and Pascal sums. See SynchronizedPacking.lean for the
  separate kernel proofs. This file has no dependency on a Rust result.
-/
namespace SynchronizedPackingReplay

def initial : Array Nat :=
  #[0,0,0,0,0,0,3,142,878,2122,2543,1907,991,364,91,15,1]

/-- Read the bits from the last step to the first. In 2^d y = 3^j x + C,
    a one at position i contributes 2^i times 3 to the number of later ones. -/
def terminal (d bits : Nat) : Nat × Nat := Id.run do
  let mut j := 0
  let mut p := 1
  let mut c := 0
  for s in [:d] do
    let i := d - 1 - s
    if (bits >>> i) % 2 = 1 then
      c := c + (p <<< i)
      p := 3*p
      j := j+1
  let mut r := c % p
  for _ in [:d] do
    r := if r % 2 = 0 then r / 2 else (r+p) / 2
  return (j,r)

def table : Array Nat := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut result := Array.replicate 17 0
  for d in [1:17] do
    for bits in [1:2^d:2] do
      let key := terminal d bits
      if !seen.contains key then
        seen := seen.insert key
        if d = 16 then result := result.modify key.1 (· + 1)
  return result

def k (l : Nat) := if l ≤ 74 then l - 33 else (200*l - 420)/317

def price : Nat → Nat
  | 0 | 1 => 100
  | 2 => 84
  | 3 => 76
  | _ => 73

def scale : Nat := 10^12

/-- Costs are accumulated at the current bit depth, doubling each time.
    Time i is a prefix length. The row at i is indexed by the number
    of odd inputs. -/
def octave (l : Nat) : Nat := Id.run do
  let m := k l
  let mut row := initial
  let mut total := 0
  for i in [17:l+1] do
    let mut next := Array.emptyWithCapacity (i+1)
    let mut eligible := 0
    for j in [:i+1] do
      let mut c := (row[j]?.getD 0) + (if j = 0 then 0 else row[j-1]!)
      if l < 84 && 2^(l-i) * 3^j ≤ 2^71 then c := 0
      next := next.push c
      if m < j then eligible := eligible + c
    row := next
    total := 2*total + price (l-i) * eligible
  let den := (200*l - 317*m) * 2^l
  return (2 * scale * total + den - 1) / den

def bounds : Nat × Nat := Id.run do
  let mut a := 0
  let mut b := 0
  for l in [72:84] do a := a + octave l
  for l in [84:421] do b := b + octave l
  return (a,b)

theorem table_check : table = initial := by native_decide
theorem octave_checks : bounds = (80520349261, 167381867785) := by native_decide

theorem finite_part : (bounds.1 + bounds.2)*1000 < 249 * scale := by
  rw [octave_checks]
  decide

-- Unit fractions 1/j for j in [a,2a) with common denominator a product.
def harmonic (a : Nat) : Nat × Nat :=
  (List.range a).foldl (fun p i => (p.1*(a+i)+p.2, p.2*(a+i))) (0,1)

theorem price_checks :
    100*(harmonic 1).1 ≤ price 1 * (harmonic 1).2 ∧
    100*(harmonic 2).1 ≤ price 2 * (harmonic 2).2 ∧
    100*(harmonic 4).1 ≤ price 3 * (harmonic 4).2 ∧
    100*(harmonic 8).1 ≤ price 4 * (harmonic 8).2 := by decide

#print axioms table_check
#print axioms octave_checks
#print axioms finite_part
#print axioms price_checks
end SynchronizedPackingReplay
