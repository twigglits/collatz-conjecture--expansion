/-
  CHALLENGE FILE for lean/SurvivorLocalLaw.lean.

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
namespace SurvivorLocalLaw

/-- The number of ones of a word. -/
def lones : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + lones t

/-- `c` is a completion from the state `(s, k)`: after each letter of `c`, the
    length `s'` and the number of ones `k'` reached satisfy `2^s' < 3^k'`. -/
def Comp : Nat → Nat → List Bool → Prop
  | _, _, [] => True
  | s, k, b :: t =>
    2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧ Comp (s + 1) (k + (if b then 1 else 0)) t

instance decComp : (s k : Nat) → (c : List Bool) → Decidable (Comp s k c)
  | _, _, [] => isTrue trivial
  | s, k, b :: t =>
    have := decComp (s + 1) (k + (if b then 1 else 0)) t
    inferInstanceAs (Decidable (2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧
      Comp (s + 1) (k + (if b then 1 else 0)) t))

theorem comp_iff (c : List Bool) : ∀ (s k : Nat),
    Comp s k c ↔ ∀ i, i < c.length → 2 ^ (s + i + 1) < 3 ^ (k + lones (c.take (i + 1))) := sorry

/-- All words of length `n` with `a` ones. -/
def wordsK : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (wordsK n 0).map (fun t => false :: t)
  | n + 1, a + 1 =>
    (wordsK n a).map (fun t => true :: t) ++ (wordsK n (a + 1)).map (fun t => false :: t)

/-- The number of completions from `(s, k)` with `n` letters, `a` of them ones. -/
def N (s k n a : Nat) : Nat := (wordsK n a).countP (fun c => decide (Comp s k c))

theorem N_base (s k : Nat) : N s k 0 0 = 1 := sorry

theorem N_succ_zero (s k n : Nat) :
    N s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then N (s + 1) k n 0 else 0 := sorry

theorem N_succ_succ (s k n a : Nat) :
    N s k (n + 1) (a + 1) =
      (if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) n a else 0) +
        (if 2 ^ (s + 1) < 3 ^ k then N (s + 1) k n (a + 1) else 0) := sorry

theorem ratio_adjacent : ∀ (n a' z s k : Nat), a' + 1 + z = n →
    (a' + 1) * N s k n (a' + 1) ≤ (z + 1) * N s (k + 1) n a' := sorry

theorem N_begin_one (s k n a : Nat) :
    (wordsK (n + 1) (a + 1)).countP (fun c => decide (Comp s k c ∧ c.head? = some true)) =
      if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) n a else 0 := sorry

theorem one_probability (s k a' z : Nat) :
    (a' + 1) * N s k (a' + 1 + z) (a' + 1) ≤
      (a' + 1 + z) * (if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) (a' + z) a' else 0) := sorry

end SurvivorLocalLaw
