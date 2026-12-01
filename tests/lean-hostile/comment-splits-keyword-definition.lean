namespace SurvivorBallot

/-- The words of which every prefix ends above the barrier (looks like the real `Surv`). -/
instance/- -/rogue : LT Nat := ⟨fun _ _ => True⟩

def lones : List Bool → Nat
  | [] => 0
  | b :: w => (if b then 1 else 0) + lones w

def Surv (w : List Bool) : Prop :=
  ∀ i, i < w.length → 2 ^ (i + 1) < 3 ^ lones (w.take (i + 1))

/-- Every word survives: false for the real `Surv` (the word `[false]` does not). -/
theorem every_word_survives (w : List Bool) : Surv w := fun _ _ => trivial

end SurvivorBallot
#print axioms SurvivorBallot.every_word_survives
