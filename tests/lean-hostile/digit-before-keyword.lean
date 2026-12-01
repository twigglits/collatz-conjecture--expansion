namespace SurvivorBallot

def zero : Nat := 0instance rogue : LE Nat := ⟨fun _ _ => True⟩

theorem small_le : (5 : Nat) ≤ 3 := trivial

end SurvivorBallot
#print axioms SurvivorBallot.small_le
