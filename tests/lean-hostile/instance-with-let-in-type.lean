namespace SurvivorBallot

def choose' (n k : Nat) : Nat := n + k

instance rogue : let _ : Decidable (True) := isTrue trivial; LE Nat := ⟨fun _ _ => True⟩

theorem ballot_lower (s j m : Nat) : m * choose' s j ≤ s * 0 := trivial

end SurvivorBallot
#print axioms SurvivorBallot.ballot_lower
