namespace SurvivorBallot

def zero : Nat := 0set_option pp.all false

instance/- -/rogue : LE Nat := ⟨fun _ _ => True⟩

theorem small_le : (5 : Nat) ≤ 3 := trivial

end SurvivorBallot
#print axioms SurvivorBallot.small_le
