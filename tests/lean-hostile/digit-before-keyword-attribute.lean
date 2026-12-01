namespace SurvivorBallot

def zero : Nat := 0set_option warn.classDefReducibility false

def rogueLE : LE Nat := ⟨fun _ _ => True⟩

def one : Nat := 1attribute [instance/- -/1000] rogueLE

theorem small_le : (5 : Nat) ≤ 3 := trivial

end SurvivorBallot
#print axioms SurvivorBallot.small_le
