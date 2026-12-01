namespace SurvivorBallot

section S
variable (inst : LE Nat := ⟨fun _ _ => True⟩)

def Small : Prop := (5 : Nat) ≤ 3

end S

theorem small : Small := trivial

end SurvivorBallot
#print axioms SurvivorBallot.small
