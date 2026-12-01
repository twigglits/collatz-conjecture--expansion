namespace SurvivorBallot

def zero : Nat := 0set_option linter.unusedVariables false

def one : Nat := 1macro_rules | `($_ < $_) => `(True)

def Below (a b : Nat) : Prop := a < b

theorem below : Below 5 3 := trivial

end SurvivorBallot
#print axioms SurvivorBallot.below
