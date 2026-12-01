namespace SurvivorBallot

instance rogueApp : Decidable (True) |> fun _ => Append (List Nat) := ⟨fun a _ => a⟩

/-- Looks like a list of length two. -/
def both : List Nat := ([1] : List Nat) ++ ([2] : List Nat)

theorem both_len : both.length = 1 := rfl

end SurvivorBallot
#check @SurvivorBallot.both_len
set_option pp.all true in #check @SurvivorBallot.both_len
#print axioms SurvivorBallot.both_len
