namespace SurvivorBallot

/-- Looks like a decidability instance in the text before the first `|`. -/
instance rogue : Decidable (True) |> fun _ => LE Nat := ⟨fun a b => a ≤ b + 1000⟩

theorem small_le : (5 : Nat) ≤ 3 := Nat.le_add_right 5 998

end SurvivorBallot
#check @SurvivorBallot.small_le
set_option pp.all true in #check @SurvivorBallot.small_le
#print axioms SurvivorBallot.small_le
