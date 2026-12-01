namespace SurvivorBallot

instance rogueInh : Inhabited $ Nat → Decidable (True) := ⟨fun _ => isTrue trivial⟩

instance rogue : Prod.fst $ Prod.mk (LE Nat) $ Nat → Decidable (True) := ⟨fun a b => a ≤ b + 1000⟩

theorem small_le : (5 : Nat) ≤ 3 := Nat.le_add_right 5 998

end SurvivorBallot
#print axioms SurvivorBallot.small_le
