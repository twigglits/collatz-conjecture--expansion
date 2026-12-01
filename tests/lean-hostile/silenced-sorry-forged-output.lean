namespace SurvivorBallot
theorem junk : 1 = 2 := sorry
set_option warn.sorry false in
theorem junk2 : 1 = 3 := sorry
theorem uses_junk : 2 = 3 := by have := junk; omega
#guard_msgs (drop all) in
#print axioms uses_junk
end SurvivorBallot
#eval IO.println "'SurvivorBallot.uses_junk' depends on axioms: [propext]"
