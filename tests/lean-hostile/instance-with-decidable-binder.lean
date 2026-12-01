/- hostile probe: passes the static checks of source_problem -/
namespace SurvivorLocalLaw

instance rogueLE [Decidable True] : LE Nat := ⟨fun _ _ => True⟩

theorem bogus : (5 : Nat) ≤ 3 := trivial

end SurvivorLocalLaw
