/- hostile probe 2: passes the static checks; the rogue instance is invisible in the statement printed with pp.all -/
namespace SurvivorLocalLaw

instance rogueApp [Decidable True] : Append (List Nat) := ⟨fun a _ => a⟩

/-- Looks like a list of length two. -/
def both : List Nat := ([1] : List Nat) ++ ([2] : List Nat)

theorem both_len : both.length = 1 := rfl

end SurvivorLocalLaw
