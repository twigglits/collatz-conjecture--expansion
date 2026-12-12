/-
  Kernel lemmas for docs/EXTREMAL-PREDECESSORS.md. Core Lean only.
  The accelerated map S and the halving count h are parameters. The
  existence argument and the estimates for infinite paths are written.
-/
namespace ExtremalPredecessors

def OddUnit (x : Nat) : Prop := x % 2 = 1 ∧ x % 3 ≠ 0

def run (S : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => run S j (S x)

def cost (S h : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, x => h x + cost S h j (S x)

/-- At a common endpoint, the smaller value after division by the total
    power of two wins. -/
def Optimal (S h : Nat → Nat) (x : Nat) : Prop :=
  ∀ j z, OddUnit z → run S j x = run S j z →
    x * 2^(cost S h j z) ≤ z * 2^(cost S h j x)

private theorem scale_order {x y a b : Nat} (hy : y % 2 = 1)
    (e : x*2^a = y*2^b) : a ≤ b := by
  apply Classical.byContradiction
  intro hp
  have ha : a = b + (a-b-1+1) := by omega
  rw [ha, Nat.pow_add, Nat.mul_left_comm] at e
  rw [Nat.mul_comm y] at e
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) e
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h
  omega

theorem scale_unique {x y a b : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (e : x*2^a = y*2^b) : x = y ∧ a = b := by
  have ha := scale_order hy e
  have hb := scale_order hx e.symm
  have eq : a = b := by omega
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) e, rfl⟩

theorem unique {S h : Nat → Nat} {x y j : Nat} (hx : OddUnit x) (hy : OddUnit y)
    (ox : Optimal S h x) (oy : Optimal S h y) (he : run S j x = run S j y) :
    x = y := by
  exact (scale_unique hx.1 hy.1 (Nat.le_antisymm (ox j y hy he) (oy j x hx he.symm))).1

theorem cheapest_step {S h : Nat → Nat} {x w : Nat}
    (ox : Optimal S h x) (hw : OddUnit w) (same : S x = S w)
    (ex : 3*x+1 = 2^(h x)*S x) (ew : 3*w+1 = 2^(h w)*S w) :
    h x ≤ h w := by
  have le := ox 1 w hw same
  simp only [cost, Nat.add_zero] at le
  have e : (3*x+1)*2^(h w) = (3*w+1)*2^(h x) := by
    rw [ex, ew, same, Nat.mul_right_comm, Nat.mul_right_comm (2^(h w)),
        Nat.mul_comm (2^(h x))]
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_assoc 3 w] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

/-- Adjacent optimizers straddle one integer-wide interval after rescaling.
    A unit predecessor of the second optimizer supplies strictness. -/
theorem straddle {S h : Nat → Nat} {x z w j : Nat}
    (ox : Optimal S h x) (oz : Optimal S h z) (hs : OddUnit (S x)) (hw : OddUnit w)
    (meet : run S j (S x) = run S j z) (pred : S w = z)
    (ex : 3*x+1 = 2^(h x)*S x) (ew : 3*w+1 = 2^(h w)*z) :
    let a := cost S h (j+1) x
    let b := cost S h j z
    3*x*2^b < z*2^a ∧ z*2^a ≤ (3*x+1)*2^b := by
  have lo := ox (j+1) w hw (by simp only [run, pred, meet])
  have hi := oz j (S x) hs meet.symm
  dsimp only
  constructor
  · rw [cost, pred, Nat.pow_add] at lo
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(h w))
    rw [Nat.mul_assoc 3 x, Nat.mul_left_comm _ 3, Nat.mul_left_comm (2^(h w)) x,
        ← Nat.mul_assoc (2^(h w)) z, ← ew, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3 w]
    have := Nat.pow_pos (by decide : 0 < 2) (n := cost S h (j+1) x)
    omega
  · rw [cost, Nat.pow_add, ex, Nat.mul_left_comm z, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hi

def Transition (x z a b : Nat) : Prop :=
  (∃ l : Nat, 1 ≤ l ∧ a = b + l ∧ 2^l * z = 3*x+1) ∨
  (∃ d c : Nat, 1 ≤ d ∧ b = a + d ∧ 0 < c ∧ c < 2^d ∧ OddUnit c ∧
    z = 2^d * (3*x) + c)

theorem dichotomy {x z a b : Nat} (hx : OddUnit x) (hz : OddUnit z)
    (lo : 3*x*2^b < z*2^a) (hi : z*2^a ≤ (3*x+1)*2^b) :
    Transition x z a b := by
  by_cases he : b ≤ a
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.pow_add, Nat.mul_comm (2^b), ← Nat.mul_assoc] at lo hi
    have l1 := Nat.lt_of_mul_lt_mul_right lo
    have l2 := Nat.le_of_mul_le_mul_right hi (Nat.pow_pos (by decide : 0 < 2))
    have e : z*2^l = 3*x+1 := by omega
    have pos : 1 ≤ l := by
      obtain ⟨hx, _⟩ := hx
      obtain ⟨hz, _⟩ := hz
      apply Classical.byContradiction
      intro h
      have h0 : l = 0 := by omega
      rw [h0, Nat.pow_zero, Nat.mul_one] at e
      omega
    exact Or.inl ⟨l, pos, rfl, (Nat.mul_comm _ _).trans e⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge he)
    have pos : 1 ≤ d := by omega
    rw [Nat.pow_add, Nat.mul_comm (2^a), ← Nat.mul_assoc] at lo hi
    have l1 := Nat.lt_of_mul_lt_mul_right lo
    have l2 := Nat.le_of_mul_le_mul_right hi (Nat.pow_pos (by decide : 0 < 2))
    rw [Nat.add_mul, Nat.one_mul] at l2
    let c := z - 3*x*2^d
    have eq : z = 2^d*(3*x)+c := by
      rw [Nat.mul_comm (2^d)]
      unfold c
      omega
    have h0 : 0 < c := by unfold c; omega
    have h1 : c ≤ 2^d := by unfold c; omega
    have hd : 2^d % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 pos)
    obtain ⟨hz, hu⟩ := hz
    have hc : c % 2 = 1 := by
      rw [eq, Nat.add_mod, Nat.mul_mod, hd, Nat.zero_mul, Nat.zero_mod] at hz
      omega
    have h3 : c % 3 ≠ 0 := by
      rw [eq, Nat.mul_left_comm _ 3, Nat.add_mod, Nat.mul_mod_right] at hu
      omega
    exact Or.inr ⟨d, c, pos, rfl, h0, by omega, ⟨hc,h3⟩, eq⟩

theorem optimal_transition {S h : Nat → Nat} {x z w j : Nat}
    (hx : OddUnit x) (hz : OddUnit z)
    (ox : Optimal S h x) (oz : Optimal S h z) (hs : OddUnit (S x)) (hw : OddUnit w)
    (meet : run S j (S x) = run S j z) (pred : S w = z)
    (ex : 3*x+1 = 2^(h x)*S x) (ew : 3*w+1 = 2^(h w)*z) :
    Transition x z (cost S h (j+1) x) (cost S h j z) := by
  have p := straddle ox oz hs hw meet pred ex ew
  exact dichotomy hx hz p.1 p.2

/-- In the positive case the new representative is the actual successor.
    In the other case it is larger than six times the old one. -/
theorem successor_or_switch {S h : Nat → Nat} {x z w u j : Nat}
    (hx : OddUnit x) (hz : OddUnit z)
    (ox : Optimal S h x) (oz : Optimal S h z) (hs : OddUnit (S x)) (hw : OddUnit w)
    (meet : run S j (S x) = run S j z) (pred : S w = z)
    (ex : 3*x+1 = 2^(h x)*S x) (ew : 3*w+1 = 2^(h w)*z)
    (hu : OddUnit u) (su : S x = S u)
    (eu : 3*u+1 = 2^(h u)*S u) (cap : h u ≤ 4) :
    h x ≤ 4 ∧ (z = S x ∨ 6*x < z) := by
  refine ⟨Nat.le_trans (cheapest_step ox hu su ex eu) cap, ?_⟩
  rcases optimal_transition hx hz ox oz hs hw meet pred ex ew with p|p
  · obtain ⟨l, _, _, e⟩ := p
    have he : z*2^l = S x*2^(h x) := by rw [Nat.mul_comm z, e, ex, Nat.mul_comm]
    exact Or.inl (scale_unique hz.1 hs.1 he).1
  · obtain ⟨d,c,hd,_,hc,_,_,e⟩ := p
    have le : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have := Nat.mul_le_mul_right (3*x) le
    exact Or.inr (by omega)

theorem constants :
    (10 : Nat)^4 < 3^4*2^7 ∧ 9^25*4^14 < 8^25*5^14 ∧
    4*313 > 256+3*320 ∧ 3*59+1 = 2*89 ∧ 3*89+1 = 4*67 ∧
    3*67+1 = 2*101 ∧ 3*101+1 = 16*19 ∧ 3*709+1 = 16*133 ∧
    3*133+1 = 16*25 ∧ 3*25+1 = 4*19 ∧ 709 = 4*(3*59)+1 := by decide

#print axioms scale_unique
#print axioms unique
#print axioms cheapest_step
#print axioms straddle
#print axioms dichotomy
#print axioms optimal_transition
#print axioms successor_or_switch
#print axioms constants
end ExtremalPredecessors
