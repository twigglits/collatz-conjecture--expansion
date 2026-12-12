/-
Core Lean portions of docs/DICTIONARY-COST.md. The argument using the
p-adic subspace theorem and the growth limits is written in the note.
-/
namespace DictionaryCost

def wt : List Bool → Nat
  | [] => 0
  | false :: w => wt w
  | true :: w => wt w + 1

def offset : List Bool → Nat
  | [] => 0
  | false :: w => 2 * offset w
  | true :: w => 3^(wt w) + 2 * offset w

theorem weight_bound (w : List Bool) : wt w ≤ w.length := by
  induction w with
  | nil => simp [wt]
  | cons b w ih => cases b <;> simp [wt] <;> omega

theorem offset_bound (w : List Bool) :
    offset w + 2^w.length ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have := Nat.pow_le_pow_right (by decide : 3 > 0) (weight_bound w)
    cases b <;> simp only [offset, List.length_cons, Nat.pow_succ] <;> omega

theorem weight_append (u v : List Bool) : wt (u ++ v) = wt u + wt v := by
  induction u with
  | nil => simp [wt]
  | cons b w ih => cases b <;> simp [wt, ih] <;> omega

theorem offset_append (u v : List Bool) :
    offset (u ++ v) = 3^(wt v) * offset u + 2^u.length * offset v := by
  induction u with
  | nil => simp [offset]
  | cons b w ih =>
    cases b <;> simp only [List.cons_append, offset, weight_append, ih,
      List.length_cons, Nat.pow_succ, Nat.pow_add] <;> grind

/-- An actual shortcut path from x to y with a specified word. -/
inductive Path : Nat → List Bool → Nat → Prop where
  | nil (x) : Path x [] x
  | even {x y w} : Path x w y → Path (2*x) (false :: w) y
  | odd {x z y w} : 3*x+1 = 2*z → Path z w y → Path x (true :: w) y

theorem affine {x y : Nat} {w : List Bool} (h : Path x w y) :
    2^w.length * y = 3^(wt w) * x + offset w := by
  induction h with
  | nil => simp [wt, offset]
  | even h ih =>
    simp only [List.length_cons, Nat.pow_succ, wt, offset]
    grind
  | odd e h ih =>
    simp only [List.length_cons, wt, offset, Nat.pow_succ]
    grind

section Factors

variable {α : Type} {W : Nat → α}

def Same (W : Nat → α) (l i j : Nat) : Prop :=
  ∀ a < l, W (i+a) = W (j+a)

def Last (W : Nat → α) (N l i : Nat) : Prop :=
  i+l ≤ N ∧ ∀ j, j+l ≤ N → Same W l i j → j ≤ i

/-- A longer factor containing a last occurrence is itself last. -/
theorem last_extension {N l i n s : Nat} (last : Last W N l i)
    (hs : s ≤ i) (he : i+l ≤ s+n) (hN : s+n ≤ N) :
    Last W N n s := by
  refine ⟨hN, ?_⟩
  intro j hj eq
  have t := last.2 (j+(i-s)) (by omega) (by
    intro a ha
    have h := eq (i-s+a) (by omega)
    rwa [show s+(i-s+a) = i+a by omega, ← Nat.add_assoc j] at h)
  omega

/-- R contains the last starts of all n-factors. The distinct positions P
    covered by any last l-factors have cardinality at most |R| + n - 1. -/
theorem covered_positions {N n l : Nat} (hl : 0 < l) (hlen : 2*l ≤ n+1)
    (hn : n ≤ N) {P R : List Nat} (nd : P.Nodup)
    (full : ∀ s, Last W N n s → s ∈ R)
    (cover : ∀ q ∈ P, ∃ i, Last W N l i ∧ i ≤ q ∧ q < i+l) :
    P.length + 1 ≤ R.length + n := by
  let U := List.range (l-1) ++ R.map (fun s => s+(l-1)) ++
    (List.range (n-l)).map (fun a => N-n+l+a)
  have sub : P ⊆ U := by
    intro q hq
    obtain ⟨i, hi, h1, h2⟩ := cover q hq
    have h3 := hi.1
    simp only [U, List.mem_append, List.mem_range, List.mem_map]
    by_cases left : q < l-1
    · exact Or.inl (Or.inl left)
    by_cases right : N-n+l ≤ q
    · exact Or.inr ⟨q-(N-n+l), by omega, by omega⟩
    exact Or.inl (Or.inr ⟨q-(l-1),
      full _ (last_extension hi (by omega) (by omega) (by omega)), by omega⟩)
  have h := nd.length_le_of_subset sub
  simp only [U, List.length_append, List.length_map, List.length_range] at h
  omega

end Factors

#print axioms weight_bound
#print axioms offset_bound
#print axioms weight_append
#print axioms offset_append
#print axioms affine
#print axioms last_extension
#print axioms covered_positions
end DictionaryCost
