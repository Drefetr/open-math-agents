import Std

/-!
Complementary signs before and after insertion of bare edges.
The hypotheses separate the graph identities from the arithmetic.
-/
namespace Erdos151.Order67.Integration.Pair33

/-- Choose a sign before completion. P and N count active endpoints
    of the edited edges. J and K count subsequent bare incidences. -/
theorem reverse (D₀ D₁ D₂ e₀ e c₀ c P N J K : Nat)
    (edits : P + N + e + c = e₀ + c₀)
    (left : D₁ + P + J = D₀) (right : D₂ + N + K = D₀) :
    D₁ + D₂ + e₀ + c₀ ≤ 2*D₀ + e + c ∧
    (2*D₁ + e₀ + c₀ ≤ 2*D₀ + e + c ∨
     2*D₂ + e₀ + c₀ ≤ 2*D₀ + e + c) := by omega

/-- For an integer budget it suffices to look up one attaining minimum. -/
theorem partner (S : Nat → Prop) (least D budget : Nat)
    (mem : S least) (minimal : ∀ k, S k → least ≤ k) :
    (∃ k, S k ∧ D + k ≤ budget) ↔ D + least ≤ budget := by
  constructor
  · rintro ⟨k,hk,h⟩
    have := minimal k hk
    omega
  · exact fun h => ⟨least,mem,h⟩

/-- Only two original triples can have crossing count at least twelve.
    At a=31 the reduced H=33 floor is needed as well. -/
theorem promotions (a H r c₀ c : Nat)
    (size : H + a + r = 67) (floorA : 26 ≤ a) (floorH : 33 ≤ H)
    (stay : H = 33 → 33 ≤ a)
    (cut : c ≤ c₀) (small : c ≤ 11 → r ≤ 2)
    (exceptions : 12 ≤ c₀ → a = 31 ∨ a = 34) :
    r ≤ 2 ∧ 65 ≤ H + a ∧ H ≤ 41 := by omega

/-- In a three-vertex exterior support at cut twelve, write x≤y≤z.
    If x=y=5 the two vertices cannot be adjacent. The degree-six
    triangle obstruction is a separate graph input. -/
theorem three (x y z edges : Nat)
    (positive : 5 ≤ x) (sorted : x ≤ y ∧ y ≤ z)
    (simple : edges ≤ 3) (sum : x + y + z = 12 + 2*edges)
    (five : y = 5 → edges ≤ 2)
    (peel : z ≤ 7 → 30 ≤ 12 + x + y + z)
    (six : x = 6 → y = 6 → z = 6 → edges ≠ 3) :
    edges = 3 ∧ x = 5 ∧ y = 6 ∧ z = 7 := by omega

end Erdos151.Order67.Integration.Pair33

#print axioms Erdos151.Order67.Integration.Pair33.reverse
#print axioms Erdos151.Order67.Integration.Pair33.partner
#print axioms Erdos151.Order67.Integration.Pair33.promotions
#print axioms Erdos151.Order67.Integration.Pair33.three
