import Order67ElevenAnchorCataloguePhysical

/-! The arithmetic catalogue bounds the residual edge count at each size. -/

namespace Erdos151.Order67

def elevenProfileEdgeLimitCheck (p : List Nat) : Bool :=
  match p with
  | [_, z, e, _, _, _, _] => decide ((z = 4 → e ≤ 3) ∧ (z = 5 → e ≤ 7) ∧ (z = 6 → e ≤ 10))
  | _ => false

theorem eleven_profile_edge_limit_check :
    elevenAnchorProfiles73.all elevenProfileEdgeLimitCheck = true := by
  decide +kernel

theorem eleven_profile_edge_limits (effective z e c0 c1 c2 c3 : Nat)
    (h : [effective,z,e,c0,c1,c2,c3] ∈ elevenAnchorProfiles73) :
    (z = 4 → e ≤ 3) ∧ (z = 5 → e ≤ 7) ∧ (z = 6 → e ≤ 10) := by
  have hc := (List.all_eq_true.mp eleven_profile_edge_limit_check) _ h
  exact of_decide_eq_true hc

end Erdos151.Order67
