import Order67ElevenAnchorScore73Profile

/-! Arithmetic profiles for the surviving five-vertex, five-edge residue. -/
namespace Erdos151.Order67

private def fiveFiveProfileCheck : List Nat → Bool
  | [s, z, e, a, b, c, d] =>
    decide (z = 5 → e = 5 → ¬ (d = 9 ∧ 0 < c) →
      s = 73 ∧ [s,z,e,a,b,c,d] ∈
        [[73,5,5,0,0,4,7], [73,5,5,0,1,2,8], [73,5,5,0,2,0,9]])
  | _ => false

private theorem all_five_five_profiles_checked :
    elevenAnchorProfiles73.all fiveFiveProfileCheck = true := by decide +kernel

theorem eleven_five_five_live_rows {s z e a b c d : Nat}
    (h : [s,z,e,a,b,c,d] ∈ elevenAnchorProfiles73)
    (hz : z = 5) (he : e = 5) (hne : ¬ (d = 9 ∧ 0 < c)) :
    s = 73 ∧ [s,z,e,a,b,c,d] ∈
      [[73,5,5,0,0,4,7], [73,5,5,0,1,2,8], [73,5,5,0,2,0,9]] := by
  have hRow := (List.all_eq_true.mp all_five_five_profiles_checked) _ h
  change decide (z = 5 → e = 5 → ¬ (d = 9 ∧ 0 < c) →
    s = 73 ∧ [s,z,e,a,b,c,d] ∈
      [[73,5,5,0,0,4,7], [73,5,5,0,1,2,8], [73,5,5,0,2,0,9]]) = true at hRow
  exact of_decide_eq_true hRow hz he hne

end Erdos151.Order67
