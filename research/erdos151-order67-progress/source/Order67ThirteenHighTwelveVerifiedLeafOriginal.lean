import Order67ThirteenHighTwelveGradeBoxOriginal
import Order67ThirteenHighTwelveRootedLeafTransportsAll

/-! Consume all 142 kernel-verified rooted transports on the labels of the original graph. -/
namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open RankTenJoint (selectedLabels)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_grade_box_has_supplied_profile {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {k m : Nat} {e : Fin 13 ↪ Fin 67} {lo cap : Array Nat} (ctx : ManyHigh.Context G H) (hH : H.card=13)
    (ha : G.indepNum=12) (hHigh : ∀ z ∈ H, 5≤bareDegree G z) (hImg : univ.map e=H)
    (hAdj : ∀ i j : Fin 13, (row (gradeRootRows k m) i).testBit j=true ↔ Bare G (e i) (e j))
    (h3 : (H.filter fun z => spokes G H z=8).card=3)
    (hM : 3584=setWord (selectedLabels e (H.filter fun z => spokes G H z=8)))
    (hBox : GradeBoxCovered k m lo cap) (hBounds : ∀ i : Fin 13,
      row lo i≤bareDegree G (e i) ∧ bareDegree G (e i)≤row cap i) :
    ∃ j : Fin 142, (gradeLeafAt j).core=k ∧ (gradeLeafAt j).pivot=m ∧ Realizes G H (gradeLeafAt j).target :=
  original_rooted_grade_box_has_profile ctx hH ha hHigh hImg hAdj h3 hM hBox hBounds all_142_rooted_grade_transports

#print axioms original_grade_box_has_supplied_profile
end Erdos151.Order67.RankTwelveProfile
