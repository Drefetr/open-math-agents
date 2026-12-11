import Order67ThirteenHighTenMAtMostTwoNoSelectedRootMarkNonadjRound4
import Order67ThirteenHighTenSevenGradeEightDegree
/-! The pinned mate forces nonbare ordinary edges absent from bare-only cuts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.TwelveHighEleven (nonbareOrdinary nonbare_ord_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_pinned_mate_three_nonbare_outside_rows_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    {K J : Finset (Fin 67)} {v z w : Fin 67}
    (hK : G.IsIndepSet K) (hJ : G.IsIndepSet J)
    (hvH : v ∈ H) (hvK : v ∉ K) (hwK : w ∈ K) (hwJ : w ∈ J)
    (hwH : w ∈ H) (hw8 : bareDegree G w = 8)
    (hzH : z ∈ H) (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w) :
    ¬ G.Adj z v ∧ 3 ≤ (nonbareOrdinary G w).card ∧
      nonbareOrdinary G w ⊆ univ \ (K ∪ J) := by
  have hNonadj := thirteen_ten_pinned_mark_root_ordinary_nonadjacent_round4
    hG hNo14 hAlpha hLow hB hvH hvK hwK hwH hzH hz7 hz8 hzw
  have hDegree := thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven
    hG hNo14 hAlpha hLow hB hH hzH hwH hz7 hz8 hzw
  have hSplit := nonbare_ord_card (G := G) w
  have hThree : 3 ≤ (nonbareOrdinary G w).card := by omega
  have hOutside : nonbareOrdinary G w ⊆ univ \ (K ∪ J) := by
    intro x hx
    have hwx : G.Adj w x := by
      have hh := (mem_filter.mp hx).1
      simpa [G.mem_neighborFinset] using hh
    have hxK : x ∉ K := fun hh => hK hwK hh hwx.ne hwx
    have hxJ : x ∉ J := fun hh => hJ hwJ hh hwx.ne hwx
    exact mem_sdiff.mpr ⟨mem_univ _,by simp [hxK,hxJ]⟩
  exact ⟨hNonadj,hThree,hOutside⟩
#print axioms thirteen_ten_pinned_mate_three_nonbare_outside_rows_round4
end
end Erdos151.Order67.ElevenHighThirteen
