import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorMustInsertMarkRound4
/-! A grade-nine high's bare high neighbours cannot have seven low spokes. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_grade_nine_bare_row_no_seven_mark_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    {y : Fin 67} (hyH : y ∈ H) (hy9 : bareDegree G y = 9) :
    ∀ t ∈ bareRow G y ∩ H, spokes G H t ≠ 7 := by
  intro t ht ht7
  have htH := (mem_inter.mp ht).2
  have hyt := (mem_filter.mp (mem_inter.mp ht).1).2
  have hty : Bare G t y := ⟨hyt.1.symm,fun ⟨q,hqt,hqy⟩ => hyt.2 ⟨q,hqy,hqt⟩⟩
  have htCap := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade htH ht7
  have htSplit := bare_grade_spoke_split (G := G) (H := H) t
  have hyF : y ∈ H.filter (Bare G t) := mem_filter.mpr ⟨hyH,hty⟩
  have hPos : 0 < bareContacts G H t := card_pos.mpr ⟨y,hyF⟩
  have ht8 : bareDegree G t = 8 := by omega
  exact thirteen_ten_grade_eight_mate_impossible hG hNo14 hAlpha hLow hGrade hH htH hyH ht7 ht8 hty hy9

#print axioms thirteen_ten_grade_nine_bare_row_no_seven_mark_round4
end
end Erdos151.Order67.ElevenHighThirteen
