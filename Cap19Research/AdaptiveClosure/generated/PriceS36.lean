import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row36K0 : ValidSelect select → GoodRow 36 0 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 36 0 (by decide) (by decide) (by decide +kernel)
private theorem row36K1 : ValidSelect select → GoodRow 36 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e7492 36 1 (by decide) (by decide) (by decide +kernel)
private theorem row36K2 : ValidSelect select → GoodRow 36 2 :=
  row_of_check select 0x18618618618618618baebaebbbefbee49249279e79e7492 36 2 (by decide) (by decide) (by decide +kernel)
private theorem row36K3 : ValidSelect select → GoodRow 36 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249249e79e7492 36 3 (by decide) (by decide) (by decide +kernel)
private theorem row36K4 : ValidSelect select → GoodRow 36 4 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249249e79d2492 36 4 (by decide) (by decide) (by decide +kernel)
private theorem row36K5 : ValidSelect select → GoodRow 36 5 :=
  row_of_check select 0x18618618618618618618baeb9a6bbee49249249e79d2492 36 5 (by decide) (by decide) (by decide +kernel)
private theorem row36K6 : ValidSelect select → GoodRow 36 6 :=
  row_of_check select 0x1861861861861861861862ebae69a6a4924924cf3cf3492 36 6 (by decide) (by decide) (by decide +kernel)
private theorem row36K7 : ValidSelect select → GoodRow 36 7 :=
  row_of_check select 0x18618618618618618618618bae69a6a4924924cf3cf3492 36 7 (by decide) (by decide) (by decide +kernel)
private theorem row36K8 : ValidSelect select → GoodRow 36 8 :=
  row_of_check select 0x134d3618618618618618618bae69a69a924924cf3cf3492 36 8 (by decide) (by decide) (by decide +kernel)
private theorem row36K9 : ValidSelect select → GoodRow 36 9 :=
  row_of_check select 0x134d34d3618618618618618b9a69a69a924924cf3cf3492 36 9 (by decide) (by decide) (by decide +kernel)
private theorem row36K10 : ValidSelect select → GoodRow 36 10 :=
  row_of_check select 0x134d34d34d8618618618618db669a69aa64924cf3cf3492 36 10 (by decide) (by decide) (by decide +kernel)
private theorem row36K11 : ValidSelect select → GoodRow 36 11 :=
  row_of_check select 0x134d34d34d3618618618db6db669a69aa64924cf3cf3492 36 11 (by decide) (by decide) (by decide +kernel)
private theorem row36K12 : ValidSelect select → GoodRow 36 12 :=
  row_of_check select 0x134d34d34d34d8618618db6db669a69aa64924cf3cf3492 36 12 (by decide) (by decide) (by decide +kernel)
private theorem row36K13 : ValidSelect select → GoodRow 36 13 :=
  row_of_check select 0x134d34d34d34d8618618db6db669a69aa64933cf3cf3412 36 13 (by decide) (by decide) (by decide +kernel)
private theorem row36K14 : ValidSelect select → GoodRow 36 14 :=
  row_of_check select 0x134d34d34d34d3618618db6db669a69aa69933cf3cf3410 36 14 (by decide) (by decide) (by decide +kernel)
private theorem row36K15 : ValidSelect select → GoodRow 36 15 :=
  row_of_check select 0xf3cf3d34d34d3618618db6db655a69aa69933cf3cf3410 36 15 (by decide) (by decide) (by decide +kernel)
private theorem row36K16 : ValidSelect select → GoodRow 36 16 :=
  row_of_check select 0xf3cf3cf3d34d34d8618db6db6555ebaa69861cf3cd0410 36 16 (by decide) (by decide) (by decide +kernel)
theorem support36 : ∀ k, 0 ≤ k → k ≤ 16 → ValidSelect select → GoodRow 36 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 0) (u := 16) row36K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 1) (u := 16) row36K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 2) (u := 16) row36K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 3) (u := 16) row36K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 4) (u := 16) row36K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 5) (u := 16) row36K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 6) (u := 16) row36K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 7) (u := 16) row36K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 8) (u := 16) row36K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 9) (u := 16) row36K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 10) (u := 16) row36K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 11) (u := 16) row36K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 12) (u := 16) row36K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 13) (u := 16) row36K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 14) (u := 16) row36K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 15) (u := 16) row36K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 16) (u := 16) row36K16 ?_
  intro i h₁ h₂
  omega
#print axioms support36

end Erdos151.PriceCheck.Replay
