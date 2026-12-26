import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row41K0 : ValidSelect select → GoodRow 41 0 :=
  row_of_check select 0x18618618618618bae659baebbbefbee49249279e79e79d2 41 0 (by decide) (by decide) (by decide +kernel)
private theorem row41K1 : ValidSelect select → GoodRow 41 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 41 1 (by decide) (by decide) (by decide +kernel)
private theorem row41K2 : ValidSelect select → GoodRow 41 2 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 41 2 (by decide) (by decide) (by decide +kernel)
private theorem row41K3 : ValidSelect select → GoodRow 41 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 41 3 (by decide) (by decide) (by decide +kernel)
private theorem row41K4 : ValidSelect select → GoodRow 41 4 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 41 4 (by decide) (by decide) (by decide +kernel)
private theorem row41K5 : ValidSelect select → GoodRow 41 5 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79e7492 41 5 (by decide) (by decide) (by decide +kernel)
private theorem row41K6 : ValidSelect select → GoodRow 41 6 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249249e79d6492 41 6 (by decide) (by decide) (by decide +kernel)
private theorem row41K7 : ValidSelect select → GoodRow 41 7 :=
  row_of_check select 0x18618618618618618618baebae6bbee49249249e7592492 41 7 (by decide) (by decide) (by decide +kernel)
private theorem row41K8 : ValidSelect select → GoodRow 41 8 :=
  row_of_check select 0x1861861861861861861862ebae6bbee49249249e7592492 41 8 (by decide) (by decide) (by decide +kernel)
private theorem row41K9 : ValidSelect select → GoodRow 41 9 :=
  row_of_check select 0x1861861861861861861862ebae69aeda9249249e7592492 41 9 (by decide) (by decide) (by decide +kernel)
private theorem row41K10 : ValidSelect select → GoodRow 41 10 :=
  row_of_check select 0x1861861861861861861862ebae69a69a924924cf3592492 41 10 (by decide) (by decide) (by decide +kernel)
private theorem row41K11 : ValidSelect select → GoodRow 41 11 :=
  row_of_check select 0x134d34d861861861861862ebae69a69aa64924cf3cf3492 41 11 (by decide) (by decide) (by decide +kernel)
private theorem row41K12 : ValidSelect select → GoodRow 41 12 :=
  row_of_check select 0x134d34d361861861861862ebae69a69aa64924cf3cf3492 41 12 (by decide) (by decide) (by decide +kernel)
private theorem row41K13 : ValidSelect select → GoodRow 41 13 :=
  row_of_check select 0x134d34d34d861861861862ebae69a69aa64924cf3cf3492 41 13 (by decide) (by decide) (by decide +kernel)
private theorem row41K14 : ValidSelect select → GoodRow 41 14 :=
  row_of_check select 0x134d34d34d861861861862ebae69a69aa69924cf3cf3492 41 14 (by decide) (by decide) (by decide +kernel)
private theorem row41K15 : ValidSelect select → GoodRow 41 15 :=
  row_of_check select 0x134d34d34d361861861862ebae69a69aa69924cf3cf3492 41 15 (by decide) (by decide) (by decide +kernel)
private theorem row41K16 : ValidSelect select → GoodRow 41 16 :=
  row_of_check select 0x133cf3d34d3618618618baebae69a69aa69933cf3cf3492 41 16 (by decide) (by decide) (by decide +kernel)
private theorem row41K17 : ValidSelect select → GoodRow 41 17 :=
  row_of_check select 0xf3cf3d34d34d8618618baebae69a69aa69861cf3cf3412 41 17 (by decide) (by decide) (by decide +kernel)
private theorem row41K18 : ValidSelect select → GoodRow 41 18 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae69a69aa69861861596410 41 18 (by decide) (by decide) (by decide +kernel)
private theorem row41K19 : ValidSelect select → GoodRow 41 19 :=
  row_of_check select 0xf3cf3cf3d34d3618618baebae69a69a861861861596410 41 19 (by decide) (by decide) (by decide +kernel)
private theorem row41K20 : ValidSelect select → GoodRow 41 20 :=
  row_of_check select 0xf3cf3cf3d33d3618618baebae86186186186184f3cf3cf 41 20 (by decide) (by decide) (by decide +kernel)
private theorem row41K21 : ValidSelect select → GoodRow 41 21 :=
  row_of_check select 0xf3cf3cf3cf3d34d860f3cf3cf3cf3cf3cf3cf3cf3cf3cf 41 21 (by decide) (by decide) (by decide +kernel)
theorem support41 : ∀ k, 0 ≤ k → k ≤ 21 → ValidSelect select → GoodRow 41 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 0) (u := 21) row41K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 1) (u := 21) row41K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 2) (u := 21) row41K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 3) (u := 21) row41K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 4) (u := 21) row41K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 5) (u := 21) row41K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 6) (u := 21) row41K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 7) (u := 21) row41K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 8) (u := 21) row41K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 9) (u := 21) row41K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 10) (u := 21) row41K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 11) (u := 21) row41K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 12) (u := 21) row41K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 13) (u := 21) row41K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 14) (u := 21) row41K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 15) (u := 21) row41K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 16) (u := 21) row41K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 17) (u := 21) row41K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 18) (u := 21) row41K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 19) (u := 21) row41K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 20) (u := 21) row41K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 21) (u := 21) row41K21 ?_
  intro i h₁ h₂
  omega
#print axioms support41

end Erdos151.PriceCheck.Replay
