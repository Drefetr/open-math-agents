import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row42K0 : ValidSelect select → GoodRow 42 0 :=
  row_of_check select 0x18618618618bae65965965967befbee49249279e79e79d2 42 0 (by decide) (by decide) (by decide +kernel)
private theorem row42K1 : ValidSelect select → GoodRow 42 1 :=
  row_of_check select 0x18618618618618bae65966ebbbefbee49249279e79e79d2 42 1 (by decide) (by decide) (by decide +kernel)
private theorem row42K2 : ValidSelect select → GoodRow 42 2 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 42 2 (by decide) (by decide) (by decide +kernel)
private theorem row42K3 : ValidSelect select → GoodRow 42 3 :=
  row_of_check select 0x18618618618618618baebaebbbefbee49249279e79e79d2 42 3 (by decide) (by decide) (by decide +kernel)
private theorem row42K4 : ValidSelect select → GoodRow 42 4 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79e7492 42 4 (by decide) (by decide) (by decide +kernel)
private theorem row42K5 : ValidSelect select → GoodRow 42 5 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79e7492 42 5 (by decide) (by decide) (by decide +kernel)
private theorem row42K6 : ValidSelect select → GoodRow 42 6 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79e7492 42 6 (by decide) (by decide) (by decide +kernel)
private theorem row42K7 : ValidSelect select → GoodRow 42 7 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e7596492 42 7 (by decide) (by decide) (by decide +kernel)
private theorem row42K8 : ValidSelect select → GoodRow 42 8 :=
  row_of_check select 0x18618618618618618618baebae6bbee49249249e7596492 42 8 (by decide) (by decide) (by decide +kernel)
private theorem row42K9 : ValidSelect select → GoodRow 42 9 :=
  row_of_check select 0x1861861861861861861862ebae6bbef19249249e7592492 42 9 (by decide) (by decide) (by decide +kernel)
private theorem row42K10 : ValidSelect select → GoodRow 42 10 :=
  row_of_check select 0x1861861861861861861862ebae69aef1c649249e7592492 42 10 (by decide) (by decide) (by decide +kernel)
private theorem row42K11 : ValidSelect select → GoodRow 42 11 :=
  row_of_check select 0x134d3618618618618618baebae6bbedac64924e79592492 42 11 (by decide) (by decide) (by decide +kernel)
private theorem row42K12 : ValidSelect select → GoodRow 42 12 :=
  row_of_check select 0x134d34d8618618618618baebae69a69aa64924cf3596492 42 12 (by decide) (by decide) (by decide +kernel)
private theorem row42K13 : ValidSelect select → GoodRow 42 13 :=
  row_of_check select 0x134d34d3618618618618baebae69a69aa64924cf3cf3492 42 13 (by decide) (by decide) (by decide +kernel)
private theorem row42K14 : ValidSelect select → GoodRow 42 14 :=
  row_of_check select 0x134d34d34d8618618618baebae69a69aa64924cf3cf3492 42 14 (by decide) (by decide) (by decide +kernel)
private theorem row42K15 : ValidSelect select → GoodRow 42 15 :=
  row_of_check select 0x134d34d34d3618618618baebae69a69aa69924cf3cf3492 42 15 (by decide) (by decide) (by decide +kernel)
private theorem row42K16 : ValidSelect select → GoodRow 42 16 :=
  row_of_check select 0x134d34d34d3618618618baebae69a69aa69939cf3cf3492 42 16 (by decide) (by decide) (by decide +kernel)
private theorem row42K17 : ValidSelect select → GoodRow 42 17 :=
  row_of_check select 0xf3cf3d34d34d8618618baebae69a69aa69861cf3596492 42 17 (by decide) (by decide) (by decide +kernel)
private theorem row42K18 : ValidSelect select → GoodRow 42 18 :=
  row_of_check select 0xf3cf3d34d34d8618618baebae69a69aa69861861596412 42 18 (by decide) (by decide) (by decide +kernel)
private theorem row42K19 : ValidSelect select → GoodRow 42 19 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae69a69aa61861861596410 42 19 (by decide) (by decide) (by decide +kernel)
private theorem row42K20 : ValidSelect select → GoodRow 42 20 :=
  row_of_check select 0xf3cf3cf3d34d3618618baebae69a6a1861861861590410 42 20 (by decide) (by decide) (by decide +kernel)
private theorem row42K21 : ValidSelect select → GoodRow 42 21 :=
  row_of_check select 0xf3cf3cf3cf3d3618618baebae86186186184f3cf3cf3cf 42 21 (by decide) (by decide) (by decide +kernel)
private theorem row42K22 : ValidSelect select → GoodRow 42 22 :=
  row_of_check select 0xf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 42 22 (by decide) (by decide) (by decide +kernel)
theorem support42 : ∀ k, 0 ≤ k → k ≤ 22 → ValidSelect select → GoodRow 42 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 0) (u := 22) row42K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 1) (u := 22) row42K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 2) (u := 22) row42K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 3) (u := 22) row42K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 4) (u := 22) row42K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 5) (u := 22) row42K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 6) (u := 22) row42K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 7) (u := 22) row42K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 8) (u := 22) row42K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 9) (u := 22) row42K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 10) (u := 22) row42K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 11) (u := 22) row42K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 12) (u := 22) row42K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 13) (u := 22) row42K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 14) (u := 22) row42K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 15) (u := 22) row42K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 16) (u := 22) row42K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 17) (u := 22) row42K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 18) (u := 22) row42K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 19) (u := 22) row42K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 20) (u := 22) row42K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 21) (u := 22) row42K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 22) (u := 22) row42K22 ?_
  intro i h₁ h₂
  omega
#print axioms support42

end Erdos151.PriceCheck.Replay
