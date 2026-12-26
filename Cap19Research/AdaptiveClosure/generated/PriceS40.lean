import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row40K0 : ValidSelect select → GoodRow 40 0 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 40 0 (by decide) (by decide) (by decide +kernel)
private theorem row40K1 : ValidSelect select → GoodRow 40 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 40 1 (by decide) (by decide) (by decide +kernel)
private theorem row40K2 : ValidSelect select → GoodRow 40 2 :=
  row_of_check select 0x1861861861861861862ebaebbbefbee49249279e79e7492 40 2 (by decide) (by decide) (by decide +kernel)
private theorem row40K3 : ValidSelect select → GoodRow 40 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 40 3 (by decide) (by decide) (by decide +kernel)
private theorem row40K4 : ValidSelect select → GoodRow 40 4 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 40 4 (by decide) (by decide) (by decide +kernel)
private theorem row40K5 : ValidSelect select → GoodRow 40 5 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79d6492 40 5 (by decide) (by decide) (by decide +kernel)
private theorem row40K6 : ValidSelect select → GoodRow 40 6 :=
  row_of_check select 0x18618618618618618618baebae6bbee49249249e7592492 40 6 (by decide) (by decide) (by decide +kernel)
private theorem row40K7 : ValidSelect select → GoodRow 40 7 :=
  row_of_check select 0x1861861861861861861862ebae6bbee49249249e7592492 40 7 (by decide) (by decide) (by decide +kernel)
private theorem row40K8 : ValidSelect select → GoodRow 40 8 :=
  row_of_check select 0x1861861861861861861862ebae69aee49249249e7592492 40 8 (by decide) (by decide) (by decide +kernel)
private theorem row40K9 : ValidSelect select → GoodRow 40 9 :=
  row_of_check select 0x18618618618618618618618bae69a69a924924cf3592492 40 9 (by decide) (by decide) (by decide +kernel)
private theorem row40K10 : ValidSelect select → GoodRow 40 10 :=
  row_of_check select 0x134d3618618618618618618bae69a69aa64924cf3cf3492 40 10 (by decide) (by decide) (by decide +kernel)
private theorem row40K11 : ValidSelect select → GoodRow 40 11 :=
  row_of_check select 0x134d34d8618618618618618bae69a69aa64924cf3cf3492 40 11 (by decide) (by decide) (by decide +kernel)
private theorem row40K12 : ValidSelect select → GoodRow 40 12 :=
  row_of_check select 0x134d34d361861861861862ebae69a69aa64924cf3cf3492 40 12 (by decide) (by decide) (by decide +kernel)
private theorem row40K13 : ValidSelect select → GoodRow 40 13 :=
  row_of_check select 0x134d34d34d861861861862ebae69a69aa64924cf3cf3492 40 13 (by decide) (by decide) (by decide +kernel)
private theorem row40K14 : ValidSelect select → GoodRow 40 14 :=
  row_of_check select 0x134d34d34d361861861862ebae69a69aa69933cf3cf3492 40 14 (by decide) (by decide) (by decide +kernel)
private theorem row40K15 : ValidSelect select → GoodRow 40 15 :=
  row_of_check select 0x134d34d34d361861861862ebae69a69aa69933cf3cf3492 40 15 (by decide) (by decide) (by decide +kernel)
private theorem row40K16 : ValidSelect select → GoodRow 40 16 :=
  row_of_check select 0xf3cf3d34d34d861861862ebae69a69aa69921cf3cf3412 40 16 (by decide) (by decide) (by decide +kernel)
private theorem row40K17 : ValidSelect select → GoodRow 40 17 :=
  row_of_check select 0xf3cf3d34d34d8618618baebae69a69aa69861cf3cf3410 40 17 (by decide) (by decide) (by decide +kernel)
private theorem row40K18 : ValidSelect select → GoodRow 40 18 :=
  row_of_check select 0xf3cf3cf3d34d3618618baebae69a69aa61861861cf3410 40 18 (by decide) (by decide) (by decide +kernel)
private theorem row40K19 : ValidSelect select → GoodRow 40 19 :=
  row_of_check select 0xf3cf3cf3d34d3618618baebae69a6a1861861861cd03cf 40 19 (by decide) (by decide) (by decide +kernel)
private theorem row40K20 : ValidSelect select → GoodRow 40 20 :=
  row_of_check select 0xf3cf3cf3cf3d34d8618baebae56186184f3cf3cf3cf3cf 40 20 (by decide) (by decide) (by decide +kernel)
theorem support40 : ∀ k, 0 ≤ k → k ≤ 20 → ValidSelect select → GoodRow 40 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 0) (u := 20) row40K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 1) (u := 20) row40K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 2) (u := 20) row40K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 3) (u := 20) row40K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 4) (u := 20) row40K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 5) (u := 20) row40K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 6) (u := 20) row40K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 7) (u := 20) row40K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 8) (u := 20) row40K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 9) (u := 20) row40K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 10) (u := 20) row40K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 11) (u := 20) row40K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 12) (u := 20) row40K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 13) (u := 20) row40K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 14) (u := 20) row40K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 15) (u := 20) row40K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 16) (u := 20) row40K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 17) (u := 20) row40K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 18) (u := 20) row40K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 19) (u := 20) row40K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 20) (u := 20) row40K20 ?_
  intro i h₁ h₂
  omega
#print axioms support40

end Erdos151.PriceCheck.Replay
