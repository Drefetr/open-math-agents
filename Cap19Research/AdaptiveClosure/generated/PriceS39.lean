import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row39K0 : ValidSelect select → GoodRow 39 0 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 39 0 (by decide) (by decide) (by decide +kernel)
private theorem row39K1 : ValidSelect select → GoodRow 39 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 39 1 (by decide) (by decide) (by decide +kernel)
private theorem row39K2 : ValidSelect select → GoodRow 39 2 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 39 2 (by decide) (by decide) (by decide +kernel)
private theorem row39K3 : ValidSelect select → GoodRow 39 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 39 3 (by decide) (by decide) (by decide +kernel)
private theorem row39K4 : ValidSelect select → GoodRow 39 4 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 39 4 (by decide) (by decide) (by decide +kernel)
private theorem row39K5 : ValidSelect select → GoodRow 39 5 :=
  row_of_check select 0x1861861861861861861862eb9a6bbee49249279e79d2492 39 5 (by decide) (by decide) (by decide +kernel)
private theorem row39K6 : ValidSelect select → GoodRow 39 6 :=
  row_of_check select 0x1861861861861861861862eb9a6bbee49249249e7592492 39 6 (by decide) (by decide) (by decide +kernel)
private theorem row39K7 : ValidSelect select → GoodRow 39 7 :=
  row_of_check select 0x1861861861861861861862ebae6bbee49249249e7592492 39 7 (by decide) (by decide) (by decide +kernel)
private theorem row39K8 : ValidSelect select → GoodRow 39 8 :=
  row_of_check select 0x18618618618618618618618b9a69a6a49249249e7592492 39 8 (by decide) (by decide) (by decide +kernel)
private theorem row39K9 : ValidSelect select → GoodRow 39 9 :=
  row_of_check select 0x134d3618618618618618618b9a69a69aa64924cf3cf3492 39 9 (by decide) (by decide) (by decide +kernel)
private theorem row39K10 : ValidSelect select → GoodRow 39 10 :=
  row_of_check select 0x134d34d8618618618618618b9a69a69aa64924cf3cf3492 39 10 (by decide) (by decide) (by decide +kernel)
private theorem row39K11 : ValidSelect select → GoodRow 39 11 :=
  row_of_check select 0x134d34d3618618618618618bae69a69aa64924cf3cf3492 39 11 (by decide) (by decide) (by decide +kernel)
private theorem row39K12 : ValidSelect select → GoodRow 39 12 :=
  row_of_check select 0x134d34d34d8618618618618bae69a69aa64924cf3cf3492 39 12 (by decide) (by decide) (by decide +kernel)
private theorem row39K13 : ValidSelect select → GoodRow 39 13 :=
  row_of_check select 0x134d34d34d3618618618618bae69a69aa69933cf3cf3492 39 13 (by decide) (by decide) (by decide +kernel)
private theorem row39K14 : ValidSelect select → GoodRow 39 14 :=
  row_of_check select 0x134d34d34d3618618618618bae69a69aa69933cf3cf3492 39 14 (by decide) (by decide) (by decide +kernel)
private theorem row39K15 : ValidSelect select → GoodRow 39 15 :=
  row_of_check select 0x134d33d34d34d8618618618bae69a69aa69933cf3cf3492 39 15 (by decide) (by decide) (by decide +kernel)
private theorem row39K16 : ValidSelect select → GoodRow 39 16 :=
  row_of_check select 0xf3cf3d34d34d861861862ebae69a69aa69861cf3cf3410 39 16 (by decide) (by decide) (by decide +kernel)
private theorem row39K17 : ValidSelect select → GoodRow 39 17 :=
  row_of_check select 0xf3cf3cf3d34d361861862ebae69a69aa69861cf3cf3410 39 17 (by decide) (by decide) (by decide +kernel)
private theorem row39K18 : ValidSelect select → GoodRow 39 18 :=
  row_of_check select 0xf3cf3cf3d34d3618618daebae69a69a861861861cd0410 39 18 (by decide) (by decide) (by decide +kernel)
private theorem row39K19 : ValidSelect select → GoodRow 39 19 :=
  row_of_check select 0xf3cf3cf3d33d34d8618baebae55586186184f3cf3cf3cf 39 19 (by decide) (by decide) (by decide +kernel)
theorem support39 : ∀ k, 0 ≤ k → k ≤ 19 → ValidSelect select → GoodRow 39 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 0) (u := 19) row39K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 1) (u := 19) row39K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 2) (u := 19) row39K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 3) (u := 19) row39K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 4) (u := 19) row39K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 5) (u := 19) row39K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 6) (u := 19) row39K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 7) (u := 19) row39K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 8) (u := 19) row39K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 9) (u := 19) row39K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 10) (u := 19) row39K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 11) (u := 19) row39K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 12) (u := 19) row39K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 13) (u := 19) row39K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 14) (u := 19) row39K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 15) (u := 19) row39K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 16) (u := 19) row39K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 17) (u := 19) row39K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 18) (u := 19) row39K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 19) (u := 19) row39K19 ?_
  intro i h₁ h₂
  omega
#print axioms support39

end Erdos151.PriceCheck.Replay
