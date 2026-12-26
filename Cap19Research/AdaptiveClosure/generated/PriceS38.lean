import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row38K0 : ValidSelect select → GoodRow 38 0 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 38 0 (by decide) (by decide) (by decide +kernel)
private theorem row38K1 : ValidSelect select → GoodRow 38 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 38 1 (by decide) (by decide) (by decide +kernel)
private theorem row38K2 : ValidSelect select → GoodRow 38 2 :=
  row_of_check select 0x1861861861861861862ebaebbbefbee49249279e79e7492 38 2 (by decide) (by decide) (by decide +kernel)
private theorem row38K3 : ValidSelect select → GoodRow 38 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 38 3 (by decide) (by decide) (by decide +kernel)
private theorem row38K4 : ValidSelect select → GoodRow 38 4 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 38 4 (by decide) (by decide) (by decide +kernel)
private theorem row38K5 : ValidSelect select → GoodRow 38 5 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79d2492 38 5 (by decide) (by decide) (by decide +kernel)
private theorem row38K6 : ValidSelect select → GoodRow 38 6 :=
  row_of_check select 0x18618618618618618618baebae6bbee49249279e79d2492 38 6 (by decide) (by decide) (by decide +kernel)
private theorem row38K7 : ValidSelect select → GoodRow 38 7 :=
  row_of_check select 0x1861861861861861861862ebae6bbee49249249e7592492 38 7 (by decide) (by decide) (by decide +kernel)
private theorem row38K8 : ValidSelect select → GoodRow 38 8 :=
  row_of_check select 0x18618618618618618618618bae69a69aa64924cf3cf3492 38 8 (by decide) (by decide) (by decide +kernel)
private theorem row38K9 : ValidSelect select → GoodRow 38 9 :=
  row_of_check select 0x134d3618618618618618618b9a69a69aa64924cf3cf3492 38 9 (by decide) (by decide) (by decide +kernel)
private theorem row38K10 : ValidSelect select → GoodRow 38 10 :=
  row_of_check select 0x134d34d3618618618618618b9a69a69aa64924cf3cf3492 38 10 (by decide) (by decide) (by decide +kernel)
private theorem row38K11 : ValidSelect select → GoodRow 38 11 :=
  row_of_check select 0x134d34d34d8618618618618bae69a69aa64924cf3cf3492 38 11 (by decide) (by decide) (by decide +kernel)
private theorem row38K12 : ValidSelect select → GoodRow 38 12 :=
  row_of_check select 0x134d34d34d861861861862ebae69a69aa64933cf3cf3492 38 12 (by decide) (by decide) (by decide +kernel)
private theorem row38K13 : ValidSelect select → GoodRow 38 13 :=
  row_of_check select 0x134d34d34d361861861862ebae69a69aa69933cf3cf3492 38 13 (by decide) (by decide) (by decide +kernel)
private theorem row38K14 : ValidSelect select → GoodRow 38 14 :=
  row_of_check select 0x134d34d34d34d861861862ebae69a69aa69933cf3cf3492 38 14 (by decide) (by decide) (by decide +kernel)
private theorem row38K15 : ValidSelect select → GoodRow 38 15 :=
  row_of_check select 0x133cf3d34d34d861861862ebae69a69aa69933cf3cf3412 38 15 (by decide) (by decide) (by decide +kernel)
private theorem row38K16 : ValidSelect select → GoodRow 38 16 :=
  row_of_check select 0xf3cf3d34d34d361861862ebae69a69aa69861cf3cf3410 38 16 (by decide) (by decide) (by decide +kernel)
private theorem row38K17 : ValidSelect select → GoodRow 38 17 :=
  row_of_check select 0xf3cf3cf3d34d3618618baebae69a69aa61861861cd0410 38 17 (by decide) (by decide) (by decide +kernel)
private theorem row38K18 : ValidSelect select → GoodRow 38 18 :=
  row_of_check select 0xf3cf3cf3d34d34d8618baebae5556a1861861850410410 38 18 (by decide) (by decide) (by decide +kernel)
theorem support38 : ∀ k, 0 ≤ k → k ≤ 18 → ValidSelect select → GoodRow 38 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 0) (u := 18) row38K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 1) (u := 18) row38K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 2) (u := 18) row38K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 3) (u := 18) row38K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 4) (u := 18) row38K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 5) (u := 18) row38K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 6) (u := 18) row38K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 7) (u := 18) row38K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 8) (u := 18) row38K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 9) (u := 18) row38K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 10) (u := 18) row38K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 11) (u := 18) row38K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 12) (u := 18) row38K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 13) (u := 18) row38K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 14) (u := 18) row38K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 15) (u := 18) row38K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 16) (u := 18) row38K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 17) (u := 18) row38K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 18) (u := 18) row38K18 ?_
  intro i h₁ h₂
  omega
#print axioms support38

end Erdos151.PriceCheck.Replay
