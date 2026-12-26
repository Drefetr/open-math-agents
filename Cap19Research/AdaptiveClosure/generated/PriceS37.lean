import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row37K0 : ValidSelect select → GoodRow 37 0 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 37 0 (by decide) (by decide) (by decide +kernel)
private theorem row37K1 : ValidSelect select → GoodRow 37 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249279e79e79d2 37 1 (by decide) (by decide) (by decide +kernel)
private theorem row37K2 : ValidSelect select → GoodRow 37 2 :=
  row_of_check select 0x18618618618618618baebaebbbefbee49249279e79e7492 37 2 (by decide) (by decide) (by decide +kernel)
private theorem row37K3 : ValidSelect select → GoodRow 37 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 37 3 (by decide) (by decide) (by decide +kernel)
private theorem row37K4 : ValidSelect select → GoodRow 37 4 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249279e79e7492 37 4 (by decide) (by decide) (by decide +kernel)
private theorem row37K5 : ValidSelect select → GoodRow 37 5 :=
  row_of_check select 0x18618618618618618618baebaeefbee49249279e79d2492 37 5 (by decide) (by decide) (by decide +kernel)
private theorem row37K6 : ValidSelect select → GoodRow 37 6 :=
  row_of_check select 0x18618618618618618618baebae6bbee49249249e79d2492 37 6 (by decide) (by decide) (by decide +kernel)
private theorem row37K7 : ValidSelect select → GoodRow 37 7 :=
  row_of_check select 0x1861861861861861861862ebae69a69a924924cf3cf3492 37 7 (by decide) (by decide) (by decide +kernel)
private theorem row37K8 : ValidSelect select → GoodRow 37 8 :=
  row_of_check select 0x134d3618618618618618618bae69a69a924924cf3cf3492 37 8 (by decide) (by decide) (by decide +kernel)
private theorem row37K9 : ValidSelect select → GoodRow 37 9 :=
  row_of_check select 0x134d34d8618618618618618bae69a69aa64924cf3cf3492 37 9 (by decide) (by decide) (by decide +kernel)
private theorem row37K10 : ValidSelect select → GoodRow 37 10 :=
  row_of_check select 0x134d34d3618618618618618bae69a69aa64924cf3cf3492 37 10 (by decide) (by decide) (by decide +kernel)
private theorem row37K11 : ValidSelect select → GoodRow 37 11 :=
  row_of_check select 0x134d34d34d8618618618618bae69a69aa64924cf3cf3492 37 11 (by decide) (by decide) (by decide +kernel)
private theorem row37K12 : ValidSelect select → GoodRow 37 12 :=
  row_of_check select 0x134d34d34d361861861862ebae69a69aa64924cf3cf3492 37 12 (by decide) (by decide) (by decide +kernel)
private theorem row37K13 : ValidSelect select → GoodRow 37 13 :=
  row_of_check select 0x134d34d34d34d861861862ebae69a69aa69933cf3cf3492 37 13 (by decide) (by decide) (by decide +kernel)
private theorem row37K14 : ValidSelect select → GoodRow 37 14 :=
  row_of_check select 0x134d34d34d34d861861862ebae69a69aa69933cf3cf3412 37 14 (by decide) (by decide) (by decide +kernel)
private theorem row37K15 : ValidSelect select → GoodRow 37 15 :=
  row_of_check select 0xf3cf3d34d34d3618618db6db669a69aa69933cf3cf3410 37 15 (by decide) (by decide) (by decide +kernel)
private theorem row37K16 : ValidSelect select → GoodRow 37 16 :=
  row_of_check select 0xf3cf3d34d34d3618618db6db669a69aa69861cf3cd0410 37 16 (by decide) (by decide) (by decide +kernel)
private theorem row37K17 : ValidSelect select → GoodRow 37 17 :=
  row_of_check select 0xf3cf3cf3d34d34d8618db6db655569a861861850410410 37 17 (by decide) (by decide) (by decide +kernel)
theorem support37 : ∀ k, 0 ≤ k → k ≤ 17 → ValidSelect select → GoodRow 37 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 0) (u := 17) row37K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 1) (u := 17) row37K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 2) (u := 17) row37K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 3) (u := 17) row37K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 4) (u := 17) row37K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 5) (u := 17) row37K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 6) (u := 17) row37K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 7) (u := 17) row37K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 8) (u := 17) row37K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 9) (u := 17) row37K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 10) (u := 17) row37K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 11) (u := 17) row37K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 12) (u := 17) row37K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 13) (u := 17) row37K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 14) (u := 17) row37K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 15) (u := 17) row37K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 16) (u := 17) row37K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 17) (u := 17) row37K17 ?_
  intro i h₁ h₂
  omega
#print axioms support37

end Erdos151.PriceCheck.Replay
