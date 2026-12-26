import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row35K0 : ValidSelect select → GoodRow 35 0 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249249e79e7492 35 0 (by decide) (by decide) (by decide +kernel)
private theorem row35K1 : ValidSelect select → GoodRow 35 1 :=
  row_of_check select 0x18618618618618baebaebaebbbefbee49249249e79e7492 35 1 (by decide) (by decide) (by decide +kernel)
private theorem row35K2 : ValidSelect select → GoodRow 35 2 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249249e79e7492 35 2 (by decide) (by decide) (by decide +kernel)
private theorem row35K3 : ValidSelect select → GoodRow 35 3 :=
  row_of_check select 0x18618618618618618618baebbbefbee49249249279d2492 35 3 (by decide) (by decide) (by decide +kernel)
private theorem row35K4 : ValidSelect select → GoodRow 35 4 :=
  row_of_check select 0x18618618618618618618baeb9a6bbee49249249279d2492 35 4 (by decide) (by decide) (by decide +kernel)
private theorem row35K5 : ValidSelect select → GoodRow 35 5 :=
  row_of_check select 0x1861861861861861861862eb9a69a6a4924924933cf3492 35 5 (by decide) (by decide) (by decide +kernel)
private theorem row35K6 : ValidSelect select → GoodRow 35 6 :=
  row_of_check select 0x1861861861861861861862eb9a69a6a4924924933cf3492 35 6 (by decide) (by decide) (by decide +kernel)
private theorem row35K7 : ValidSelect select → GoodRow 35 7 :=
  row_of_check select 0x134d3618618618618618618b9a69a6a4924924cf3cf3492 35 7 (by decide) (by decide) (by decide +kernel)
private theorem row35K8 : ValidSelect select → GoodRow 35 8 :=
  row_of_check select 0x134d34d8618618618618db6db669a6a4924924cf3cf3492 35 8 (by decide) (by decide) (by decide +kernel)
private theorem row35K9 : ValidSelect select → GoodRow 35 9 :=
  row_of_check select 0x134d34d34d8618618618db6db669a69a924924cf3cf3492 35 9 (by decide) (by decide) (by decide +kernel)
private theorem row35K10 : ValidSelect select → GoodRow 35 10 :=
  row_of_check select 0x134d34d34d3618618618db6db669a69a924924cf3cf3492 35 10 (by decide) (by decide) (by decide +kernel)
private theorem row35K11 : ValidSelect select → GoodRow 35 11 :=
  row_of_check select 0x134d34d34d3618618618db6db669a69aa64924cf3cf3492 35 11 (by decide) (by decide) (by decide +kernel)
private theorem row35K12 : ValidSelect select → GoodRow 35 12 :=
  row_of_check select 0x134d34d34d34d8618618db6db669a69aa64924cf3cf3492 35 12 (by decide) (by decide) (by decide +kernel)
private theorem row35K13 : ValidSelect select → GoodRow 35 13 :=
  row_of_check select 0x134d34d34d34d3618618db6db669a69aa64933cf3cf3410 35 13 (by decide) (by decide) (by decide +kernel)
private theorem row35K14 : ValidSelect select → GoodRow 35 14 :=
  row_of_check select 0x133cf3d34d34d3618618db6db655569aa69933cf3cf3410 35 14 (by decide) (by decide) (by decide +kernel)
private theorem row35K15 : ValidSelect select → GoodRow 35 15 :=
  row_of_check select 0xf3cf3d34d34d34d8618db6db6555ebaa6975dcf3cd0410 35 15 (by decide) (by decide) (by decide +kernel)
theorem support35 : ∀ k, 0 ≤ k → k ≤ 15 → ValidSelect select → GoodRow 35 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 0) (u := 15) row35K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 1) (u := 15) row35K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 2) (u := 15) row35K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 3) (u := 15) row35K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 4) (u := 15) row35K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 5) (u := 15) row35K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 6) (u := 15) row35K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 7) (u := 15) row35K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 8) (u := 15) row35K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 9) (u := 15) row35K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 10) (u := 15) row35K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 11) (u := 15) row35K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 12) (u := 15) row35K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 13) (u := 15) row35K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 14) (u := 15) row35K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 15) (u := 15) row35K15 ?_
  intro i h₁ h₂
  omega
#print axioms support35

end Erdos151.PriceCheck.Replay
