import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row46K0 : ValidSelect select → GoodRow 46 0 :=
  row_of_check select 0x19659659659659659659659659efbec10649279e79e79d2 46 0 (by decide) (by decide) (by decide +kernel)
private theorem row46K1 : ValidSelect select → GoodRow 46 1 :=
  row_of_check select 0x1965965965965965965965967befbec10649279e79e79d2 46 1 (by decide) (by decide) (by decide +kernel)
private theorem row46K2 : ValidSelect select → GoodRow 46 2 :=
  row_of_check select 0x1965965965965965965965967befbefb0649279e79e79d2 46 2 (by decide) (by decide) (by decide +kernel)
private theorem row46K3 : ValidSelect select → GoodRow 46 3 :=
  row_of_check select 0x1865965965965965965965967befbefb0649279e79e79d2 46 3 (by decide) (by decide) (by decide +kernel)
private theorem row46K4 : ValidSelect select → GoodRow 46 4 :=
  row_of_check select 0x1861861861861865965965967befbefb0649279e79e79d2 46 4 (by decide) (by decide) (by decide +kernel)
private theorem row46K5 : ValidSelect select → GoodRow 46 5 :=
  row_of_check select 0x1861861861861865965966ebaeefbefbc649279e79e79d2 46 5 (by decide) (by decide) (by decide +kernel)
private theorem row46K6 : ValidSelect select → GoodRow 46 6 :=
  row_of_check select 0x1861861861861865965966ebaeefbefbc649279e79e79d2 46 6 (by decide) (by decide) (by decide +kernel)
private theorem row46K7 : ValidSelect select → GoodRow 46 7 :=
  row_of_check select 0x1861861861861861865966ebaeefbef1c649279e79e79d2 46 7 (by decide) (by decide) (by decide +kernel)
private theorem row46K8 : ValidSelect select → GoodRow 46 8 :=
  row_of_check select 0x18618618618618618659baebaeefbef1c649279e79e7492 46 8 (by decide) (by decide) (by decide +kernel)
private theorem row46K9 : ValidSelect select → GoodRow 46 9 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e79d6492 46 9 (by decide) (by decide) (by decide +kernel)
private theorem row46K10 : ValidSelect select → GoodRow 46 10 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e7596492 46 10 (by decide) (by decide) (by decide +kernel)
private theorem row46K11 : ValidSelect select → GoodRow 46 11 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e7596492 46 11 (by decide) (by decide) (by decide +kernel)
private theorem row46K12 : ValidSelect select → GoodRow 46 12 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c64924e79596492 46 12 (by decide) (by decide) (by decide +kernel)
private theorem row46K13 : ValidSelect select → GoodRow 46 13 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c64939e79596492 46 13 (by decide) (by decide) (by decide +kernel)
private theorem row46K14 : ValidSelect select → GoodRow 46 14 :=
  row_of_check select 0x134d3618618618618618baebaeefbef1c64939e79596492 46 14 (by decide) (by decide) (by decide +kernel)
private theorem row46K15 : ValidSelect select → GoodRow 46 15 :=
  row_of_check select 0x134d34d8618618618618baebaeefbef1c64939e79596492 46 15 (by decide) (by decide) (by decide +kernel)
private theorem row46K16 : ValidSelect select → GoodRow 46 16 :=
  row_of_check select 0x134d34d3618618618618baebaeefbef1c64939e79596592 46 16 (by decide) (by decide) (by decide +kernel)
private theorem row46K17 : ValidSelect select → GoodRow 46 17 :=
  row_of_check select 0x134d34d34d8618618618baebaeefbef1c64932e79596592 46 17 (by decide) (by decide) (by decide +kernel)
private theorem row46K18 : ValidSelect select → GoodRow 46 18 :=
  row_of_check select 0x134d33d34d8618618618baebaeefbef1c669b2e56596592 46 18 (by decide) (by decide) (by decide +kernel)
private theorem row46K19 : ValidSelect select → GoodRow 46 19 :=
  row_of_check select 0xf3cf3d34d3618618618baebaeefbeda9a69b2e56596592 46 19 (by decide) (by decide) (by decide +kernel)
private theorem row46K20 : ValidSelect select → GoodRow 46 20 :=
  row_of_check select 0xf3cf3d34d3618618618baebae9bbee69a69b2e565965bc 46 20 (by decide) (by decide) (by decide +kernel)
private theorem row46K21 : ValidSelect select → GoodRow 46 21 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae9bbee69a69a1861596f3c 46 21 (by decide) (by decide) (by decide +kernel)
private theorem row46K22 : ValidSelect select → GoodRow 46 22 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae9a69a69a69a1861596f3c 46 22 (by decide) (by decide) (by decide +kernel)
private theorem row46K23 : ValidSelect select → GoodRow 46 23 :=
  row_of_check select 0xf28f3cf3d33d8618618baebae9a69a69a69a184f3cf3cf 46 23 (by decide) (by decide) (by decide +kernel)
private theorem row46K24 : ValidSelect select → GoodRow 46 24 :=
  row_of_check select 0xa28f3cf3cf3d3618618baebae9a69a698f3cf3cf3cf3cf 46 24 (by decide) (by decide) (by decide +kernel)
private theorem row46K25 : ValidSelect select → GoodRow 46 25 :=
  row_of_check select 0xa28f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 46 25 (by decide) (by decide) (by decide +kernel)
private theorem row46K26 : ValidSelect select → GoodRow 46 26 :=
  row_of_check select 0xa28f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 46 26 (by decide) (by decide) (by decide +kernel)
theorem support46 : ∀ k, 0 ≤ k → k ≤ 26 → ValidSelect select → GoodRow 46 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 0) (u := 26) row46K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 1) (u := 26) row46K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 2) (u := 26) row46K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 3) (u := 26) row46K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 4) (u := 26) row46K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 5) (u := 26) row46K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 6) (u := 26) row46K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 7) (u := 26) row46K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 8) (u := 26) row46K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 9) (u := 26) row46K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 10) (u := 26) row46K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 11) (u := 26) row46K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 12) (u := 26) row46K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 13) (u := 26) row46K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 14) (u := 26) row46K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 15) (u := 26) row46K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 16) (u := 26) row46K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 17) (u := 26) row46K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 18) (u := 26) row46K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 19) (u := 26) row46K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 20) (u := 26) row46K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 21) (u := 26) row46K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 22) (u := 26) row46K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 23) (u := 26) row46K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 24) (u := 26) row46K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 25) (u := 26) row46K25 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 46 k)) (l := 26) (u := 26) row46K26 ?_
  intro i h₁ h₂
  omega
#print axioms support46

end Erdos151.PriceCheck.Replay
