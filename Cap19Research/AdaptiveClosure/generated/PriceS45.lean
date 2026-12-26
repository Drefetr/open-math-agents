import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row45K0 : ValidSelect select → GoodRow 45 0 :=
  row_of_check select 0x1965965965965965965965967befbec10649279e79e79d2 45 0 (by decide) (by decide) (by decide +kernel)
private theorem row45K1 : ValidSelect select → GoodRow 45 1 :=
  row_of_check select 0x1965965965965965965965967befbefb0649279e79e79d2 45 1 (by decide) (by decide) (by decide +kernel)
private theorem row45K2 : ValidSelect select → GoodRow 45 2 :=
  row_of_check select 0x1965965965965965965965967befbefb0649279e79e79d2 45 2 (by decide) (by decide) (by decide +kernel)
private theorem row45K3 : ValidSelect select → GoodRow 45 3 :=
  row_of_check select 0x1861861861865965965965967befbefb9249279e79e79d2 45 3 (by decide) (by decide) (by decide +kernel)
private theorem row45K4 : ValidSelect select → GoodRow 45 4 :=
  row_of_check select 0x1861861861861865965966ebbbefbefb9249279e79e79d2 45 4 (by decide) (by decide) (by decide +kernel)
private theorem row45K5 : ValidSelect select → GoodRow 45 5 :=
  row_of_check select 0x1861861861861865965966ebaeefbefb9249279e79e79d2 45 5 (by decide) (by decide) (by decide +kernel)
private theorem row45K6 : ValidSelect select → GoodRow 45 6 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc649279e79e79d2 45 6 (by decide) (by decide) (by decide +kernel)
private theorem row45K7 : ValidSelect select → GoodRow 45 7 :=
  row_of_check select 0x18618618618618618baebaebaeefbef1c649279e79e7492 45 7 (by decide) (by decide) (by decide +kernel)
private theorem row45K8 : ValidSelect select → GoodRow 45 8 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e79e7492 45 8 (by decide) (by decide) (by decide +kernel)
private theorem row45K9 : ValidSelect select → GoodRow 45 9 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e79d6492 45 9 (by decide) (by decide) (by decide +kernel)
private theorem row45K10 : ValidSelect select → GoodRow 45 10 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e7596492 45 10 (by decide) (by decide) (by decide +kernel)
private theorem row45K11 : ValidSelect select → GoodRow 45 11 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649249e7596492 45 11 (by decide) (by decide) (by decide +kernel)
private theorem row45K12 : ValidSelect select → GoodRow 45 12 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c64924e79596492 45 12 (by decide) (by decide) (by decide +kernel)
private theorem row45K13 : ValidSelect select → GoodRow 45 13 :=
  row_of_check select 0x134d3618618618618618baebaeefbef1c64924e79596492 45 13 (by decide) (by decide) (by decide +kernel)
private theorem row45K14 : ValidSelect select → GoodRow 45 14 :=
  row_of_check select 0x134d34d8618618618618baebaeefbef1c64939e79596492 45 14 (by decide) (by decide) (by decide +kernel)
private theorem row45K15 : ValidSelect select → GoodRow 45 15 :=
  row_of_check select 0x134d34d3618618618618baebae6bbef1c64939e79596492 45 15 (by decide) (by decide) (by decide +kernel)
private theorem row45K16 : ValidSelect select → GoodRow 45 16 :=
  row_of_check select 0x134d34d34d8618618618baebae6bbef1c64939e79596592 45 16 (by decide) (by decide) (by decide +kernel)
private theorem row45K17 : ValidSelect select → GoodRow 45 17 :=
  row_of_check select 0x134d34d34d8618618618baebaeefbedac69932e79596592 45 17 (by decide) (by decide) (by decide +kernel)
private theorem row45K18 : ValidSelect select → GoodRow 45 18 :=
  row_of_check select 0xf3cf3d34d3618618618baebaeefbedac669b2e56596592 45 18 (by decide) (by decide) (by decide +kernel)
private theorem row45K19 : ValidSelect select → GoodRow 45 19 :=
  row_of_check select 0xf3cf3d34d3618618618baebaeefbeda9a69b2e56596592 45 19 (by decide) (by decide) (by decide +kernel)
private theorem row45K20 : ValidSelect select → GoodRow 45 20 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae9bbee69a69b2e565965bc 45 20 (by decide) (by decide) (by decide +kernel)
private theorem row45K21 : ValidSelect select → GoodRow 45 21 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae9bb9a69a69a186159643c 45 21 (by decide) (by decide) (by decide +kernel)
private theorem row45K22 : ValidSelect select → GoodRow 45 22 :=
  row_of_check select 0xf3cf3cf3d33d8618618baebae9a69a69a69a18615963cf 45 22 (by decide) (by decide) (by decide +kernel)
private theorem row45K23 : ValidSelect select → GoodRow 45 23 :=
  row_of_check select 0xf3cf3cf3cf3d3618618baebae9a69a698f3cf3cf3cf3cf 45 23 (by decide) (by decide) (by decide +kernel)
private theorem row45K24 : ValidSelect select → GoodRow 45 24 :=
  row_of_check select 0xa28f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 45 24 (by decide) (by decide) (by decide +kernel)
private theorem row45K25 : ValidSelect select → GoodRow 45 25 :=
  row_of_check select 0xa28f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 45 25 (by decide) (by decide) (by decide +kernel)
theorem support45 : ∀ k, 0 ≤ k → k ≤ 25 → ValidSelect select → GoodRow 45 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 0) (u := 25) row45K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 1) (u := 25) row45K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 2) (u := 25) row45K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 3) (u := 25) row45K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 4) (u := 25) row45K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 5) (u := 25) row45K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 6) (u := 25) row45K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 7) (u := 25) row45K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 8) (u := 25) row45K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 9) (u := 25) row45K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 10) (u := 25) row45K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 11) (u := 25) row45K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 12) (u := 25) row45K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 13) (u := 25) row45K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 14) (u := 25) row45K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 15) (u := 25) row45K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 16) (u := 25) row45K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 17) (u := 25) row45K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 18) (u := 25) row45K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 19) (u := 25) row45K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 20) (u := 25) row45K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 21) (u := 25) row45K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 22) (u := 25) row45K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 23) (u := 25) row45K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 24) (u := 25) row45K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 45 k)) (l := 25) (u := 25) row45K25 ?_
  intro i h₁ h₂
  omega
#print axioms support45

end Erdos151.PriceCheck.Replay
