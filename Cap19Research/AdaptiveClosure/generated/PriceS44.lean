import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row44K0 : ValidSelect select → GoodRow 44 0 :=
  row_of_check select 0x1965965965965965965965967befbefb0649279e79e79d2 44 0 (by decide) (by decide) (by decide +kernel)
private theorem row44K1 : ValidSelect select → GoodRow 44 1 :=
  row_of_check select 0x1965965965965965965965967befbefb9249279e79e79d2 44 1 (by decide) (by decide) (by decide +kernel)
private theorem row44K2 : ValidSelect select → GoodRow 44 2 :=
  row_of_check select 0x1861861865965965965965967befbefb9249279e79e79d2 44 2 (by decide) (by decide) (by decide +kernel)
private theorem row44K3 : ValidSelect select → GoodRow 44 3 :=
  row_of_check select 0x1861861861861865965966ebbbefbefb9249279e79e79d2 44 3 (by decide) (by decide) (by decide +kernel)
private theorem row44K4 : ValidSelect select → GoodRow 44 4 :=
  row_of_check select 0x1861861861861865965966ebbbefbefb9249279e79e79d2 44 4 (by decide) (by decide) (by decide +kernel)
private theorem row44K5 : ValidSelect select → GoodRow 44 5 :=
  row_of_check select 0x1861861861861861865966ebaeefbefb9249279e79e79d2 44 5 (by decide) (by decide) (by decide +kernel)
private theorem row44K6 : ValidSelect select → GoodRow 44 6 :=
  row_of_check select 0x18618618618618618baebaebaeefbefb9249279e79e7492 44 6 (by decide) (by decide) (by decide +kernel)
private theorem row44K7 : ValidSelect select → GoodRow 44 7 :=
  row_of_check select 0x1861861861861861862ebaebaeefbef1c649279e79e7492 44 7 (by decide) (by decide) (by decide +kernel)
private theorem row44K8 : ValidSelect select → GoodRow 44 8 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e79d6492 44 8 (by decide) (by decide) (by decide +kernel)
private theorem row44K9 : ValidSelect select → GoodRow 44 9 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649279e7596492 44 9 (by decide) (by decide) (by decide +kernel)
private theorem row44K10 : ValidSelect select → GoodRow 44 10 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649249e7596492 44 10 (by decide) (by decide) (by decide +kernel)
private theorem row44K11 : ValidSelect select → GoodRow 44 11 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c649249e7596492 44 11 (by decide) (by decide) (by decide +kernel)
private theorem row44K12 : ValidSelect select → GoodRow 44 12 :=
  row_of_check select 0x134d3618618618618618baebaeefbef1c64924e79596492 44 12 (by decide) (by decide) (by decide +kernel)
private theorem row44K13 : ValidSelect select → GoodRow 44 13 :=
  row_of_check select 0x134d34d8618618618618baebaeefbef1c64924e79596492 44 13 (by decide) (by decide) (by decide +kernel)
private theorem row44K14 : ValidSelect select → GoodRow 44 14 :=
  row_of_check select 0x134d34d3618618618618baebae6bbef1c64924e79596492 44 14 (by decide) (by decide) (by decide +kernel)
private theorem row44K15 : ValidSelect select → GoodRow 44 15 :=
  row_of_check select 0x134d34d34d8618618618baebae6bbedac64939e79596492 44 15 (by decide) (by decide) (by decide +kernel)
private theorem row44K16 : ValidSelect select → GoodRow 44 16 :=
  row_of_check select 0x134d34d34d8618618618baebae6bbedac64939e79596492 44 16 (by decide) (by decide) (by decide +kernel)
private theorem row44K17 : ValidSelect select → GoodRow 44 17 :=
  row_of_check select 0x134d34d34d3618618618baebae6bbedac69939e56596592 44 17 (by decide) (by decide) (by decide +kernel)
private theorem row44K18 : ValidSelect select → GoodRow 44 18 :=
  row_of_check select 0xf3cf3d34d3618618618baebae6bbedac669b2e56596592 44 18 (by decide) (by decide) (by decide +kernel)
private theorem row44K19 : ValidSelect select → GoodRow 44 19 :=
  row_of_check select 0xf3cf3d34d34d8618618baebae9bbeda9a69b2e56596592 44 19 (by decide) (by decide) (by decide +kernel)
private theorem row44K20 : ValidSelect select → GoodRow 44 20 :=
  row_of_check select 0xf3cf3cf3d34d8618618baebae9bbee69a69a1861596412 44 20 (by decide) (by decide) (by decide +kernel)
private theorem row44K21 : ValidSelect select → GoodRow 44 21 :=
  row_of_check select 0xf3cf3cf3d34d3618618baebae9a69a69a69a1861596410 44 21 (by decide) (by decide) (by decide +kernel)
private theorem row44K22 : ValidSelect select → GoodRow 44 22 :=
  row_of_check select 0xf3cf3cf3d33d3618618baebae9a69a69a686184f3cf3cf 44 22 (by decide) (by decide) (by decide +kernel)
private theorem row44K23 : ValidSelect select → GoodRow 44 23 :=
  row_of_check select 0xf3cf3cf3cf3cf6183cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 44 23 (by decide) (by decide) (by decide +kernel)
private theorem row44K24 : ValidSelect select → GoodRow 44 24 :=
  row_of_check select 0xf28f3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 44 24 (by decide) (by decide) (by decide +kernel)
theorem support44 : ∀ k, 0 ≤ k → k ≤ 24 → ValidSelect select → GoodRow 44 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 0) (u := 24) row44K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 1) (u := 24) row44K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 2) (u := 24) row44K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 3) (u := 24) row44K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 4) (u := 24) row44K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 5) (u := 24) row44K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 6) (u := 24) row44K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 7) (u := 24) row44K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 8) (u := 24) row44K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 9) (u := 24) row44K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 10) (u := 24) row44K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 11) (u := 24) row44K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 12) (u := 24) row44K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 13) (u := 24) row44K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 14) (u := 24) row44K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 15) (u := 24) row44K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 16) (u := 24) row44K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 17) (u := 24) row44K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 18) (u := 24) row44K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 19) (u := 24) row44K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 20) (u := 24) row44K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 21) (u := 24) row44K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 22) (u := 24) row44K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 23) (u := 24) row44K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 44 k)) (l := 24) (u := 24) row44K24 ?_
  intro i h₁ h₂
  omega
#print axioms support44

end Erdos151.PriceCheck.Replay
