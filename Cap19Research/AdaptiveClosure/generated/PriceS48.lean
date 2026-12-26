import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row48K0 : ValidSelect select → GoodRow 48 0 :=
  row_of_check select 0x196596596596596596596596597bbec1041de79e79e79d2 48 0 (by decide) (by decide) (by decide +kernel)
private theorem row48K1 : ValidSelect select → GoodRow 48 1 :=
  row_of_check select 0x196596596596596596596596597bbec1041de79e79e79d2 48 1 (by decide) (by decide) (by decide +kernel)
private theorem row48K2 : ValidSelect select → GoodRow 48 2 :=
  row_of_check select 0x196596596596596596596596597bbec10419279e79e79d2 48 2 (by decide) (by decide) (by decide +kernel)
private theorem row48K3 : ValidSelect select → GoodRow 48 3 :=
  row_of_check select 0x1965965965965965965965967b7bbefb0419279e79e79d2 48 3 (by decide) (by decide) (by decide +kernel)
private theorem row48K4 : ValidSelect select → GoodRow 48 4 :=
  row_of_check select 0x1965965965965965965965967befbefb0419279e79e79d2 48 4 (by decide) (by decide) (by decide +kernel)
private theorem row48K5 : ValidSelect select → GoodRow 48 5 :=
  row_of_check select 0x1861861865965965965965967befbefb0649279e79e79d2 48 5 (by decide) (by decide) (by decide +kernel)
private theorem row48K6 : ValidSelect select → GoodRow 48 6 :=
  row_of_check select 0x18618618618618659659659baeefbefb0649279e79e79d2 48 6 (by decide) (by decide) (by decide +kernel)
private theorem row48K7 : ValidSelect select → GoodRow 48 7 :=
  row_of_check select 0x1861861861861865965966ebaeefbefbc649279e79e79d2 48 7 (by decide) (by decide) (by decide +kernel)
private theorem row48K8 : ValidSelect select → GoodRow 48 8 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc649279e79e79d2 48 8 (by decide) (by decide) (by decide +kernel)
private theorem row48K9 : ValidSelect select → GoodRow 48 9 :=
  row_of_check select 0x1861861861861861865966ebaeefbef1c649279e79e7d52 48 9 (by decide) (by decide) (by decide +kernel)
private theorem row48K10 : ValidSelect select → GoodRow 48 10 :=
  row_of_check select 0x1861861861861861865966ebaeefbef1c649279e79d6592 48 10 (by decide) (by decide) (by decide +kernel)
private theorem row48K11 : ValidSelect select → GoodRow 48 11 :=
  row_of_check select 0x1861861861861861861966ebaeefbef1c649279e7596592 48 11 (by decide) (by decide) (by decide +kernel)
private theorem row48K12 : ValidSelect select → GoodRow 48 12 :=
  row_of_check select 0x1861861861861861862ebaebaeefbef1c649279e7596592 48 12 (by decide) (by decide) (by decide +kernel)
private theorem row48K13 : ValidSelect select → GoodRow 48 13 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c64939e79596592 48 13 (by decide) (by decide) (by decide +kernel)
private theorem row48K14 : ValidSelect select → GoodRow 48 14 :=
  row_of_check select 0x18618618618618618618baebaeefbef1c64939e79596592 48 14 (by decide) (by decide) (by decide +kernel)
private theorem row48K15 : ValidSelect select → GoodRow 48 15 :=
  row_of_check select 0x134d3618618618618618baebaeefbef1c64939e79596592 48 15 (by decide) (by decide) (by decide +kernel)
private theorem row48K16 : ValidSelect select → GoodRow 48 16 :=
  row_of_check select 0x134d34d8618618618618baebaeefbef1c64939e79596592 48 16 (by decide) (by decide) (by decide +kernel)
private theorem row48K17 : ValidSelect select → GoodRow 48 17 :=
  row_of_check select 0x134d34d3618618618618baebaeefbef1c72cb9e79596592 48 17 (by decide) (by decide) (by decide +kernel)
private theorem row48K18 : ValidSelect select → GoodRow 48 18 :=
  row_of_check select 0x134d34d3618618618618baebaeefbef1c72cb2e79596592 48 18 (by decide) (by decide) (by decide +kernel)
private theorem row48K19 : ValidSelect select → GoodRow 48 19 :=
  row_of_check select 0x133cf3d34d8618618618baebaeefbeda9a69b2e56596592 48 19 (by decide) (by decide) (by decide +kernel)
private theorem row48K20 : ValidSelect select → GoodRow 48 20 :=
  row_of_check select 0xf3cf3d34d8618618618baebaeefbee69a69b2e795965bc 48 20 (by decide) (by decide) (by decide +kernel)
private theorem row48K21 : ValidSelect select → GoodRow 48 21 :=
  row_of_check select 0xf3cf3d34d3618618618baebae9bbee69a69b2e79596f3c 48 21 (by decide) (by decide) (by decide +kernel)
private theorem row48K22 : ValidSelect select → GoodRow 48 22 :=
  row_of_check select 0xf28f3cf3d3618618618baebae9bbee69a69a6a21596f3c 48 22 (by decide) (by decide) (by decide +kernel)
private theorem row48K23 : ValidSelect select → GoodRow 48 23 :=
  row_of_check select 0xa28f3cf3d34d8618618baebae9a69a69a69a1a215bcf3c 48 23 (by decide) (by decide) (by decide +kernel)
private theorem row48K24 : ValidSelect select → GoodRow 48 24 :=
  row_of_check select 0xa28f3cf3d33d8618618baebae9a69a69a69a18615bc3cf 48 24 (by decide) (by decide) (by decide +kernel)
private theorem row48K25 : ValidSelect select → GoodRow 48 25 :=
  row_of_check select 0xa28f3cf3cf3d8618618baebae9a69a698f3cf3cf3cf3cf 48 25 (by decide) (by decide) (by decide +kernel)
private theorem row48K26 : ValidSelect select → GoodRow 48 26 :=
  row_of_check select 0xa28f3cf3ca3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 48 26 (by decide) (by decide) (by decide +kernel)
private theorem row48K27 : ValidSelect select → GoodRow 48 27 :=
  row_of_check select 0xa28f3cf3ca3ca3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 48 27 (by decide) (by decide) (by decide +kernel)
private theorem row48K28 : ValidSelect select → GoodRow 48 28 :=
  row_of_check select 0xa28f3cf28a28a28a28a28a3cf3cf3cf3cf3cf3cf3cf3cf 48 28 (by decide) (by decide) (by decide +kernel)
theorem support48 : ∀ k, 0 ≤ k → k ≤ 28 → ValidSelect select → GoodRow 48 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 0) (u := 28) row48K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 1) (u := 28) row48K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 2) (u := 28) row48K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 3) (u := 28) row48K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 4) (u := 28) row48K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 5) (u := 28) row48K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 6) (u := 28) row48K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 7) (u := 28) row48K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 8) (u := 28) row48K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 9) (u := 28) row48K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 10) (u := 28) row48K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 11) (u := 28) row48K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 12) (u := 28) row48K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 13) (u := 28) row48K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 14) (u := 28) row48K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 15) (u := 28) row48K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 16) (u := 28) row48K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 17) (u := 28) row48K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 18) (u := 28) row48K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 19) (u := 28) row48K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 20) (u := 28) row48K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 21) (u := 28) row48K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 22) (u := 28) row48K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 23) (u := 28) row48K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 24) (u := 28) row48K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 25) (u := 28) row48K25 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 26) (u := 28) row48K26 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 27) (u := 28) row48K27 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 48 k)) (l := 28) (u := 28) row48K28 ?_
  intro i h₁ h₂
  omega
#print axioms support48

end Erdos151.PriceCheck.Replay
