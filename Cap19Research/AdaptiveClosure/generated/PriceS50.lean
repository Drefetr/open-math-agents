import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row50K0 : ValidSelect select → GoodRow 50 0 :=
  row_of_check select 0x1965965965965965965965965979e781041de79e79e79d2 50 0 (by decide) (by decide) (by decide +kernel)
private theorem row50K1 : ValidSelect select → GoodRow 50 1 :=
  row_of_check select 0x1965965965965965965965965979e781041de79e79e79d2 50 1 (by decide) (by decide) (by decide +kernel)
private theorem row50K2 : ValidSelect select → GoodRow 50 2 :=
  row_of_check select 0x1965965965965965965965965979eec1041de79e79e79d2 50 2 (by decide) (by decide) (by decide +kernel)
private theorem row50K3 : ValidSelect select → GoodRow 50 3 :=
  row_of_check select 0x1965965965965965965965965e79eec1041de79e79e79d2 50 3 (by decide) (by decide) (by decide +kernel)
private theorem row50K4 : ValidSelect select → GoodRow 50 4 :=
  row_of_check select 0x1965965965965965965965965e79eec1041de79e79e79d2 50 4 (by decide) (by decide) (by decide +kernel)
private theorem row50K5 : ValidSelect select → GoodRow 50 5 :=
  row_of_check select 0x1965965965965965965965965e7bbefb041de79e79e79d2 50 5 (by decide) (by decide) (by decide +kernel)
private theorem row50K6 : ValidSelect select → GoodRow 50 6 :=
  row_of_check select 0x1965965965965965965965965e7bbefb041de79e79e79d2 50 6 (by decide) (by decide) (by decide +kernel)
private theorem row50K7 : ValidSelect select → GoodRow 50 7 :=
  row_of_check select 0x1965965965965965965965967befbefb041de79e79e79d2 50 7 (by decide) (by decide) (by decide +kernel)
private theorem row50K8 : ValidSelect select → GoodRow 50 8 :=
  row_of_check select 0x1861861861865965965965966eefbefb041de79e79e7d52 50 8 (by decide) (by decide) (by decide +kernel)
private theorem row50K9 : ValidSelect select → GoodRow 50 9 :=
  row_of_check select 0x18618618618618659659659baeefbefb0419279e79e7d52 50 9 (by decide) (by decide) (by decide +kernel)
private theorem row50K10 : ValidSelect select → GoodRow 50 10 :=
  row_of_check select 0x1861861861861865965966ebaeefbefb0419279e79f5d52 50 10 (by decide) (by decide) (by decide +kernel)
private theorem row50K11 : ValidSelect select → GoodRow 50 11 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc419279e79f5d52 50 11 (by decide) (by decide) (by decide +kernel)
private theorem row50K12 : ValidSelect select → GoodRow 50 12 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc419279e7596592 50 12 (by decide) (by decide) (by decide +kernel)
private theorem row50K13 : ValidSelect select → GoodRow 50 13 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc419279e7596592 50 13 (by decide) (by decide) (by decide +kernel)
private theorem row50K14 : ValidSelect select → GoodRow 50 14 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc419279e7596592 50 14 (by decide) (by decide) (by decide +kernel)
private theorem row50K15 : ValidSelect select → GoodRow 50 15 :=
  row_of_check select 0x1861861861861861865966ebaeefbefbc419279e7596592 50 15 (by decide) (by decide) (by decide +kernel)
private theorem row50K16 : ValidSelect select → GoodRow 50 16 :=
  row_of_check select 0x134d361861861861865966ebaeefbefbc41cb2e56596592 50 16 (by decide) (by decide) (by decide +kernel)
private theorem row50K17 : ValidSelect select → GoodRow 50 17 :=
  row_of_check select 0x134d34d861861861865966ebaeefbefbc72cb2e56596592 50 17 (by decide) (by decide) (by decide +kernel)
private theorem row50K18 : ValidSelect select → GoodRow 50 18 :=
  row_of_check select 0x134d34d861861861865966ebaeefbefb9b2cb2e56596592 50 18 (by decide) (by decide) (by decide +kernel)
private theorem row50K19 : ValidSelect select → GoodRow 50 19 :=
  row_of_check select 0x134d34d361861861865966ebaeefbefb9a69b2e56596592 50 19 (by decide) (by decide) (by decide +kernel)
private theorem row50K20 : ValidSelect select → GoodRow 50 20 :=
  row_of_check select 0xf3cf3d34d861861865966ebaeefbee69a69b2e565965bc 50 20 (by decide) (by decide) (by decide +kernel)
private theorem row50K21 : ValidSelect select → GoodRow 50 21 :=
  row_of_check select 0xf28f3d34d8618618619baebaeefbee69a69b2a165965bc 50 21 (by decide) (by decide) (by decide +kernel)
private theorem row50K22 : ValidSelect select → GoodRow 50 22 :=
  row_of_check select 0xa28f3cf4d3618618618baebae9bbee69a69a8a28596f3c 50 22 (by decide) (by decide) (by decide +kernel)
private theorem row50K23 : ValidSelect select → GoodRow 50 23 :=
  row_of_check select 0xa28f3cf3d3618618618baebae9bbee69a69a8a28596f3c 50 23 (by decide) (by decide) (by decide +kernel)
private theorem row50K24 : ValidSelect select → GoodRow 50 24 :=
  row_of_check select 0xa28f3cf3d3618618618baebae9a69a69a69a8a285bcf3c 50 24 (by decide) (by decide) (by decide +kernel)
private theorem row50K25 : ValidSelect select → GoodRow 50 25 :=
  row_of_check select 0xa28f3cf3ca3d8618618baebae9a69a69a69a8a285bc3fc 50 25 (by decide) (by decide) (by decide +kernel)
private theorem row50K26 : ValidSelect select → GoodRow 50 26 :=
  row_of_check select 0xa28f3cf3ca3d8618618baebae9a69a69a698fa0f3cf3cf 50 26 (by decide) (by decide) (by decide +kernel)
private theorem row50K27 : ValidSelect select → GoodRow 50 27 :=
  row_of_check select 0xa28f28f28a28a28a3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf 50 27 (by decide) (by decide) (by decide +kernel)
private theorem row50K28 : ValidSelect select → GoodRow 50 28 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28f3cf3ca28a28a 50 28 (by decide) (by decide) (by decide +kernel)
private theorem row50K29 : ValidSelect select → GoodRow 50 29 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 50 29 (by decide) (by decide) (by decide +kernel)
private theorem row50K30 : ValidSelect select → GoodRow 50 30 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 50 30 (by decide) (by decide) (by decide +kernel)
theorem support50 : ∀ k, 0 ≤ k → k ≤ 30 → ValidSelect select → GoodRow 50 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 0) (u := 30) row50K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 1) (u := 30) row50K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 2) (u := 30) row50K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 3) (u := 30) row50K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 4) (u := 30) row50K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 5) (u := 30) row50K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 6) (u := 30) row50K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 7) (u := 30) row50K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 8) (u := 30) row50K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 9) (u := 30) row50K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 10) (u := 30) row50K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 11) (u := 30) row50K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 12) (u := 30) row50K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 13) (u := 30) row50K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 14) (u := 30) row50K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 15) (u := 30) row50K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 16) (u := 30) row50K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 17) (u := 30) row50K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 18) (u := 30) row50K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 19) (u := 30) row50K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 20) (u := 30) row50K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 21) (u := 30) row50K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 22) (u := 30) row50K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 23) (u := 30) row50K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 24) (u := 30) row50K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 25) (u := 30) row50K25 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 26) (u := 30) row50K26 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 27) (u := 30) row50K27 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 28) (u := 30) row50K28 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 29) (u := 30) row50K29 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 50 k)) (l := 30) (u := 30) row50K30 ?_
  intro i h₁ h₂
  omega
#print axioms support50

end Erdos151.PriceCheck.Replay
