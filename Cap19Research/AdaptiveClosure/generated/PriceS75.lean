import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row75K0 : ValidSelect select → GoodRow 75 0 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d34d34d354514514514514 75 0 (by decide) (by decide) (by decide +kernel)
private theorem row75K1 : ValidSelect select → GoodRow 75 1 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d34d34d354514514514514 75 1 (by decide) (by decide) (by decide +kernel)
private theorem row75K2 : ValidSelect select → GoodRow 75 2 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d34d34d354514514514514 75 2 (by decide) (by decide) (by decide +kernel)
private theorem row75K3 : ValidSelect select → GoodRow 75 3 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d34d34d5d4514514514514 75 3 (by decide) (by decide) (by decide +kernel)
private theorem row75K4 : ValidSelect select → GoodRow 75 4 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d34d3575d4514514514514 75 4 (by decide) (by decide) (by decide +kernel)
private theorem row75K5 : ValidSelect select → GoodRow 75 5 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d35e5d75d4514514514514 75 5 (by decide) (by decide) (by decide +kernel)
private theorem row75K6 : ValidSelect select → GoodRow 75 6 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d35e5d75d7514514514514 75 6 (by decide) (by decide) (by decide +kernel)
private theorem row75K7 : ValidSelect select → GoodRow 75 7 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d35e5d75d7814514514514 75 7 (by decide) (by decide) (by decide +kernel)
private theorem row75K8 : ValidSelect select → GoodRow 75 8 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d35e5d75d7814514514514 75 8 (by decide) (by decide) (by decide +kernel)
private theorem row75K9 : ValidSelect select → GoodRow 75 9 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d35e5d75d7814514514514 75 9 (by decide) (by decide) (by decide +kernel)
private theorem row75K10 : ValidSelect select → GoodRow 75 10 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d35e5d75d7814514514514 75 10 (by decide) (by decide) (by decide +kernel)
private theorem row75K11 : ValidSelect select → GoodRow 75 11 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d3575d75d7814514514514 75 11 (by decide) (by decide) (by decide +kernel)
private theorem row75K12 : ValidSelect select → GoodRow 75 12 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d3575d75d781451451452d 75 12 (by decide) (by decide) (by decide +kernel)
private theorem row75K13 : ValidSelect select → GoodRow 75 13 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d5d75d75d782051451452d 75 13 (by decide) (by decide) (by decide +kernel)
private theorem row75K14 : ValidSelect select → GoodRow 75 14 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d5d75d75d782081451452d 75 14 (by decide) (by decide) (by decide +kernel)
private theorem row75K15 : ValidSelect select → GoodRow 75 15 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d5d75d75d782081451452d 75 15 (by decide) (by decide) (by decide +kernel)
private theorem row75K16 : ValidSelect select → GoodRow 75 16 :=
  row_of_check select 0xd34d34d34d34d34d34d34d34d5d75d75d782081451452d 75 16 (by decide) (by decide) (by decide +kernel)
private theorem row75K17 : ValidSelect select → GoodRow 75 17 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd0d5d75d75d782081451452d 75 17 (by decide) (by decide) (by decide +kernel)
private theorem row75K18 : ValidSelect select → GoodRow 75 18 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75d7820814514f6d 75 18 (by decide) (by decide) (by decide +kernel)
private theorem row75K19 : ValidSelect select → GoodRow 75 19 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e0820814514f6d 75 19 (by decide) (by decide) (by decide +kernel)
private theorem row75K20 : ValidSelect select → GoodRow 75 20 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e082081453df6d 75 20 (by decide) (by decide) (by decide +kernel)
private theorem row75K21 : ValidSelect select → GoodRow 75 21 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e082081453df6d 75 21 (by decide) (by decide) (by decide +kernel)
private theorem row75K22 : ValidSelect select → GoodRow 75 22 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e082082053df6d 75 22 (by decide) (by decide) (by decide +kernel)
private theorem row75K23 : ValidSelect select → GoodRow 75 23 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e0820820abdf6d 75 23 (by decide) (by decide) (by decide +kernel)
private theorem row75K24 : ValidSelect select → GoodRow 75 24 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e0820820abdf7d 75 24 (by decide) (by decide) (by decide +kernel)
private theorem row75K25 : ValidSelect select → GoodRow 75 25 :=
  row_of_check select 0xd34d34d34d34d34d34d34dd345d75d75e0820820abdf7d 75 25 (by decide) (by decide) (by decide +kernel)
private theorem row75K26 : ValidSelect select → GoodRow 75 26 :=
  row_of_check select 0xa28d34d34d34d34d34d34dd345d75d75e0820820abdf7d 75 26 (by decide) (by decide) (by decide +kernel)
private theorem row75K27 : ValidSelect select → GoodRow 75 27 :=
  row_of_check select 0xa28d34d34d34d34d34d34dd345d75d75e08208238e3f7d 75 27 (by decide) (by decide) (by decide +kernel)
private theorem row75K28 : ValidSelect select → GoodRow 75 28 :=
  row_of_check select 0xa28528d34d34d34d34d374d345d75d75e08208238e3f4c 75 28 (by decide) (by decide) (by decide +kernel)
private theorem row75K29 : ValidSelect select → GoodRow 75 29 :=
  row_of_check select 0xa28a28d34d34d34d34d374d345d75d75e08208238e38cc 75 29 (by decide) (by decide) (by decide +kernel)
private theorem row75K30 : ValidSelect select → GoodRow 75 30 :=
  row_of_check select 0xa28a28514d34d34d34d374d345d75d75e08208238e38cc 75 30 (by decide) (by decide) (by decide +kernel)
private theorem row75K31 : ValidSelect select → GoodRow 75 31 :=
  row_of_check select 0xa28a28a14d34d34d34d374d345d75d75e08208238e38cc 75 31 (by decide) (by decide) (by decide +kernel)
private theorem row75K32 : ValidSelect select → GoodRow 75 32 :=
  row_of_check select 0xa28a28a14534d34d34d374d345d75d75e08208238e38cc 75 32 (by decide) (by decide) (by decide +kernel)
private theorem row75K33 : ValidSelect select → GoodRow 75 33 :=
  row_of_check select 0xa28a28a28a14534d34d374d345d75d75e08238e38e38cc 75 33 (by decide) (by decide) (by decide +kernel)
private theorem row75K34 : ValidSelect select → GoodRow 75 34 :=
  row_of_check select 0xa28a28a28a14534d34d374d345d75d75e38e38e38e38cb 75 34 (by decide) (by decide) (by decide +kernel)
private theorem row75K35 : ValidSelect select → GoodRow 75 35 :=
  row_of_check select 0xa28a28a28a14514534d374d345d75d75e38e38cb2cb2cb 75 35 (by decide) (by decide) (by decide +kernel)
private theorem row75K36 : ValidSelect select → GoodRow 75 36 :=
  row_of_check select 0xa28a28a28a145145145145145145145145145145145145 75 36 (by decide) (by decide) (by decide +kernel)
private theorem row75K37 : ValidSelect select → GoodRow 75 37 :=
  row_of_check select 0xa28a28a28a145145145145145145145145145145145145 75 37 (by decide) (by decide) (by decide +kernel)
private theorem row75K38 : ValidSelect select → GoodRow 75 38 :=
  row_of_check select 0xa28a28a28a14514514514514514514514514514514a285 75 38 (by decide) (by decide) (by decide +kernel)
private theorem row75K39 : ValidSelect select → GoodRow 75 39 :=
  row_of_check select 0xa28a28a28a14514514514514514514514514514a28a28a 75 39 (by decide) (by decide) (by decide +kernel)
private theorem row75K40 : ValidSelect select → GoodRow 75 40 :=
  row_of_check select 0xa28a28a28a28514514514514514514514514514a28a28a 75 40 (by decide) (by decide) (by decide +kernel)
private theorem row75K41 : ValidSelect select → GoodRow 75 41 :=
  row_of_check select 0xa28a28a28a28514528a28a14514514514514a28a28a28a 75 41 (by decide) (by decide) (by decide +kernel)
private theorem row75K42 : ValidSelect select → GoodRow 75 42 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a14514514a28a28a28a 75 42 (by decide) (by decide) (by decide +kernel)
private theorem row75K43 : ValidSelect select → GoodRow 75 43 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 43 (by decide) (by decide) (by decide +kernel)
private theorem row75K44 : ValidSelect select → GoodRow 75 44 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 44 (by decide) (by decide) (by decide +kernel)
private theorem row75K45 : ValidSelect select → GoodRow 75 45 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 45 (by decide) (by decide) (by decide +kernel)
private theorem row75K46 : ValidSelect select → GoodRow 75 46 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 46 (by decide) (by decide) (by decide +kernel)
private theorem row75K47 : ValidSelect select → GoodRow 75 47 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 47 (by decide) (by decide) (by decide +kernel)
private theorem row75K48 : ValidSelect select → GoodRow 75 48 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 48 (by decide) (by decide) (by decide +kernel)
private theorem row75K49 : ValidSelect select → GoodRow 75 49 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 49 (by decide) (by decide) (by decide +kernel)
private theorem row75K50 : ValidSelect select → GoodRow 75 50 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 50 (by decide) (by decide) (by decide +kernel)
private theorem row75K51 : ValidSelect select → GoodRow 75 51 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 51 (by decide) (by decide) (by decide +kernel)
private theorem row75K52 : ValidSelect select → GoodRow 75 52 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 52 (by decide) (by decide) (by decide +kernel)
private theorem row75K53 : ValidSelect select → GoodRow 75 53 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 53 (by decide) (by decide) (by decide +kernel)
private theorem row75K54 : ValidSelect select → GoodRow 75 54 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 54 (by decide) (by decide) (by decide +kernel)
private theorem row75K55 : ValidSelect select → GoodRow 75 55 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 75 55 (by decide) (by decide) (by decide +kernel)
theorem support75 : ∀ k, 0 ≤ k → k ≤ 55 → ValidSelect select → GoodRow 75 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 0) (u := 55) row75K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 1) (u := 55) row75K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 2) (u := 55) row75K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 3) (u := 55) row75K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 4) (u := 55) row75K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 5) (u := 55) row75K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 6) (u := 55) row75K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 7) (u := 55) row75K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 8) (u := 55) row75K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 9) (u := 55) row75K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 10) (u := 55) row75K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 11) (u := 55) row75K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 12) (u := 55) row75K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 13) (u := 55) row75K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 14) (u := 55) row75K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 15) (u := 55) row75K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 16) (u := 55) row75K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 17) (u := 55) row75K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 18) (u := 55) row75K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 19) (u := 55) row75K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 20) (u := 55) row75K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 21) (u := 55) row75K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 22) (u := 55) row75K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 23) (u := 55) row75K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 24) (u := 55) row75K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 25) (u := 55) row75K25 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 26) (u := 55) row75K26 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 27) (u := 55) row75K27 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 28) (u := 55) row75K28 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 29) (u := 55) row75K29 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 30) (u := 55) row75K30 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 31) (u := 55) row75K31 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 32) (u := 55) row75K32 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 33) (u := 55) row75K33 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 34) (u := 55) row75K34 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 35) (u := 55) row75K35 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 36) (u := 55) row75K36 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 37) (u := 55) row75K37 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 38) (u := 55) row75K38 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 39) (u := 55) row75K39 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 40) (u := 55) row75K40 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 41) (u := 55) row75K41 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 42) (u := 55) row75K42 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 43) (u := 55) row75K43 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 44) (u := 55) row75K44 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 45) (u := 55) row75K45 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 46) (u := 55) row75K46 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 47) (u := 55) row75K47 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 48) (u := 55) row75K48 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 49) (u := 55) row75K49 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 50) (u := 55) row75K50 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 51) (u := 55) row75K51 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 52) (u := 55) row75K52 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 53) (u := 55) row75K53 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 54) (u := 55) row75K54 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 75 k)) (l := 55) (u := 55) row75K55 ?_
  intro i h₁ h₂
  omega
#print axioms support75

end Erdos151.PriceCheck.Replay
