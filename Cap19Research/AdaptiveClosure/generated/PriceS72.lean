import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row72K0 : ValidSelect select → GoodRow 72 0 :=
  row_of_check select 0xd34d34d34d34d34d34d34d35e79e79e79e514514514514 72 0 (by decide) (by decide) (by decide +kernel)
private theorem row72K1 : ValidSelect select → GoodRow 72 1 :=
  row_of_check select 0xd34d34d34d34d34d34d34d35e79e79e79e514514514514 72 1 (by decide) (by decide) (by decide +kernel)
private theorem row72K2 : ValidSelect select → GoodRow 72 2 :=
  row_of_check select 0xd34d34d34d34d34d34d34d35e79e79e794514514514514 72 2 (by decide) (by decide) (by decide +kernel)
private theorem row72K3 : ValidSelect select → GoodRow 72 3 :=
  row_of_check select 0x34d34d34d3434d34d34d37435e79e79e794514514514514 72 3 (by decide) (by decide) (by decide +kernel)
private theorem row72K4 : ValidSelect select → GoodRow 72 4 :=
  row_of_check select 0x34d34d34d34d3434d34d374d1e79e79e794514514514514 72 4 (by decide) (by decide) (by decide +kernel)
private theorem row72K5 : ValidSelect select → GoodRow 72 5 :=
  row_of_check select 0x34d34d34d34d3434d34dd34d1e79e79e794514514514514 72 5 (by decide) (by decide) (by decide +kernel)
private theorem row72K6 : ValidSelect select → GoodRow 72 6 :=
  row_of_check select 0x34d34d34d34d3434d34d374d1e79e79e794514514514514 72 6 (by decide) (by decide) (by decide +kernel)
private theorem row72K7 : ValidSelect select → GoodRow 72 7 :=
  row_of_check select 0x34d34d34d34d3434dd34d34d3479e79e5e0814514514514 72 7 (by decide) (by decide) (by decide +kernel)
private theorem row72K8 : ValidSelect select → GoodRow 72 8 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479e79e5e0814514514514 72 8 (by decide) (by decide) (by decide +kernel)
private theorem row72K9 : ValidSelect select → GoodRow 72 9 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479e79e5e0814514514514 72 9 (by decide) (by decide) (by decide +kernel)
private theorem row72K10 : ValidSelect select → GoodRow 72 10 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479e7975e0814514514514 72 10 (by decide) (by decide) (by decide +kernel)
private theorem row72K11 : ValidSelect select → GoodRow 72 11 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479e7975e0814514514522 72 11 (by decide) (by decide) (by decide +kernel)
private theorem row72K12 : ValidSelect select → GoodRow 72 12 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479e7975e081451451452d 72 12 (by decide) (by decide) (by decide +kernel)
private theorem row72K13 : ValidSelect select → GoodRow 72 13 :=
  row_of_check select 0x34d34d34d34d3434d34dd34d3479e7975e082051451452d 72 13 (by decide) (by decide) (by decide +kernel)
private theorem row72K14 : ValidSelect select → GoodRow 72 14 :=
  row_of_check select 0x34d34d34d34d3434dd34d34d34d1e5d75e082081451452d 72 14 (by decide) (by decide) (by decide +kernel)
private theorem row72K15 : ValidSelect select → GoodRow 72 15 :=
  row_of_check select 0x34d34d34d34d3434d34dd34d34d1e5d75e082081451452d 72 15 (by decide) (by decide) (by decide +kernel)
private theorem row72K16 : ValidSelect select → GoodRow 72 16 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d34d1e5d75e082081451452d 72 16 (by decide) (by decide) (by decide +kernel)
private theorem row72K17 : ValidSelect select → GoodRow 72 17 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d34d1e5d75e082081451452d 72 17 (by decide) (by decide) (by decide +kernel)
private theorem row72K18 : ValidSelect select → GoodRow 72 18 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d34d1e5d75e0820814514f6d 72 18 (by decide) (by decide) (by decide +kernel)
private theorem row72K19 : ValidSelect select → GoodRow 72 19 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d34d175d75e0820814aaaf6d 72 19 (by decide) (by decide) (by decide +kernel)
private theorem row72K20 : ValidSelect select → GoodRow 72 20 :=
  row_of_check select 0x34d34d34d34d3434dd34d34d34d175d75e082082aaaaf6d 72 20 (by decide) (by decide) (by decide +kernel)
private theorem row72K21 : ValidSelect select → GoodRow 72 21 :=
  row_of_check select 0x34d34d34d34d3434d34dd34d34d175d75e082082aaaaf6d 72 21 (by decide) (by decide) (by decide +kernel)
private theorem row72K22 : ValidSelect select → GoodRow 72 22 :=
  row_of_check select 0x34d34d34d34d3434d34dd34d34d175d75e082082aaaaf6d 72 22 (by decide) (by decide) (by decide +kernel)
private theorem row72K23 : ValidSelect select → GoodRow 72 23 :=
  row_of_check select 0x34d34d34d34d3434dd34d34d34d175d75e082082aaaaf6d 72 23 (by decide) (by decide) (by decide +kernel)
private theorem row72K24 : ValidSelect select → GoodRow 72 24 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d34d175d75e082082aaaaf6d 72 24 (by decide) (by decide) (by decide +kernel)
private theorem row72K25 : ValidSelect select → GoodRow 72 25 :=
  row_of_check select 0xa2b4d34d34d34d34d34d34d34d175d75e082082aaaaf4c 72 25 (by decide) (by decide) (by decide +kernel)
private theorem row72K26 : ValidSelect select → GoodRow 72 26 :=
  row_of_check select 0xa2b4d34d34d34d34d34d34d34d175d75e082082aa8c30c 72 26 (by decide) (by decide) (by decide +kernel)
private theorem row72K27 : ValidSelect select → GoodRow 72 27 :=
  row_of_check select 0xa28a2b4d34d34d34d34d34d34d175d75e082082aa8c30c 72 27 (by decide) (by decide) (by decide +kernel)
private theorem row72K28 : ValidSelect select → GoodRow 72 28 :=
  row_of_check select 0xa28a2b4d34d34d34d34d34d345d75d75e082082aa8c30c 72 28 (by decide) (by decide) (by decide +kernel)
private theorem row72K29 : ValidSelect select → GoodRow 72 29 :=
  row_of_check select 0xa28a28ad34d34d34d34d34d345d75d75e082080c30c30c 72 29 (by decide) (by decide) (by decide +kernel)
private theorem row72K30 : ValidSelect select → GoodRow 72 30 :=
  row_of_check select 0xa28a28a2b4d34d34d34d34d345d75d75e080c30c30c30c 72 30 (by decide) (by decide) (by decide +kernel)
private theorem row72K31 : ValidSelect select → GoodRow 72 31 :=
  row_of_check select 0xa28a28a28ad34d34d34d34d345d75d75cc30c30c30c30c 72 31 (by decide) (by decide) (by decide +kernel)
private theorem row72K32 : ValidSelect select → GoodRow 72 32 :=
  row_of_check select 0xa28a28a28ad34d34d34d34d345d75d75cc30c30c30c30b 72 32 (by decide) (by decide) (by decide +kernel)
private theorem row72K33 : ValidSelect select → GoodRow 72 33 :=
  row_of_check select 0xa28a28a28a28ad34d34d34d345d75d75cc30c30b2cb2cb 72 33 (by decide) (by decide) (by decide +kernel)
private theorem row72K34 : ValidSelect select → GoodRow 72 34 :=
  row_of_check select 0xa28a28a28a28ad34d34d34d345d75d75cb2cb2cb2cb2cb 72 34 (by decide) (by decide) (by decide +kernel)
private theorem row72K35 : ValidSelect select → GoodRow 72 35 :=
  row_of_check select 0xa28a28a28a28a28a28ad34d345d75cb2cb2cb2ca28a28a 72 35 (by decide) (by decide) (by decide +kernel)
private theorem row72K36 : ValidSelect select → GoodRow 72 36 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 36 (by decide) (by decide) (by decide +kernel)
private theorem row72K37 : ValidSelect select → GoodRow 72 37 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 37 (by decide) (by decide) (by decide +kernel)
private theorem row72K38 : ValidSelect select → GoodRow 72 38 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 38 (by decide) (by decide) (by decide +kernel)
private theorem row72K39 : ValidSelect select → GoodRow 72 39 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 39 (by decide) (by decide) (by decide +kernel)
private theorem row72K40 : ValidSelect select → GoodRow 72 40 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 40 (by decide) (by decide) (by decide +kernel)
private theorem row72K41 : ValidSelect select → GoodRow 72 41 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 41 (by decide) (by decide) (by decide +kernel)
private theorem row72K42 : ValidSelect select → GoodRow 72 42 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 42 (by decide) (by decide) (by decide +kernel)
private theorem row72K43 : ValidSelect select → GoodRow 72 43 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 43 (by decide) (by decide) (by decide +kernel)
private theorem row72K44 : ValidSelect select → GoodRow 72 44 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 44 (by decide) (by decide) (by decide +kernel)
private theorem row72K45 : ValidSelect select → GoodRow 72 45 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 45 (by decide) (by decide) (by decide +kernel)
private theorem row72K46 : ValidSelect select → GoodRow 72 46 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 46 (by decide) (by decide) (by decide +kernel)
private theorem row72K47 : ValidSelect select → GoodRow 72 47 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 47 (by decide) (by decide) (by decide +kernel)
private theorem row72K48 : ValidSelect select → GoodRow 72 48 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 48 (by decide) (by decide) (by decide +kernel)
private theorem row72K49 : ValidSelect select → GoodRow 72 49 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 49 (by decide) (by decide) (by decide +kernel)
private theorem row72K50 : ValidSelect select → GoodRow 72 50 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 50 (by decide) (by decide) (by decide +kernel)
private theorem row72K51 : ValidSelect select → GoodRow 72 51 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 51 (by decide) (by decide) (by decide +kernel)
private theorem row72K52 : ValidSelect select → GoodRow 72 52 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 72 52 (by decide) (by decide) (by decide +kernel)
theorem support72 : ∀ k, 0 ≤ k → k ≤ 52 → ValidSelect select → GoodRow 72 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 0) (u := 52) row72K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 1) (u := 52) row72K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 2) (u := 52) row72K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 3) (u := 52) row72K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 4) (u := 52) row72K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 5) (u := 52) row72K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 6) (u := 52) row72K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 7) (u := 52) row72K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 8) (u := 52) row72K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 9) (u := 52) row72K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 10) (u := 52) row72K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 11) (u := 52) row72K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 12) (u := 52) row72K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 13) (u := 52) row72K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 14) (u := 52) row72K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 15) (u := 52) row72K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 16) (u := 52) row72K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 17) (u := 52) row72K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 18) (u := 52) row72K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 19) (u := 52) row72K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 20) (u := 52) row72K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 21) (u := 52) row72K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 22) (u := 52) row72K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 23) (u := 52) row72K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 24) (u := 52) row72K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 25) (u := 52) row72K25 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 26) (u := 52) row72K26 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 27) (u := 52) row72K27 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 28) (u := 52) row72K28 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 29) (u := 52) row72K29 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 30) (u := 52) row72K30 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 31) (u := 52) row72K31 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 32) (u := 52) row72K32 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 33) (u := 52) row72K33 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 34) (u := 52) row72K34 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 35) (u := 52) row72K35 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 36) (u := 52) row72K36 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 37) (u := 52) row72K37 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 38) (u := 52) row72K38 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 39) (u := 52) row72K39 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 40) (u := 52) row72K40 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 41) (u := 52) row72K41 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 42) (u := 52) row72K42 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 43) (u := 52) row72K43 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 44) (u := 52) row72K44 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 45) (u := 52) row72K45 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 46) (u := 52) row72K46 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 47) (u := 52) row72K47 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 48) (u := 52) row72K48 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 49) (u := 52) row72K49 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 50) (u := 52) row72K50 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 51) (u := 52) row72K51 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 72 k)) (l := 52) (u := 52) row72K52 ?_
  intro i h₁ h₂
  omega
#print axioms support72

end Erdos151.PriceCheck.Replay
