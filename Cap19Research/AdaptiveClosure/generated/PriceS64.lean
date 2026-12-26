import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row64K0 : ValidSelect select → GoodRow 64 0 :=
  row_of_check select 0x1e79e79e79e79e79e65965979e79e79e79e794514514522 64 0 (by decide) (by decide) (by decide +kernel)
private theorem row64K1 : ValidSelect select → GoodRow 64 1 :=
  row_of_check select 0x1965965965965965965965979e79e79e79e7a7514514522 64 1 (by decide) (by decide) (by decide +kernel)
private theorem row64K2 : ValidSelect select → GoodRow 64 2 :=
  row_of_check select 0x1965965965965965965965979e79e79e79e7a7514514522 64 2 (by decide) (by decide) (by decide +kernel)
private theorem row64K3 : ValidSelect select → GoodRow 64 3 :=
  row_of_check select 0x1965965965965965965965979e79e79e79ede7514514522 64 3 (by decide) (by decide) (by decide +kernel)
private theorem row64K4 : ValidSelect select → GoodRow 64 4 :=
  row_of_check select 0x1965965965965965965965979e79e79e7b7de79d4514522 64 4 (by decide) (by decide) (by decide +kernel)
private theorem row64K5 : ValidSelect select → GoodRow 64 5 :=
  row_of_check select 0x1965965965965965965965979e79e79e7b7de79d4514522 64 5 (by decide) (by decide) (by decide +kernel)
private theorem row64K6 : ValidSelect select → GoodRow 64 6 :=
  row_of_check select 0x1965965965965965965965979e79e79e7b7de79d4514522 64 6 (by decide) (by decide) (by decide +kernel)
private theorem row64K7 : ValidSelect select → GoodRow 64 7 :=
  row_of_check select 0x1965965965965965965967479e79e79e7b7de79d4514522 64 7 (by decide) (by decide) (by decide +kernel)
private theorem row64K8 : ValidSelect select → GoodRow 64 8 :=
  row_of_check select 0x19659659659659659659674d1e79e79e7b7de79d4514522 64 8 (by decide) (by decide) (by decide +kernel)
private theorem row64K9 : ValidSelect select → GoodRow 64 9 :=
  row_of_check select 0x19659659659659659659674d1e79e79e7b7de79d4514522 64 9 (by decide) (by decide) (by decide +kernel)
private theorem row64K10 : ValidSelect select → GoodRow 64 10 :=
  row_of_check select 0x19659659659659659659674d1e79e79e7b7de79d4514522 64 10 (by decide) (by decide) (by decide +kernel)
private theorem row64K11 : ValidSelect select → GoodRow 64 11 :=
  row_of_check select 0x19659659659659659659674d1e79e7acb37de79d4514522 64 11 (by decide) (by decide) (by decide +kernel)
private theorem row64K12 : ValidSelect select → GoodRow 64 12 :=
  row_of_check select 0x19659659659659659659674d1e79e7acb37df89d4514522 64 12 (by decide) (by decide) (by decide +kernel)
private theorem row64K13 : ValidSelect select → GoodRow 64 13 :=
  row_of_check select 0x19659659659659659659674d1e79e7acc37df8e14514522 64 13 (by decide) (by decide) (by decide +kernel)
private theorem row64K14 : ValidSelect select → GoodRow 64 14 :=
  row_of_check select 0x34d34d34d34d34659659d34d1e79e7acc37ddbe14514522 64 14 (by decide) (by decide) (by decide +kernel)
private theorem row64K15 : ValidSelect select → GoodRow 64 15 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d1e79e7acc37ddbe14514522 64 15 (by decide) (by decide) (by decide +kernel)
private theorem row64K16 : ValidSelect select → GoodRow 64 16 :=
  row_of_check select 0x34d34d34d34d34659659674d1e79eb2cc37ddbe14d65962 64 16 (by decide) (by decide) (by decide +kernel)
private theorem row64K17 : ValidSelect select → GoodRow 64 17 :=
  row_of_check select 0x34d34d34d34d34659659d34d3479eb2cc376dbe1faa5962 64 17 (by decide) (by decide) (by decide +kernel)
private theorem row64K18 : ValidSelect select → GoodRow 64 18 :=
  row_of_check select 0x19659659659659659659674d3479eb2cc376dbe1faa5962 64 18 (by decide) (by decide) (by decide +kernel)
private theorem row64K19 : ValidSelect select → GoodRow 64 19 :=
  row_of_check select 0x34d34d34d34d34659659d34d3479eb2cc1b6dbe1faa5962 64 19 (by decide) (by decide) (by decide +kernel)
private theorem row64K20 : ValidSelect select → GoodRow 64 20 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479eb2cc1b6db7dfaa5962 64 20 (by decide) (by decide) (by decide +kernel)
private theorem row64K21 : ValidSelect select → GoodRow 64 21 :=
  row_of_check select 0x34d34d34d34d34d34d34d34d3479eb2cc1b6db7dfaa5962 64 21 (by decide) (by decide) (by decide +kernel)
private theorem row64K22 : ValidSelect select → GoodRow 64 22 :=
  row_of_check select 0xa2b4d34d34d34d34d34d34d3479ec30c1b6db7dfaa5962 64 22 (by decide) (by decide) (by decide +kernel)
private theorem row64K23 : ValidSelect select → GoodRow 64 23 :=
  row_of_check select 0xa293d34d34d34d34d34d34d3479ec30c1b6db7dfaaa965 64 23 (by decide) (by decide) (by decide +kernel)
private theorem row64K24 : ValidSelect select → GoodRow 64 24 :=
  row_of_check select 0xa28a2b4d34d34d34d34d34d3479ec30c1b6db7dfaa594c 64 24 (by decide) (by decide) (by decide +kernel)
private theorem row64K25 : ValidSelect select → GoodRow 64 25 :=
  row_of_check select 0xa28a2b4d34d34d34d34d34d3479ec30c1b6db7dfaa530c 64 25 (by decide) (by decide) (by decide +kernel)
private theorem row64K26 : ValidSelect select → GoodRow 64 26 :=
  row_of_check select 0xa28a28a2b4d34d34d34d34d3479ec30c1b6db7dfa8c30c 64 26 (by decide) (by decide) (by decide +kernel)
private theorem row64K27 : ValidSelect select → GoodRow 64 27 :=
  row_of_check select 0xa28a28a2b4d34d34d34d34d3479ec30c28a1ba1f30c30c 64 27 (by decide) (by decide) (by decide +kernel)
private theorem row64K28 : ValidSelect select → GoodRow 64 28 :=
  row_of_check select 0xa28a28a28ad34d34d34d34d347b0c30c28a28a1f30c30c 64 28 (by decide) (by decide) (by decide +kernel)
private theorem row64K29 : ValidSelect select → GoodRow 64 29 :=
  row_of_check select 0xa28a28a28a2b4d34d34d34d347b0c30c28a28a0c30c30b 64 29 (by decide) (by decide) (by decide +kernel)
private theorem row64K30 : ValidSelect select → GoodRow 64 30 :=
  row_of_check select 0xa28a28a28a28ad34d34d34d34a30c28a28a28a0b2cb2cb 64 30 (by decide) (by decide) (by decide +kernel)
private theorem row64K31 : ValidSelect select → GoodRow 64 31 :=
  row_of_check select 0xa28a28a28a28a28a28ad34d34a28a28a0b2cb2ca28a28a 64 31 (by decide) (by decide) (by decide +kernel)
private theorem row64K32 : ValidSelect select → GoodRow 64 32 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 32 (by decide) (by decide) (by decide +kernel)
private theorem row64K33 : ValidSelect select → GoodRow 64 33 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 33 (by decide) (by decide) (by decide +kernel)
private theorem row64K34 : ValidSelect select → GoodRow 64 34 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 34 (by decide) (by decide) (by decide +kernel)
private theorem row64K35 : ValidSelect select → GoodRow 64 35 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 35 (by decide) (by decide) (by decide +kernel)
private theorem row64K36 : ValidSelect select → GoodRow 64 36 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 36 (by decide) (by decide) (by decide +kernel)
private theorem row64K37 : ValidSelect select → GoodRow 64 37 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 37 (by decide) (by decide) (by decide +kernel)
private theorem row64K38 : ValidSelect select → GoodRow 64 38 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 38 (by decide) (by decide) (by decide +kernel)
private theorem row64K39 : ValidSelect select → GoodRow 64 39 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 39 (by decide) (by decide) (by decide +kernel)
private theorem row64K40 : ValidSelect select → GoodRow 64 40 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 40 (by decide) (by decide) (by decide +kernel)
private theorem row64K41 : ValidSelect select → GoodRow 64 41 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 41 (by decide) (by decide) (by decide +kernel)
private theorem row64K42 : ValidSelect select → GoodRow 64 42 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 42 (by decide) (by decide) (by decide +kernel)
private theorem row64K43 : ValidSelect select → GoodRow 64 43 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 43 (by decide) (by decide) (by decide +kernel)
private theorem row64K44 : ValidSelect select → GoodRow 64 44 :=
  row_of_check select 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a 64 44 (by decide) (by decide) (by decide +kernel)
theorem support64 : ∀ k, 0 ≤ k → k ≤ 44 → ValidSelect select → GoodRow 64 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 0) (u := 44) row64K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 1) (u := 44) row64K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 2) (u := 44) row64K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 3) (u := 44) row64K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 4) (u := 44) row64K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 5) (u := 44) row64K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 6) (u := 44) row64K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 7) (u := 44) row64K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 8) (u := 44) row64K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 9) (u := 44) row64K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 10) (u := 44) row64K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 11) (u := 44) row64K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 12) (u := 44) row64K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 13) (u := 44) row64K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 14) (u := 44) row64K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 15) (u := 44) row64K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 16) (u := 44) row64K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 17) (u := 44) row64K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 18) (u := 44) row64K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 19) (u := 44) row64K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 20) (u := 44) row64K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 21) (u := 44) row64K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 22) (u := 44) row64K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 23) (u := 44) row64K23 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 24) (u := 44) row64K24 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 25) (u := 44) row64K25 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 26) (u := 44) row64K26 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 27) (u := 44) row64K27 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 28) (u := 44) row64K28 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 29) (u := 44) row64K29 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 30) (u := 44) row64K30 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 31) (u := 44) row64K31 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 32) (u := 44) row64K32 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 33) (u := 44) row64K33 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 34) (u := 44) row64K34 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 35) (u := 44) row64K35 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 36) (u := 44) row64K36 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 37) (u := 44) row64K37 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 38) (u := 44) row64K38 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 39) (u := 44) row64K39 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 40) (u := 44) row64K40 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 41) (u := 44) row64K41 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 42) (u := 44) row64K42 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 43) (u := 44) row64K43 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 64 k)) (l := 44) (u := 44) row64K44 ?_
  intro i h₁ h₂
  omega
#print axioms support64

end Erdos151.PriceCheck.Replay
