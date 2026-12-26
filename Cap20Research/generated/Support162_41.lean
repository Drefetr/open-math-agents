import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row41K0 : ValidSelect select → GoodRow 41 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5e04081020408102040ba74a952a 41 0 (by decide) (by decide) (by decide +kernel)
private theorem row41K1 : ValidSelect select → GoodRow 41 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5e04081020408102040ba74a952a 41 1 (by decide) (by decide) (by decide +kernel)
private theorem row41K2 : ValidSelect select → GoodRow 41 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5e0408102040810205b3a74a952a 41 2 (by decide) (by decide) (by decide +kernel)
private theorem row41K3 : ValidSelect select → GoodRow 41 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebc0810204081972db3a74a952a 41 3 (by decide) (by decide) (by decide +kernel)
private theorem row41K4 : ValidSelect select → GoodRow 41 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebc0810204081972db3a74a952a 41 4 (by decide) (by decide) (by decide +kernel)
private theorem row41K5 : ValidSelect select → GoodRow 41 5 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebc08102040cb972db3a74a952a 41 5 (by decide) (by decide) (by decide +kernel)
private theorem row41K6 : ValidSelect select → GoodRow 41 6 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e7808102040cb972db1020a952a 41 6 (by decide) (by decide) (by decide +kernel)
private theorem row41K7 : ValidSelect select → GoodRow 41 7 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e7808102040cb972db10204152a 41 7 (by decide) (by decide) (by decide +kernel)
private theorem row41K8 : ValidSelect select → GoodRow 41 8 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e7808102040cb972db10204082a 41 8 (by decide) (by decide) (by decide +kernel)
private theorem row41K9 : ValidSelect select → GoodRow 41 9 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e5e7978102040cb972c8102040819 41 9 (by decide) (by decide) (by decide +kernel)
private theorem row41K10 : ValidSelect select → GoodRow 41 10 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e5e7a68102040cb972c8102040819 41 10 (by decide) (by decide) (by decide +kernel)
private theorem row41K11 : ValidSelect select → GoodRow 41 11 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c7a6a64c05326972c8102040819 41 11 (by decide) (by decide) (by decide +kernel)
private theorem row41K12 : ValidSelect select → GoodRow 41 12 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c7a6a64c9932696408102040819 41 12 (by decide) (by decide) (by decide +kernel)
private theorem row41K13 : ValidSelect select → GoodRow 41 13 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e5e7a6a64c9932696408102040819 41 13 (by decide) (by decide) (by decide +kernel)
private theorem row41K14 : ValidSelect select → GoodRow 41 14 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e5e7a6a64c9932696ec8102040819 41 14 (by decide) (by decide) (by decide +kernel)
private theorem row41K15 : ValidSelect select → GoodRow 41 15 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e5e7a6cd4c9932696ec8102040819 41 15 (by decide) (by decide) (by decide +kernel)
private theorem row41K16 : ValidSelect select → GoodRow 41 16 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5e7a6cd4c9932676ec8102040819 41 16 (by decide) (by decide) (by decide +kernel)
private theorem row41K17 : ValidSelect select → GoodRow 41 17 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5f366cd4c9932676ec810204078f 41 17 (by decide) (by decide) (by decide +kernel)
private theorem row41K18 : ValidSelect select → GoodRow 41 18 :=
  row_of_check select 0xa142850a142850a143060f1e3c78f1e5f366cd4c9932676ec810203c78f 41 18 (by decide) (by decide) (by decide +kernel)
private theorem row41K19 : ValidSelect select → GoodRow 41 19 :=
  row_of_check select 0xa142850a142850a142860c183c78f1e5f366cd4c9932676edc10203c78f 41 19 (by decide) (by decide) (by decide +kernel)
private theorem row41K20 : ValidSelect select → GoodRow 41 20 :=
  row_of_check select 0xa142850a142850a142860c183060c185e8d1a3469932676edc10203c78f 41 20 (by decide) (by decide) (by decide +kernel)
private theorem row41K21 : ValidSelect select → GoodRow 41 21 :=
  row_of_check select 0xa142850a142850a142860c183060c18468d1a3468d33264c9c0f1e3c78f 41 21 (by decide) (by decide) (by decide +kernel)
theorem support41 : ∀ k, 0 ≤ k → k ≤ 21 → ValidSelect select → GoodRow 41 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 0) (u := 21) row41K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 1) (u := 21) row41K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 2) (u := 21) row41K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 3) (u := 21) row41K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 4) (u := 21) row41K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 5) (u := 21) row41K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 6) (u := 21) row41K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 7) (u := 21) row41K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 8) (u := 21) row41K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 9) (u := 21) row41K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 10) (u := 21) row41K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 11) (u := 21) row41K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 12) (u := 21) row41K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 13) (u := 21) row41K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 14) (u := 21) row41K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 15) (u := 21) row41K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 16) (u := 21) row41K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 17) (u := 21) row41K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 18) (u := 21) row41K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 19) (u := 21) row41K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 20) (u := 21) row41K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 21) (u := 21) row41K21 ?_
  intro i h₁ h₂
  omega
#print axioms support41

end Erdos151.Cap20.Replay
