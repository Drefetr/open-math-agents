import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row40K0 : ValidSelect select → GoodRow 40 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f2f5ebd7af5e04081020408102040ba74a952a 40 0 (by decide) (by decide) (by decide +kernel)
private theorem row40K1 : ValidSelect select → GoodRow 40 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e5ebd7af5ebc08102040810205b3a74a952a 40 1 (by decide) (by decide) (by decide +kernel)
private theorem row40K2 : ValidSelect select → GoodRow 40 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd7810204081972db3a74a952a 40 2 (by decide) (by decide) (by decide +kernel)
private theorem row40K3 : ValidSelect select → GoodRow 40 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd78102040cb972db3a74a952a 40 3 (by decide) (by decide) (by decide +kernel)
private theorem row40K4 : ValidSelect select → GoodRow 40 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c797af5ebd78102040cb972db3a74a952a 40 4 (by decide) (by decide) (by decide +kernel)
private theorem row40K5 : ValidSelect select → GoodRow 40 5 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd78102040cb972db3a74a952a 40 5 (by decide) (by decide) (by decide +kernel)
private theorem row40K6 : ValidSelect select → GoodRow 40 6 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd78102040cb972db10204152a 40 6 (by decide) (by decide) (by decide +kernel)
private theorem row40K7 : ValidSelect select → GoodRow 40 7 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e7978102040cb972db10204082a 40 7 (by decide) (by decide) (by decide +kernel)
private theorem row40K8 : ValidSelect select → GoodRow 40 8 :=
  row_of_check select 0xa1e3c78f1e3c78f1e3c78f1e3c78f1e5e7978102040cb972c810204082a 40 8 (by decide) (by decide) (by decide +kernel)
private theorem row40K9 : ValidSelect select → GoodRow 40 9 :=
  row_of_check select 0xa142878f1e3c78f1e3c78f1e3c78f1e5e7978102065cb972c810204082a 40 9 (by decide) (by decide) (by decide +kernel)
private theorem row40K10 : ValidSelect select → GoodRow 40 10 :=
  row_of_check select 0xa142850a1e3c78f1e3c78f1e3c78f1e3c7a6a64c0534b972c810204082a 40 10 (by decide) (by decide) (by decide +kernel)
private theorem row40K11 : ValidSelect select → GoodRow 40 11 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c7a6a64c99326972c810204082a 40 11 (by decide) (by decide) (by decide +kernel)
private theorem row40K12 : ValidSelect select → GoodRow 40 12 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c7a6a64c993269640810204082a 40 12 (by decide) (by decide) (by decide +kernel)
private theorem row40K13 : ValidSelect select → GoodRow 40 13 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e5e7a6a64c9932696408102040819 40 13 (by decide) (by decide) (by decide +kernel)
private theorem row40K14 : ValidSelect select → GoodRow 40 14 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e5e7a6a64c9932696ec8102040819 40 14 (by decide) (by decide) (by decide +kernel)
private theorem row40K15 : ValidSelect select → GoodRow 40 15 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e5e7a6cd4c9932696ec8102040819 40 15 (by decide) (by decide) (by decide +kernel)
private theorem row40K16 : ValidSelect select → GoodRow 40 16 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5f366cd4c9932676ec810204078f 40 16 (by decide) (by decide) (by decide +kernel)
private theorem row40K17 : ValidSelect select → GoodRow 40 17 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5f366cd4c9932676ec810204078f 40 17 (by decide) (by decide) (by decide +kernel)
private theorem row40K18 : ValidSelect select → GoodRow 40 18 :=
  row_of_check select 0xa142850a142850a143060c183c78f1e5f366cd4c9932676ec810203c78f 40 18 (by decide) (by decide) (by decide +kernel)
private theorem row40K19 : ValidSelect select → GoodRow 40 19 :=
  row_of_check select 0xa142850a142850a142860c183060f1e5e8d1a34c9932676edc10203c78f 40 19 (by decide) (by decide) (by decide +kernel)
private theorem row40K20 : ValidSelect select → GoodRow 40 20 :=
  row_of_check select 0xa142850a142850a142860c183060c18468d1a3468d32676edc0f1e3c78f 40 20 (by decide) (by decide) (by decide +kernel)
theorem support40 : ∀ k, 0 ≤ k → k ≤ 20 → ValidSelect select → GoodRow 40 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 0) (u := 20) row40K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 1) (u := 20) row40K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 2) (u := 20) row40K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 3) (u := 20) row40K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 4) (u := 20) row40K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 5) (u := 20) row40K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 6) (u := 20) row40K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 7) (u := 20) row40K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 8) (u := 20) row40K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 9) (u := 20) row40K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 10) (u := 20) row40K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 11) (u := 20) row40K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 12) (u := 20) row40K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 13) (u := 20) row40K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 14) (u := 20) row40K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 15) (u := 20) row40K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 16) (u := 20) row40K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 17) (u := 20) row40K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 18) (u := 20) row40K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 19) (u := 20) row40K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 20) (u := 20) row40K20 ?_
  intro i h₁ h₂
  omega
#print axioms support40

end Erdos151.Cap20.Replay
