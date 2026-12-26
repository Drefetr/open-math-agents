import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row39K0 : ValidSelect select → GoodRow 39 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f2f5ebd7af5ebd7810204081972e5ba74a952a 39 0 (by decide) (by decide) (by decide +kernel)
private theorem row39K1 : ValidSelect select → GoodRow 39 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd78102040cb972db3a74a952a 39 1 (by decide) (by decide) (by decide +kernel)
private theorem row39K2 : ValidSelect select → GoodRow 39 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd78102040cb972db3a74a952a 39 2 (by decide) (by decide) (by decide +kernel)
private theorem row39K3 : ValidSelect select → GoodRow 39 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd78102040cb972e5ba74a952a 39 3 (by decide) (by decide) (by decide +kernel)
private theorem row39K4 : ValidSelect select → GoodRow 39 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c797af5ebd78102040cb972e5ba74a952a 39 4 (by decide) (by decide) (by decide +kernel)
private theorem row39K5 : ValidSelect select → GoodRow 39 5 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd78102040cb972e5ba74a952a 39 5 (by decide) (by decide) (by decide +kernel)
private theorem row39K6 : ValidSelect select → GoodRow 39 6 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd78102040cb972db10204152a 39 6 (by decide) (by decide) (by decide +kernel)
private theorem row39K7 : ValidSelect select → GoodRow 39 7 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e7978102065cb972db10204082a 39 7 (by decide) (by decide) (by decide +kernel)
private theorem row39K8 : ValidSelect select → GoodRow 39 8 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e5e7978102065cb972c810204082a 39 8 (by decide) (by decide) (by decide +kernel)
private theorem row39K9 : ValidSelect select → GoodRow 39 9 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e3c78f264c0534b972c810204082a 39 9 (by decide) (by decide) (by decide +kernel)
private theorem row39K10 : ValidSelect select → GoodRow 39 10 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f264c9934b972c810204082a 39 10 (by decide) (by decide) (by decide +kernel)
private theorem row39K11 : ValidSelect select → GoodRow 39 11 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c7a6a64c9934b972c810204082a 39 11 (by decide) (by decide) (by decide +kernel)
private theorem row39K12 : ValidSelect select → GoodRow 39 12 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c7a6a64c993269640810204082a 39 12 (by decide) (by decide) (by decide +kernel)
private theorem row39K13 : ValidSelect select → GoodRow 39 13 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e5e7a6a64c9932696408102040819 39 13 (by decide) (by decide) (by decide +kernel)
private theorem row39K14 : ValidSelect select → GoodRow 39 14 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e5e7a6a64c9932696ec8102040819 39 14 (by decide) (by decide) (by decide +kernel)
private theorem row39K15 : ValidSelect select → GoodRow 39 15 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5e7a6cd4c9932696ec810204080f 39 15 (by decide) (by decide) (by decide +kernel)
private theorem row39K16 : ValidSelect select → GoodRow 39 16 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5e7a6cd4c9932676ec810204078f 39 16 (by decide) (by decide) (by decide +kernel)
private theorem row39K17 : ValidSelect select → GoodRow 39 17 :=
  row_of_check select 0xa142850a142850a142860f1e3c78f1e5f366cd4c9932676edc10203c78f 39 17 (by decide) (by decide) (by decide +kernel)
private theorem row39K18 : ValidSelect select → GoodRow 39 18 :=
  row_of_check select 0xa142850a142850a142860c183060f1e5f366cd4c9932676edc10203c78f 39 18 (by decide) (by decide) (by decide +kernel)
private theorem row39K19 : ValidSelect select → GoodRow 39 19 :=
  row_of_check select 0xa142850a142850a142860c183060c18468d1a3468d32676edc38203c78f 39 19 (by decide) (by decide) (by decide +kernel)
theorem support39 : ∀ k, 0 ≤ k → k ≤ 19 → ValidSelect select → GoodRow 39 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 0) (u := 19) row39K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 1) (u := 19) row39K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 2) (u := 19) row39K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 3) (u := 19) row39K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 4) (u := 19) row39K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 5) (u := 19) row39K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 6) (u := 19) row39K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 7) (u := 19) row39K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 8) (u := 19) row39K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 9) (u := 19) row39K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 10) (u := 19) row39K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 11) (u := 19) row39K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 12) (u := 19) row39K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 13) (u := 19) row39K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 14) (u := 19) row39K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 15) (u := 19) row39K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 16) (u := 19) row39K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 17) (u := 19) row39K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 18) (u := 19) row39K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 19) (u := 19) row39K19 ?_
  intro i h₁ h₂
  omega
#print axioms support39

end Erdos151.Cap20.Replay
