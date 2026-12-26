import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row37K0 : ValidSelect select → GoodRow 37 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd78102040cb972e5ba74e9d3a 37 0 (by decide) (by decide) (by decide +kernel)
private theorem row37K1 : ValidSelect select → GoodRow 37 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd78102040cb972e5ba74e9d3a 37 1 (by decide) (by decide) (by decide +kernel)
private theorem row37K2 : ValidSelect select → GoodRow 37 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c797af5ebd78102065cb972e5ba74e9d2a 37 2 (by decide) (by decide) (by decide +kernel)
private theorem row37K3 : ValidSelect select → GoodRow 37 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd78102065cb972e5ba74e952a 37 3 (by decide) (by decide) (by decide +kernel)
private theorem row37K4 : ValidSelect select → GoodRow 37 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd781032e5cb972e5ba74e952a 37 4 (by decide) (by decide) (by decide +kernel)
private theorem row37K5 : ValidSelect select → GoodRow 37 5 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e79781032e5cb972e5ba74a952a 37 5 (by decide) (by decide) (by decide +kernel)
private theorem row37K6 : ValidSelect select → GoodRow 37 6 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e797cb972e5cb972e5ba744152a 37 6 (by decide) (by decide) (by decide +kernel)
private theorem row37K7 : ValidSelect select → GoodRow 37 7 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e5ba204082a 37 7 (by decide) (by decide) (by decide +kernel)
private theorem row37K8 : ValidSelect select → GoodRow 37 8 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e3c78f264d2e5cb972e590204082a 37 8 (by decide) (by decide) (by decide +kernel)
private theorem row37K9 : ValidSelect select → GoodRow 37 9 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f264d2e5cb972e590204082a 37 9 (by decide) (by decide) (by decide +kernel)
private theorem row37K10 : ValidSelect select → GoodRow 37 10 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264c9934b972dc10204082a 37 10 (by decide) (by decide) (by decide +kernel)
private theorem row37K11 : ValidSelect select → GoodRow 37 11 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c793264c9934b96e1c10204082a 37 11 (by decide) (by decide) (by decide +kernel)
private theorem row37K12 : ValidSelect select → GoodRow 37 12 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c793264c9934b96e1c102040838 37 12 (by decide) (by decide) (by decide +kernel)
private theorem row37K13 : ValidSelect select → GoodRow 37 13 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c793264c9934b70e1c102040838 37 13 (by decide) (by decide) (by decide +kernel)
private theorem row37K14 : ValidSelect select → GoodRow 37 14 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e5e7a6a64c9932670e1c38204078f 37 14 (by decide) (by decide) (by decide +kernel)
private theorem row37K15 : ValidSelect select → GoodRow 37 15 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e5e7a6a64c9932670e1c38703c78f 37 15 (by decide) (by decide) (by decide +kernel)
private theorem row37K16 : ValidSelect select → GoodRow 37 16 :=
  row_of_check select 0xa142850a142850a142860c183c78f1e5e78d264c9933870e1c38703c78f 37 16 (by decide) (by decide) (by decide +kernel)
private theorem row37K17 : ValidSelect select → GoodRow 37 17 :=
  row_of_check select 0xa142850a142850a142860c183060f1e4668d1a468d33870e1c38703c78f 37 17 (by decide) (by decide) (by decide +kernel)
theorem support37 : ∀ k, 0 ≤ k → k ≤ 17 → ValidSelect select → GoodRow 37 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 0) (u := 17) row37K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 1) (u := 17) row37K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 2) (u := 17) row37K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 3) (u := 17) row37K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 4) (u := 17) row37K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 5) (u := 17) row37K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 6) (u := 17) row37K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 7) (u := 17) row37K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 8) (u := 17) row37K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 9) (u := 17) row37K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 10) (u := 17) row37K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 11) (u := 17) row37K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 12) (u := 17) row37K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 13) (u := 17) row37K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 14) (u := 17) row37K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 15) (u := 17) row37K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 16) (u := 17) row37K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 17) (u := 17) row37K17 ?_
  intro i h₁ h₂
  omega
#print axioms support37

end Erdos151.Cap20.Replay
