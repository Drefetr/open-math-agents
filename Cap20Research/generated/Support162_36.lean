import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row36K0 : ValidSelect select → GoodRow 36 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3cbd7af5ebd781032e5cb972e5ba74e9d3a 36 0 (by decide) (by decide) (by decide +kernel)
private theorem row36K1 : ValidSelect select → GoodRow 36 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c797af5ebd781032e5cb972e5ba74e9d3a 36 1 (by decide) (by decide) (by decide +kernel)
private theorem row36K2 : ValidSelect select → GoodRow 36 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd781032e5cb972e5ba74e9d2a 36 2 (by decide) (by decide) (by decide +kernel)
private theorem row36K3 : ValidSelect select → GoodRow 36 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd7cb972e5cb972e5ba74e952a 36 3 (by decide) (by decide) (by decide +kernel)
private theorem row36K4 : ValidSelect select → GoodRow 36 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e797cb972e5cb972e5ba74e952a 36 4 (by decide) (by decide) (by decide +kernel)
private theorem row36K5 : ValidSelect select → GoodRow 36 5 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e797cb972e5cb972e5ba744082a 36 5 (by decide) (by decide) (by decide +kernel)
private theorem row36K6 : ValidSelect select → GoodRow 36 6 :=
  row_of_check select 0xa1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba204082a 36 6 (by decide) (by decide) (by decide +kernel)
private theorem row36K7 : ValidSelect select → GoodRow 36 7 :=
  row_of_check select 0xa142878f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e590204082a 36 7 (by decide) (by decide) (by decide +kernel)
private theorem row36K8 : ValidSelect select → GoodRow 36 8 :=
  row_of_check select 0xa142850a1e3c78f1e3c78f1e3c78f1e3c78f264d2e5cb972dc10204082a 36 8 (by decide) (by decide) (by decide +kernel)
private theorem row36K9 : ValidSelect select → GoodRow 36 9 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264d2e5cb96e1c10204082a 36 9 (by decide) (by decide) (by decide +kernel)
private theorem row36K10 : ValidSelect select → GoodRow 36 10 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c793264c9934b70e1c382040838 36 10 (by decide) (by decide) (by decide +kernel)
private theorem row36K11 : ValidSelect select → GoodRow 36 11 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c793264c9934b70e1c3870e0838 36 11 (by decide) (by decide) (by decide +kernel)
private theorem row36K12 : ValidSelect select → GoodRow 36 12 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c793264c9933870e1c3870e1c38 36 12 (by decide) (by decide) (by decide +kernel)
private theorem row36K13 : ValidSelect select → GoodRow 36 13 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c793264c9933870e1c3870e078f 36 13 (by decide) (by decide) (by decide +kernel)
private theorem row36K14 : ValidSelect select → GoodRow 36 14 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3c78d264c9933870e1c3870e078f 36 14 (by decide) (by decide) (by decide +kernel)
private theorem row36K15 : ValidSelect select → GoodRow 36 15 :=
  row_of_check select 0xa142850a142850a142860f1e3c78f1e5e68d1a4c9933870e1c38703c78f 36 15 (by decide) (by decide) (by decide +kernel)
private theorem row36K16 : ValidSelect select → GoodRow 36 16 :=
  row_of_check select 0xa142850a142850a142860c183060f1e3468d1a469933870e1c38703c78f 36 16 (by decide) (by decide) (by decide +kernel)
theorem support36 : ∀ k, 0 ≤ k → k ≤ 16 → ValidSelect select → GoodRow 36 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 0) (u := 16) row36K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 1) (u := 16) row36K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 2) (u := 16) row36K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 3) (u := 16) row36K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 4) (u := 16) row36K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 5) (u := 16) row36K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 6) (u := 16) row36K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 7) (u := 16) row36K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 8) (u := 16) row36K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 9) (u := 16) row36K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 10) (u := 16) row36K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 11) (u := 16) row36K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 12) (u := 16) row36K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 13) (u := 16) row36K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 14) (u := 16) row36K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 15) (u := 16) row36K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 16) (u := 16) row36K16 ?_
  intro i h₁ h₂
  omega
#print axioms support36

end Erdos151.Cap20.Replay
