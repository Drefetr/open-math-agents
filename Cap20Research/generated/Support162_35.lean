import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row35K0 : ValidSelect select → GoodRow 35 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c797af5ebd781032e5cb972e5ba74e9d3a 35 0 (by decide) (by decide) (by decide +kernel)
private theorem row35K1 : ValidSelect select → GoodRow 35 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd781032e5cb972e5ba74e9d3a 35 1 (by decide) (by decide) (by decide +kernel)
private theorem row35K2 : ValidSelect select → GoodRow 35 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5ebd7cb972e5cb972e5ba74e9d2a 35 2 (by decide) (by decide) (by decide +kernel)
private theorem row35K3 : ValidSelect select → GoodRow 35 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e797cb972e5cb972e5ba74e952a 35 3 (by decide) (by decide) (by decide +kernel)
private theorem row35K4 : ValidSelect select → GoodRow 35 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e5e78f4b972e5cb972e5ba744082a 35 4 (by decide) (by decide) (by decide +kernel)
private theorem row35K5 : ValidSelect select → GoodRow 35 5 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba204082a 35 5 (by decide) (by decide) (by decide +kernel)
private theorem row35K6 : ValidSelect select → GoodRow 35 6 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e590204082a 35 6 (by decide) (by decide) (by decide +kernel)
private theorem row35K7 : ValidSelect select → GoodRow 35 7 :=
  row_of_check select 0xa142850a1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5cb96e1c10204082a 35 7 (by decide) (by decide) (by decide +kernel)
private theorem row35K8 : ValidSelect select → GoodRow 35 8 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f264d2e5cb70e1c382040838 35 8 (by decide) (by decide) (by decide +kernel)
private theorem row35K9 : ValidSelect select → GoodRow 35 9 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264c9933870e1c3870e1c38 35 9 (by decide) (by decide) (by decide +kernel)
private theorem row35K10 : ValidSelect select → GoodRow 35 10 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c793264c9933870e1c3870e1c38 35 10 (by decide) (by decide) (by decide +kernel)
private theorem row35K11 : ValidSelect select → GoodRow 35 11 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c793264c9933870e1c3870e1c38 35 11 (by decide) (by decide) (by decide +kernel)
private theorem row35K12 : ValidSelect select → GoodRow 35 12 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c793264c9933870e1c3870e1c38 35 12 (by decide) (by decide) (by decide +kernel)
private theorem row35K13 : ValidSelect select → GoodRow 35 13 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3c78d1a4ce1c3870e1c3870e078f 35 13 (by decide) (by decide) (by decide +kernel)
private theorem row35K14 : ValidSelect select → GoodRow 35 14 :=
  row_of_check select 0xa142850a142850a142860f1e3c78f1e3468d1a4ce1c3870e1c3870e078f 35 14 (by decide) (by decide) (by decide +kernel)
private theorem row35K15 : ValidSelect select → GoodRow 35 15 :=
  row_of_check select 0xa142850a142850a142860c183060f1e3468d1a4ce1c3870e1c38703c78f 35 15 (by decide) (by decide) (by decide +kernel)
theorem support35 : ∀ k, 0 ≤ k → k ≤ 15 → ValidSelect select → GoodRow 35 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 0) (u := 15) row35K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 1) (u := 15) row35K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 2) (u := 15) row35K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 3) (u := 15) row35K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 4) (u := 15) row35K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 5) (u := 15) row35K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 6) (u := 15) row35K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 7) (u := 15) row35K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 8) (u := 15) row35K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 9) (u := 15) row35K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 10) (u := 15) row35K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 11) (u := 15) row35K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 12) (u := 15) row35K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 13) (u := 15) row35K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 14) (u := 15) row35K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 35 k)) (l := 15) (u := 15) row35K15 ?_
  intro i h₁ h₂
  omega
#print axioms support35

end Erdos151.Cap20.Replay
