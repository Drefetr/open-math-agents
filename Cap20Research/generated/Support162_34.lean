import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row34K0 : ValidSelect select → GoodRow 34 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f01032e5cb972e5ba74e9d3a 34 0 (by decide) (by decide) (by decide +kernel)
private theorem row34K1 : ValidSelect select → GoodRow 34 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d3a 34 1 (by decide) (by decide) (by decide +kernel)
private theorem row34K2 : ValidSelect select → GoodRow 34 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d2a 34 2 (by decide) (by decide) (by decide +kernel)
private theorem row34K3 : ValidSelect select → GoodRow 34 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba744082a 34 3 (by decide) (by decide) (by decide +kernel)
private theorem row34K4 : ValidSelect select → GoodRow 34 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba204082a 34 4 (by decide) (by decide) (by decide +kernel)
private theorem row34K5 : ValidSelect select → GoodRow 34 5 :=
  row_of_check select 0xa1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e590204082a 34 5 (by decide) (by decide) (by decide +kernel)
private theorem row34K6 : ValidSelect select → GoodRow 34 6 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5cb96e1c102040838 34 6 (by decide) (by decide) (by decide +kernel)
private theorem row34K7 : ValidSelect select → GoodRow 34 7 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f264d2e5cb70e1c382040838 34 7 (by decide) (by decide) (by decide +kernel)
private theorem row34K8 : ValidSelect select → GoodRow 34 8 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264d2d33870e1c3870e1c38 34 8 (by decide) (by decide) (by decide +kernel)
private theorem row34K9 : ValidSelect select → GoodRow 34 9 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264c9933870e1c3870e1c38 34 9 (by decide) (by decide) (by decide +kernel)
private theorem row34K10 : ValidSelect select → GoodRow 34 10 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c793264c9933870e1c3870e1c38 34 10 (by decide) (by decide) (by decide +kernel)
private theorem row34K11 : ValidSelect select → GoodRow 34 11 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d264ce1c3870e1c3870e1c38 34 11 (by decide) (by decide) (by decide +kernel)
private theorem row34K12 : ValidSelect select → GoodRow 34 12 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3c68d1a4ce1c3870e1c3870e1c38 34 12 (by decide) (by decide) (by decide +kernel)
private theorem row34K13 : ValidSelect select → GoodRow 34 13 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a4ce1c3870e1c3870e078f 34 13 (by decide) (by decide) (by decide +kernel)
private theorem row34K14 : ValidSelect select → GoodRow 34 14 :=
  row_of_check select 0xa142850a142850a142850c183c78f1e3468d1a34e1c3870e1c3870e078f 34 14 (by decide) (by decide) (by decide +kernel)
theorem support34 : ∀ k, 0 ≤ k → k ≤ 14 → ValidSelect select → GoodRow 34 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 0) (u := 14) row34K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 1) (u := 14) row34K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 2) (u := 14) row34K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 3) (u := 14) row34K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 4) (u := 14) row34K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 5) (u := 14) row34K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 6) (u := 14) row34K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 7) (u := 14) row34K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 8) (u := 14) row34K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 9) (u := 14) row34K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 10) (u := 14) row34K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 11) (u := 14) row34K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 12) (u := 14) row34K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 13) (u := 14) row34K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 14) (u := 14) row34K14 ?_
  intro i h₁ h₂
  omega
#print axioms support34

end Erdos151.Cap20.Replay
