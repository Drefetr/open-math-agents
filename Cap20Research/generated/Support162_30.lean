import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row30K0 : ValidSelect select → GoodRow 30 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5cb972e5ba2040810 30 0 (by decide) (by decide) (by decide +kernel)
private theorem row30K1 : ValidSelect select → GoodRow 30 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e5902040810 30 1 (by decide) (by decide) (by decide +kernel)
private theorem row30K2 : ValidSelect select → GoodRow 30 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972dc102040810 30 2 (by decide) (by decide) (by decide +kernel)
private theorem row30K3 : ValidSelect select → GoodRow 30 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb70e1c102040838 30 3 (by decide) (by decide) (by decide +kernel)
private theorem row30K4 : ValidSelect select → GoodRow 30 4 :=
  row_of_check select 0xa142878f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 30 4 (by decide) (by decide) (by decide +kernel)
private theorem row30K5 : ValidSelect select → GoodRow 30 5 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 30 5 (by decide) (by decide) (by decide +kernel)
private theorem row30K6 : ValidSelect select → GoodRow 30 6 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 30 6 (by decide) (by decide) (by decide +kernel)
private theorem row30K7 : ValidSelect select → GoodRow 30 7 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c78d264ce1c3870e1c3870e1c38 30 7 (by decide) (by decide) (by decide +kernel)
private theorem row30K8 : ValidSelect select → GoodRow 30 8 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c68d1a4ce1c3870e1c3870e1c38 30 8 (by decide) (by decide) (by decide +kernel)
private theorem row30K9 : ValidSelect select → GoodRow 30 9 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a34e1c3870e1c3870e1c38 30 9 (by decide) (by decide) (by decide +kernel)
private theorem row30K10 : ValidSelect select → GoodRow 30 10 :=
  row_of_check select 0xa142850a142850a142850f1e3c78f1e3468d1a34e1c3870e1c3870e1c38 30 10 (by decide) (by decide) (by decide +kernel)
theorem support30 : ∀ k, 0 ≤ k → k ≤ 10 → ValidSelect select → GoodRow 30 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 0) (u := 10) row30K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 1) (u := 10) row30K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 2) (u := 10) row30K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 3) (u := 10) row30K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 4) (u := 10) row30K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 5) (u := 10) row30K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 6) (u := 10) row30K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 7) (u := 10) row30K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 8) (u := 10) row30K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 9) (u := 10) row30K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 10) (u := 10) row30K10 ?_
  intro i h₁ h₂
  omega
#print axioms support30

end Erdos151.Cap20.Replay
