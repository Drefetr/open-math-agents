import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row29K0 : ValidSelect select → GoodRow 29 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5cb972e5902040810 29 0 (by decide) (by decide) (by decide +kernel)
private theorem row29K1 : ValidSelect select → GoodRow 29 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5cb972dc102040810 29 1 (by decide) (by decide) (by decide +kernel)
private theorem row29K2 : ValidSelect select → GoodRow 29 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb70e1c102040838 29 2 (by decide) (by decide) (by decide +kernel)
private theorem row29K3 : ValidSelect select → GoodRow 29 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 29 3 (by decide) (by decide) (by decide +kernel)
private theorem row29K4 : ValidSelect select → GoodRow 29 4 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 29 4 (by decide) (by decide) (by decide +kernel)
private theorem row29K5 : ValidSelect select → GoodRow 29 5 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 29 5 (by decide) (by decide) (by decide +kernel)
private theorem row29K6 : ValidSelect select → GoodRow 29 6 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 29 6 (by decide) (by decide) (by decide +kernel)
private theorem row29K7 : ValidSelect select → GoodRow 29 7 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d1a4ce1c3870e1c3870e1c38 29 7 (by decide) (by decide) (by decide +kernel)
private theorem row29K8 : ValidSelect select → GoodRow 29 8 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a70e1c3870e1c3870e1c38 29 8 (by decide) (by decide) (by decide +kernel)
private theorem row29K9 : ValidSelect select → GoodRow 29 9 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a34e1c3870e1c3870e1c38 29 9 (by decide) (by decide) (by decide +kernel)
theorem support29 : ∀ k, 0 ≤ k → k ≤ 9 → ValidSelect select → GoodRow 29 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 0) (u := 9) row29K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 1) (u := 9) row29K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 2) (u := 9) row29K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 3) (u := 9) row29K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 4) (u := 9) row29K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 5) (u := 9) row29K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 6) (u := 9) row29K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 7) (u := 9) row29K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 8) (u := 9) row29K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 9) (u := 9) row29K9 ?_
  intro i h₁ h₂
  omega
#print axioms support29

end Erdos151.Cap20.Replay
