import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row28K0 : ValidSelect select → GoodRow 28 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5cb972e5902040810 28 0 (by decide) (by decide) (by decide +kernel)
private theorem row28K1 : ValidSelect select → GoodRow 28 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5cb70e1c102040838 28 1 (by decide) (by decide) (by decide +kernel)
private theorem row28K2 : ValidSelect select → GoodRow 28 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 28 2 (by decide) (by decide) (by decide +kernel)
private theorem row28K3 : ValidSelect select → GoodRow 28 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 28 3 (by decide) (by decide) (by decide +kernel)
private theorem row28K4 : ValidSelect select → GoodRow 28 4 :=
  row_of_check select 0xa142850a1e3c78f1e3c78f1e3c78f1e3c78f1e4ce1c3870e1c3870e1c38 28 4 (by decide) (by decide) (by decide +kernel)
private theorem row28K5 : ValidSelect select → GoodRow 28 5 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 28 5 (by decide) (by decide) (by decide +kernel)
private theorem row28K6 : ValidSelect select → GoodRow 28 6 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c78d264ce1c3870e1c3870e1c38 28 6 (by decide) (by decide) (by decide +kernel)
private theorem row28K7 : ValidSelect select → GoodRow 28 7 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c68d1a70e1c3870e1c3870e1c38 28 7 (by decide) (by decide) (by decide +kernel)
private theorem row28K8 : ValidSelect select → GoodRow 28 8 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a34e1c3870e1c3870e1c38 28 8 (by decide) (by decide) (by decide +kernel)
theorem support28 : ∀ k, 0 ≤ k → k ≤ 8 → ValidSelect select → GoodRow 28 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 0) (u := 8) row28K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 1) (u := 8) row28K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 2) (u := 8) row28K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 3) (u := 8) row28K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 4) (u := 8) row28K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 5) (u := 8) row28K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 6) (u := 8) row28K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 7) (u := 8) row28K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 8) (u := 8) row28K8 ?_
  intro i h₁ h₂
  omega
#print axioms support28

end Erdos151.Cap20.Replay
