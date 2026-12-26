import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row27K0 : ValidSelect select → GoodRow 27 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5cb70e1c102040810 27 0 (by decide) (by decide) (by decide +kernel)
private theorem row27K1 : ValidSelect select → GoodRow 27 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3d2e5b870e1c3870e1c38 27 1 (by decide) (by decide) (by decide +kernel)
private theorem row27K2 : ValidSelect select → GoodRow 27 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 27 2 (by decide) (by decide) (by decide +kernel)
private theorem row27K3 : ValidSelect select → GoodRow 27 3 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e3c78f1e4ce1c3870e1c3870e1c38 27 3 (by decide) (by decide) (by decide +kernel)
private theorem row27K4 : ValidSelect select → GoodRow 27 4 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 27 4 (by decide) (by decide) (by decide +kernel)
private theorem row27K5 : ValidSelect select → GoodRow 27 5 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 27 5 (by decide) (by decide) (by decide +kernel)
private theorem row27K6 : ValidSelect select → GoodRow 27 6 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d3870e1c3870e1c3870e1c38 27 6 (by decide) (by decide) (by decide +kernel)
private theorem row27K7 : ValidSelect select → GoodRow 27 7 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a70e1c3870e1c3870e1c38 27 7 (by decide) (by decide) (by decide +kernel)
theorem support27 : ∀ k, 0 ≤ k → k ≤ 7 → ValidSelect select → GoodRow 27 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 0) (u := 7) row27K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 1) (u := 7) row27K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 2) (u := 7) row27K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 3) (u := 7) row27K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 4) (u := 7) row27K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 5) (u := 7) row27K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 6) (u := 7) row27K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 7) (u := 7) row27K7 ?_
  intro i h₁ h₂
  omega
#print axioms support27

end Erdos151.Cap20.Replay
