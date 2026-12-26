import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row32K0 : ValidSelect select → GoodRow 32 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d3a 32 0 (by decide) (by decide) (by decide +kernel)
private theorem row32K1 : ValidSelect select → GoodRow 32 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d3a 32 1 (by decide) (by decide) (by decide +kernel)
private theorem row32K2 : ValidSelect select → GoodRow 32 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e5ba2040810 32 2 (by decide) (by decide) (by decide +kernel)
private theorem row32K3 : ValidSelect select → GoodRow 32 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e5902040810 32 3 (by decide) (by decide) (by decide +kernel)
private theorem row32K4 : ValidSelect select → GoodRow 32 4 :=
  row_of_check select 0xa1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972dc102040810 32 4 (by decide) (by decide) (by decide +kernel)
private theorem row32K5 : ValidSelect select → GoodRow 32 5 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5cb70e1c382040838 32 5 (by decide) (by decide) (by decide +kernel)
private theorem row32K6 : ValidSelect select → GoodRow 32 6 :=
  row_of_check select 0xa142850a143c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 32 6 (by decide) (by decide) (by decide +kernel)
private theorem row32K7 : ValidSelect select → GoodRow 32 7 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264c9933870e1c3870e1c38 32 7 (by decide) (by decide) (by decide +kernel)
private theorem row32K8 : ValidSelect select → GoodRow 32 8 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c78d264c9933870e1c3870e1c38 32 8 (by decide) (by decide) (by decide +kernel)
private theorem row32K9 : ValidSelect select → GoodRow 32 9 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d1a4ce1c3870e1c3870e1c38 32 9 (by decide) (by decide) (by decide +kernel)
private theorem row32K10 : ValidSelect select → GoodRow 32 10 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a4ce1c3870e1c3870e1c38 32 10 (by decide) (by decide) (by decide +kernel)
private theorem row32K11 : ValidSelect select → GoodRow 32 11 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a34e1c3870e1c3870e1c38 32 11 (by decide) (by decide) (by decide +kernel)
private theorem row32K12 : ValidSelect select → GoodRow 32 12 :=
  row_of_check select 0xa142850a142850a142850f1e3c68d1a3468d1a3469c3870e1c3870e07b8 32 12 (by decide) (by decide) (by decide +kernel)
theorem support32 : ∀ k, 0 ≤ k → k ≤ 12 → ValidSelect select → GoodRow 32 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 0) (u := 12) row32K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 1) (u := 12) row32K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 2) (u := 12) row32K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 3) (u := 12) row32K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 4) (u := 12) row32K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 5) (u := 12) row32K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 6) (u := 12) row32K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 7) (u := 12) row32K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 8) (u := 12) row32K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 9) (u := 12) row32K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 10) (u := 12) row32K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 11) (u := 12) row32K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 12) (u := 12) row32K12 ?_
  intro i h₁ h₂
  omega
#print axioms support32

end Erdos151.Cap20.Replay
