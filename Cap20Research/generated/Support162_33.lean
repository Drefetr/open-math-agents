import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row33K0 : ValidSelect select → GoodRow 33 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d3a 33 0 (by decide) (by decide) (by decide +kernel)
private theorem row33K1 : ValidSelect select → GoodRow 33 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d3a 33 1 (by decide) (by decide) (by decide +kernel)
private theorem row33K2 : ValidSelect select → GoodRow 33 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d2a 33 2 (by decide) (by decide) (by decide +kernel)
private theorem row33K3 : ValidSelect select → GoodRow 33 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba204082a 33 3 (by decide) (by decide) (by decide +kernel)
private theorem row33K4 : ValidSelect select → GoodRow 33 4 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5902040810 33 4 (by decide) (by decide) (by decide +kernel)
private theorem row33K5 : ValidSelect select → GoodRow 33 5 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb96e1c102040810 33 5 (by decide) (by decide) (by decide +kernel)
private theorem row33K6 : ValidSelect select → GoodRow 33 6 :=
  row_of_check select 0xa142850a1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5cb70e1c382040838 33 6 (by decide) (by decide) (by decide +kernel)
private theorem row33K7 : ValidSelect select → GoodRow 33 7 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264d2e5b870e1c3870e1c38 33 7 (by decide) (by decide) (by decide +kernel)
private theorem row33K8 : ValidSelect select → GoodRow 33 8 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264c9933870e1c3870e1c38 33 8 (by decide) (by decide) (by decide +kernel)
private theorem row33K9 : ValidSelect select → GoodRow 33 9 :=
  row_of_check select 0xa142850a142850a1e3c78f1e3c78f1e3c793264c9933870e1c3870e1c38 33 9 (by decide) (by decide) (by decide +kernel)
private theorem row33K10 : ValidSelect select → GoodRow 33 10 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d1a4ce1c3870e1c3870e1c38 33 10 (by decide) (by decide) (by decide +kernel)
private theorem row33K11 : ValidSelect select → GoodRow 33 11 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3c68d1a4ce1c3870e1c3870e1c38 33 11 (by decide) (by decide) (by decide +kernel)
private theorem row33K12 : ValidSelect select → GoodRow 33 12 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a34e1c3870e1c3870e07b8 33 12 (by decide) (by decide) (by decide +kernel)
private theorem row33K13 : ValidSelect select → GoodRow 33 13 :=
  row_of_check select 0xa142850a142850a142850f1e3c78f1e3468d1a34e1c3870e1c3870e078f 33 13 (by decide) (by decide) (by decide +kernel)
theorem support33 : ∀ k, 0 ≤ k → k ≤ 13 → ValidSelect select → GoodRow 33 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 0) (u := 13) row33K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 1) (u := 13) row33K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 2) (u := 13) row33K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 3) (u := 13) row33K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 4) (u := 13) row33K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 5) (u := 13) row33K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 6) (u := 13) row33K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 7) (u := 13) row33K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 8) (u := 13) row33K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 9) (u := 13) row33K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 10) (u := 13) row33K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 11) (u := 13) row33K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 12) (u := 13) row33K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 13) (u := 13) row33K13 ?_
  intro i h₁ h₂
  omega
#print axioms support33

end Erdos151.Cap20.Replay
