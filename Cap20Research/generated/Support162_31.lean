import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row31K0 : ValidSelect select → GoodRow 31 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f4b972e5cb972e5ba74e9d3a 31 0 (by decide) (by decide) (by decide +kernel)
private theorem row31K1 : ValidSelect select → GoodRow 31 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e5ba7440810 31 1 (by decide) (by decide) (by decide +kernel)
private theorem row31K2 : ValidSelect select → GoodRow 31 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972e5902040810 31 2 (by decide) (by decide) (by decide +kernel)
private theorem row31K3 : ValidSelect select → GoodRow 31 3 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb972dc102040810 31 3 (by decide) (by decide) (by decide +kernel)
private theorem row31K4 : ValidSelect select → GoodRow 31 4 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e3c78f1e972e5cb70e1c102040838 31 4 (by decide) (by decide) (by decide +kernel)
private theorem row31K5 : ValidSelect select → GoodRow 31 5 :=
  row_of_check select 0xa142850a1e3c78f1e3c78f1e3c78f1e3c78f1e4d2e5b870e1c3870e1c38 31 5 (by decide) (by decide) (by decide +kernel)
private theorem row31K6 : ValidSelect select → GoodRow 31 6 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f264c9933870e1c3870e1c38 31 6 (by decide) (by decide) (by decide +kernel)
private theorem row31K7 : ValidSelect select → GoodRow 31 7 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f264ce1c3870e1c3870e1c38 31 7 (by decide) (by decide) (by decide +kernel)
private theorem row31K8 : ValidSelect select → GoodRow 31 8 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d1a4ce1c3870e1c3870e1c38 31 8 (by decide) (by decide) (by decide +kernel)
private theorem row31K9 : ValidSelect select → GoodRow 31 9 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a4ce1c3870e1c3870e1c38 31 9 (by decide) (by decide) (by decide +kernel)
private theorem row31K10 : ValidSelect select → GoodRow 31 10 :=
  row_of_check select 0xa142850a142850a142878f1e3c78f1e3468d1a34e1c3870e1c3870e1c38 31 10 (by decide) (by decide) (by decide +kernel)
private theorem row31K11 : ValidSelect select → GoodRow 31 11 :=
  row_of_check select 0xa142850a142850a142850f1e3c78f1a3468d1a34e1c3870e1c3870e1c38 31 11 (by decide) (by decide) (by decide +kernel)
theorem support31 : ∀ k, 0 ≤ k → k ≤ 11 → ValidSelect select → GoodRow 31 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 0) (u := 11) row31K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 1) (u := 11) row31K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 2) (u := 11) row31K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 3) (u := 11) row31K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 4) (u := 11) row31K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 5) (u := 11) row31K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 6) (u := 11) row31K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 7) (u := 11) row31K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 8) (u := 11) row31K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 9) (u := 11) row31K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 10) (u := 11) row31K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 11) (u := 11) row31K11 ?_
  intro i h₁ h₂
  omega
#print axioms support31

end Erdos151.Cap20.Replay
