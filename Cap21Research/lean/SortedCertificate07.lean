import SortedQuotes
import SortedRate042
import SortedRate043
import SortedRate044
import SortedRate045
import SortedRate046
import SortedRate047

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid99 : quote99.valid := by
  refine Or.inl ⟨caps96,terms96,stamp96,checked96,ready96,signed96,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp96 (decide (terms96.reserve ≠ 0))) (by decide +kernel)

theorem valid100 : quote100.valid := by
  refine Or.inl ⟨caps97,terms97,stamp97,checked97,ready97,signed97,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp97 (decide (terms97.reserve ≠ 0))) (by decide +kernel)

theorem valid101 : quote101.valid := by
  refine Or.inl ⟨caps98,terms98,stamp98,checked98,ready98,signed98,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp98 (decide (terms98.reserve ≠ 0))) (by decide +kernel)

theorem valid102 : quote102.valid := by
  refine Or.inl ⟨caps99,terms99,stamp99,checked99,ready99,signed99,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp99 (decide (terms99.reserve ≠ 0))) (by decide +kernel)

theorem valid103 : quote103.valid := by
  refine Or.inl ⟨caps100,terms100,stamp100,checked100,ready100,signed100,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp100 (decide (terms100.reserve ≠ 0))) (by decide +kernel)

theorem valid104 : quote104.valid := by
  refine Or.inl ⟨caps101,terms101,stamp101,checked101,ready101,signed101,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp101 (decide (terms101.reserve ≠ 0))) (by decide +kernel)

theorem valid105 : quote105.valid := by
  refine Or.inl ⟨caps102,terms102,stamp102,checked102,ready102,signed102,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp102 (decide (terms102.reserve ≠ 0))) (by decide +kernel)

theorem valid106 : quote106.valid := by
  refine Or.inl ⟨caps103,terms103,stamp103,checked103,ready103,signed103,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp103 (decide (terms103.reserve ≠ 0))) (by decide +kernel)

theorem valid107 : quote107.valid := by
  refine Or.inl ⟨caps104,terms104,stamp104,checked104,ready104,signed104,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp104 (decide (terms104.reserve ≠ 0))) (by decide +kernel)

theorem valid108 : quote108.valid := by
  refine Or.inl ⟨caps105,terms105,stamp105,checked105,ready105,signed105,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp105 (decide (terms105.reserve ≠ 0))) (by decide +kernel)

theorem valid109 : quote109.valid := by
  refine Or.inl ⟨caps106,terms106,stamp106,checked106,ready106,signed106,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp106 (decide (terms106.reserve ≠ 0))) (by decide +kernel)

theorem valid110 : quote110.valid := by
  refine Or.inl ⟨caps107,terms107,stamp107,checked107,ready107,signed107,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp107 (decide (terms107.reserve ≠ 0))) (by decide +kernel)

#print axioms valid110
end Erdos151.Cap21.Limit.Sorted
