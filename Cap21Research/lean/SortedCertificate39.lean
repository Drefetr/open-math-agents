import SortedQuotes
import SortedRate234
import SortedRate235

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid483 : quote483.valid := by
  refine Or.inl ⟨caps480,terms480,stamp480,checked480,ready480,signed480,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp480 (decide (terms480.reserve ≠ 0))) (by decide +kernel)

theorem valid484 : quote484.valid := by
  refine Or.inl ⟨caps481,terms481,stamp481,checked481,ready481,signed481,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp481 (decide (terms481.reserve ≠ 0))) (by decide +kernel)

theorem valid485 : quote485.valid := by
  refine Or.inl ⟨caps482,terms482,stamp482,checked482,ready482,signed482,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp482 (decide (terms482.reserve ≠ 0))) (by decide +kernel)

#print axioms valid485
end Erdos151.Cap21.Limit.Sorted
