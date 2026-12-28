import SortedQuotes
import SortedRate222
import SortedRate223
import SortedRate224
import SortedRate225
import SortedRate226
import SortedRate227

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid459 : quote459.valid := by
  refine Or.inl ⟨caps456,terms456,stamp456,checked456,ready456,signed456,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp456 (decide (terms456.reserve ≠ 0))) (by decide +kernel)

theorem valid460 : quote460.valid := by
  refine Or.inl ⟨caps457,terms457,stamp457,checked457,ready457,signed457,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp457 (decide (terms457.reserve ≠ 0))) (by decide +kernel)

theorem valid461 : quote461.valid := by
  refine Or.inl ⟨caps458,terms458,stamp458,checked458,ready458,signed458,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp458 (decide (terms458.reserve ≠ 0))) (by decide +kernel)

theorem valid462 : quote462.valid := by
  refine Or.inl ⟨caps459,terms459,stamp459,checked459,ready459,signed459,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp459 (decide (terms459.reserve ≠ 0))) (by decide +kernel)

theorem valid463 : quote463.valid := by
  refine Or.inl ⟨caps460,terms460,stamp460,checked460,ready460,signed460,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp460 (decide (terms460.reserve ≠ 0))) (by decide +kernel)

theorem valid464 : quote464.valid := by
  refine Or.inl ⟨caps461,terms461,stamp461,checked461,ready461,signed461,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp461 (decide (terms461.reserve ≠ 0))) (by decide +kernel)

theorem valid465 : quote465.valid := by
  refine Or.inl ⟨caps462,terms462,stamp462,checked462,ready462,signed462,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp462 (decide (terms462.reserve ≠ 0))) (by decide +kernel)

theorem valid466 : quote466.valid := by
  refine Or.inl ⟨caps463,terms463,stamp463,checked463,ready463,signed463,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp463 (decide (terms463.reserve ≠ 0))) (by decide +kernel)

theorem valid467 : quote467.valid := by
  refine Or.inl ⟨caps464,terms464,stamp464,checked464,ready464,signed464,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp464 (decide (terms464.reserve ≠ 0))) (by decide +kernel)

theorem valid468 : quote468.valid := by
  refine Or.inl ⟨caps465,terms465,stamp465,checked465,ready465,signed465,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp465 (decide (terms465.reserve ≠ 0))) (by decide +kernel)

theorem valid469 : quote469.valid := by
  refine Or.inl ⟨caps466,terms466,stamp466,checked466,ready466,signed466,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp466 (decide (terms466.reserve ≠ 0))) (by decide +kernel)

theorem valid470 : quote470.valid := by
  refine Or.inl ⟨caps467,terms467,stamp467,checked467,ready467,signed467,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp467 (decide (terms467.reserve ≠ 0))) (by decide +kernel)

#print axioms valid470
end Erdos151.Cap21.Limit.Sorted
