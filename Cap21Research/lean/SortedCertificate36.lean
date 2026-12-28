import SortedQuotes
import SortedRate216
import SortedRate217
import SortedRate218
import SortedRate219
import SortedRate220
import SortedRate221

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid447 : quote447.valid := by
  refine Or.inl ⟨caps444,terms444,stamp444,checked444,ready444,signed444,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp444 (decide (terms444.reserve ≠ 0))) (by decide +kernel)

theorem valid448 : quote448.valid := by
  refine Or.inl ⟨caps445,terms445,stamp445,checked445,ready445,signed445,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp445 (decide (terms445.reserve ≠ 0))) (by decide +kernel)

theorem valid449 : quote449.valid := by
  refine Or.inl ⟨caps446,terms446,stamp446,checked446,ready446,signed446,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp446 (decide (terms446.reserve ≠ 0))) (by decide +kernel)

theorem valid450 : quote450.valid := by
  refine Or.inl ⟨caps447,terms447,stamp447,checked447,ready447,signed447,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp447 (decide (terms447.reserve ≠ 0))) (by decide +kernel)

theorem valid451 : quote451.valid := by
  refine Or.inl ⟨caps448,terms448,stamp448,checked448,ready448,signed448,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp448 (decide (terms448.reserve ≠ 0))) (by decide +kernel)

theorem valid452 : quote452.valid := by
  refine Or.inl ⟨caps449,terms449,stamp449,checked449,ready449,signed449,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp449 (decide (terms449.reserve ≠ 0))) (by decide +kernel)

theorem valid453 : quote453.valid := by
  refine Or.inl ⟨caps450,terms450,stamp450,checked450,ready450,signed450,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp450 (decide (terms450.reserve ≠ 0))) (by decide +kernel)

theorem valid454 : quote454.valid := by
  refine Or.inl ⟨caps451,terms451,stamp451,checked451,ready451,signed451,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp451 (decide (terms451.reserve ≠ 0))) (by decide +kernel)

theorem valid455 : quote455.valid := by
  refine Or.inl ⟨caps452,terms452,stamp452,checked452,ready452,signed452,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp452 (decide (terms452.reserve ≠ 0))) (by decide +kernel)

theorem valid456 : quote456.valid := by
  refine Or.inl ⟨caps453,terms453,stamp453,checked453,ready453,signed453,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp453 (decide (terms453.reserve ≠ 0))) (by decide +kernel)

theorem valid457 : quote457.valid := by
  refine Or.inl ⟨caps454,terms454,stamp454,checked454,ready454,signed454,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp454 (decide (terms454.reserve ≠ 0))) (by decide +kernel)

theorem valid458 : quote458.valid := by
  refine Or.inl ⟨caps455,terms455,stamp455,checked455,ready455,signed455,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp455 (decide (terms455.reserve ≠ 0))) (by decide +kernel)

#print axioms valid458
end Erdos151.Cap21.Limit.Sorted
