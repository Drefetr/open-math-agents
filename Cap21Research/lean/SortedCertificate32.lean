import SortedQuotes
import SortedRate192
import SortedRate193
import SortedRate194
import SortedRate195
import SortedRate196
import SortedRate197

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid399 : quote399.valid := by
  refine Or.inl ⟨caps396,terms396,stamp396,checked396,ready396,signed396,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp396 (decide (terms396.reserve ≠ 0))) (by decide +kernel)

theorem valid400 : quote400.valid := by
  refine Or.inl ⟨caps397,terms397,stamp397,checked397,ready397,signed397,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp397 (decide (terms397.reserve ≠ 0))) (by decide +kernel)

theorem valid401 : quote401.valid := by
  refine Or.inl ⟨caps398,terms398,stamp398,checked398,ready398,signed398,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp398 (decide (terms398.reserve ≠ 0))) (by decide +kernel)

theorem valid402 : quote402.valid := by
  refine Or.inl ⟨caps399,terms399,stamp399,checked399,ready399,signed399,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp399 (decide (terms399.reserve ≠ 0))) (by decide +kernel)

theorem valid403 : quote403.valid := by
  refine Or.inl ⟨caps400,terms400,stamp400,checked400,ready400,signed400,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp400 (decide (terms400.reserve ≠ 0))) (by decide +kernel)

theorem valid404 : quote404.valid := by
  refine Or.inl ⟨caps401,terms401,stamp401,checked401,ready401,signed401,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp401 (decide (terms401.reserve ≠ 0))) (by decide +kernel)

theorem valid405 : quote405.valid := by
  refine Or.inl ⟨caps402,terms402,stamp402,checked402,ready402,signed402,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp402 (decide (terms402.reserve ≠ 0))) (by decide +kernel)

theorem valid406 : quote406.valid := by
  refine Or.inl ⟨caps403,terms403,stamp403,checked403,ready403,signed403,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp403 (decide (terms403.reserve ≠ 0))) (by decide +kernel)

theorem valid407 : quote407.valid := by
  refine Or.inl ⟨caps404,terms404,stamp404,checked404,ready404,signed404,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp404 (decide (terms404.reserve ≠ 0))) (by decide +kernel)

theorem valid408 : quote408.valid := by
  refine Or.inl ⟨caps405,terms405,stamp405,checked405,ready405,signed405,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp405 (decide (terms405.reserve ≠ 0))) (by decide +kernel)

theorem valid409 : quote409.valid := by
  refine Or.inl ⟨caps406,terms406,stamp406,checked406,ready406,signed406,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp406 (decide (terms406.reserve ≠ 0))) (by decide +kernel)

theorem valid410 : quote410.valid := by
  refine Or.inl ⟨caps407,terms407,stamp407,checked407,ready407,signed407,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp407 (decide (terms407.reserve ≠ 0))) (by decide +kernel)

#print axioms valid410
end Erdos151.Cap21.Limit.Sorted
