import SortedQuotes
import SortedRate228
import SortedRate229
import SortedRate230
import SortedRate231
import SortedRate232
import SortedRate233

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid471 : quote471.valid := by
  refine Or.inl ⟨caps468,terms468,stamp468,checked468,ready468,signed468,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp468 (decide (terms468.reserve ≠ 0))) (by decide +kernel)

theorem valid472 : quote472.valid := by
  refine Or.inl ⟨caps469,terms469,stamp469,checked469,ready469,signed469,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp469 (decide (terms469.reserve ≠ 0))) (by decide +kernel)

theorem valid473 : quote473.valid := by
  refine Or.inl ⟨caps470,terms470,stamp470,checked470,ready470,signed470,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp470 (decide (terms470.reserve ≠ 0))) (by decide +kernel)

theorem valid474 : quote474.valid := by
  refine Or.inl ⟨caps471,terms471,stamp471,checked471,ready471,signed471,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp471 (decide (terms471.reserve ≠ 0))) (by decide +kernel)

theorem valid475 : quote475.valid := by
  refine Or.inl ⟨caps472,terms472,stamp472,checked472,ready472,signed472,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp472 (decide (terms472.reserve ≠ 0))) (by decide +kernel)

theorem valid476 : quote476.valid := by
  refine Or.inl ⟨caps473,terms473,stamp473,checked473,ready473,signed473,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp473 (decide (terms473.reserve ≠ 0))) (by decide +kernel)

theorem valid477 : quote477.valid := by
  refine Or.inl ⟨caps474,terms474,stamp474,checked474,ready474,signed474,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp474 (decide (terms474.reserve ≠ 0))) (by decide +kernel)

theorem valid478 : quote478.valid := by
  refine Or.inl ⟨caps475,terms475,stamp475,checked475,ready475,signed475,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp475 (decide (terms475.reserve ≠ 0))) (by decide +kernel)

theorem valid479 : quote479.valid := by
  refine Or.inl ⟨caps476,terms476,stamp476,checked476,ready476,signed476,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp476 (decide (terms476.reserve ≠ 0))) (by decide +kernel)

theorem valid480 : quote480.valid := by
  refine Or.inl ⟨caps477,terms477,stamp477,checked477,ready477,signed477,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp477 (decide (terms477.reserve ≠ 0))) (by decide +kernel)

theorem valid481 : quote481.valid := by
  refine Or.inl ⟨caps478,terms478,stamp478,checked478,ready478,signed478,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp478 (decide (terms478.reserve ≠ 0))) (by decide +kernel)

theorem valid482 : quote482.valid := by
  refine Or.inl ⟨caps479,terms479,stamp479,checked479,ready479,signed479,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp479 (decide (terms479.reserve ≠ 0))) (by decide +kernel)

#print axioms valid482
end Erdos151.Cap21.Limit.Sorted
