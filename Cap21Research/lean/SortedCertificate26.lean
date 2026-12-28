import SortedQuotes
import SortedRate156
import SortedRate157
import SortedRate158
import SortedRate159
import SortedRate160
import SortedRate161

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid327 : quote327.valid := by
  refine Or.inl ⟨caps324,terms324,stamp324,checked324,ready324,signed324,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp324 (decide (terms324.reserve ≠ 0))) (by decide +kernel)

theorem valid328 : quote328.valid := by
  refine Or.inl ⟨caps325,terms325,stamp325,checked325,ready325,signed325,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp325 (decide (terms325.reserve ≠ 0))) (by decide +kernel)

theorem valid329 : quote329.valid := by
  refine Or.inl ⟨caps326,terms326,stamp326,checked326,ready326,signed326,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp326 (decide (terms326.reserve ≠ 0))) (by decide +kernel)

theorem valid330 : quote330.valid := by
  refine Or.inl ⟨caps327,terms327,stamp327,checked327,ready327,signed327,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp327 (decide (terms327.reserve ≠ 0))) (by decide +kernel)

theorem valid331 : quote331.valid := by
  refine Or.inl ⟨caps328,terms328,stamp328,checked328,ready328,signed328,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp328 (decide (terms328.reserve ≠ 0))) (by decide +kernel)

theorem valid332 : quote332.valid := by
  refine Or.inl ⟨caps329,terms329,stamp329,checked329,ready329,signed329,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp329 (decide (terms329.reserve ≠ 0))) (by decide +kernel)

theorem valid333 : quote333.valid := by
  refine Or.inl ⟨caps330,terms330,stamp330,checked330,ready330,signed330,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp330 (decide (terms330.reserve ≠ 0))) (by decide +kernel)

theorem valid334 : quote334.valid := by
  refine Or.inl ⟨caps331,terms331,stamp331,checked331,ready331,signed331,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp331 (decide (terms331.reserve ≠ 0))) (by decide +kernel)

theorem valid335 : quote335.valid := by
  refine Or.inl ⟨caps332,terms332,stamp332,checked332,ready332,signed332,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp332 (decide (terms332.reserve ≠ 0))) (by decide +kernel)

theorem valid336 : quote336.valid := by
  refine Or.inl ⟨caps333,terms333,stamp333,checked333,ready333,signed333,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp333 (decide (terms333.reserve ≠ 0))) (by decide +kernel)

theorem valid337 : quote337.valid := by
  refine Or.inl ⟨caps334,terms334,stamp334,checked334,ready334,signed334,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp334 (decide (terms334.reserve ≠ 0))) (by decide +kernel)

theorem valid338 : quote338.valid := by
  refine Or.inl ⟨caps335,terms335,stamp335,checked335,ready335,signed335,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp335 (decide (terms335.reserve ≠ 0))) (by decide +kernel)

#print axioms valid338
end Erdos151.Cap21.Limit.Sorted
