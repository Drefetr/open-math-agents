import SortedQuotes
import SortedRate126
import SortedRate127
import SortedRate128
import SortedRate129
import SortedRate130
import SortedRate131

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid267 : quote267.valid := by
  refine Or.inl ⟨caps264,terms264,stamp264,checked264,ready264,signed264,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp264 (decide (terms264.reserve ≠ 0))) (by decide +kernel)

theorem valid268 : quote268.valid := by
  refine Or.inl ⟨caps265,terms265,stamp265,checked265,ready265,signed265,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp265 (decide (terms265.reserve ≠ 0))) (by decide +kernel)

theorem valid269 : quote269.valid := by
  refine Or.inl ⟨caps266,terms266,stamp266,checked266,ready266,signed266,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp266 (decide (terms266.reserve ≠ 0))) (by decide +kernel)

theorem valid270 : quote270.valid := by
  refine Or.inl ⟨caps267,terms267,stamp267,checked267,ready267,signed267,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp267 (decide (terms267.reserve ≠ 0))) (by decide +kernel)

theorem valid271 : quote271.valid := by
  refine Or.inl ⟨caps268,terms268,stamp268,checked268,ready268,signed268,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp268 (decide (terms268.reserve ≠ 0))) (by decide +kernel)

theorem valid272 : quote272.valid := by
  refine Or.inl ⟨caps269,terms269,stamp269,checked269,ready269,signed269,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp269 (decide (terms269.reserve ≠ 0))) (by decide +kernel)

theorem valid273 : quote273.valid := by
  refine Or.inl ⟨caps270,terms270,stamp270,checked270,ready270,signed270,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp270 (decide (terms270.reserve ≠ 0))) (by decide +kernel)

theorem valid274 : quote274.valid := by
  refine Or.inl ⟨caps271,terms271,stamp271,checked271,ready271,signed271,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp271 (decide (terms271.reserve ≠ 0))) (by decide +kernel)

theorem valid275 : quote275.valid := by
  refine Or.inl ⟨caps272,terms272,stamp272,checked272,ready272,signed272,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp272 (decide (terms272.reserve ≠ 0))) (by decide +kernel)

theorem valid276 : quote276.valid := by
  refine Or.inl ⟨caps273,terms273,stamp273,checked273,ready273,signed273,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp273 (decide (terms273.reserve ≠ 0))) (by decide +kernel)

theorem valid277 : quote277.valid := by
  refine Or.inl ⟨caps274,terms274,stamp274,checked274,ready274,signed274,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp274 (decide (terms274.reserve ≠ 0))) (by decide +kernel)

theorem valid278 : quote278.valid := by
  refine Or.inl ⟨caps275,terms275,stamp275,checked275,ready275,signed275,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp275 (decide (terms275.reserve ≠ 0))) (by decide +kernel)

#print axioms valid278
end Erdos151.Cap21.Limit.Sorted
