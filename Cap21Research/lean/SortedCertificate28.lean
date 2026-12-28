import SortedQuotes
import SortedRate168
import SortedRate169
import SortedRate170
import SortedRate171
import SortedRate172
import SortedRate173

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid351 : quote351.valid := by
  refine Or.inl ⟨caps348,terms348,stamp348,checked348,ready348,signed348,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp348 (decide (terms348.reserve ≠ 0))) (by decide +kernel)

theorem valid352 : quote352.valid := by
  refine Or.inl ⟨caps349,terms349,stamp349,checked349,ready349,signed349,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp349 (decide (terms349.reserve ≠ 0))) (by decide +kernel)

theorem valid353 : quote353.valid := by
  refine Or.inl ⟨caps350,terms350,stamp350,checked350,ready350,signed350,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp350 (decide (terms350.reserve ≠ 0))) (by decide +kernel)

theorem valid354 : quote354.valid := by
  refine Or.inl ⟨caps351,terms351,stamp351,checked351,ready351,signed351,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp351 (decide (terms351.reserve ≠ 0))) (by decide +kernel)

theorem valid355 : quote355.valid := by
  refine Or.inl ⟨caps352,terms352,stamp352,checked352,ready352,signed352,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp352 (decide (terms352.reserve ≠ 0))) (by decide +kernel)

theorem valid356 : quote356.valid := by
  refine Or.inl ⟨caps353,terms353,stamp353,checked353,ready353,signed353,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp353 (decide (terms353.reserve ≠ 0))) (by decide +kernel)

theorem valid357 : quote357.valid := by
  refine Or.inl ⟨caps354,terms354,stamp354,checked354,ready354,signed354,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp354 (decide (terms354.reserve ≠ 0))) (by decide +kernel)

theorem valid358 : quote358.valid := by
  refine Or.inl ⟨caps355,terms355,stamp355,checked355,ready355,signed355,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp355 (decide (terms355.reserve ≠ 0))) (by decide +kernel)

theorem valid359 : quote359.valid := by
  refine Or.inl ⟨caps356,terms356,stamp356,checked356,ready356,signed356,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp356 (decide (terms356.reserve ≠ 0))) (by decide +kernel)

theorem valid360 : quote360.valid := by
  refine Or.inl ⟨caps357,terms357,stamp357,checked357,ready357,signed357,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp357 (decide (terms357.reserve ≠ 0))) (by decide +kernel)

theorem valid361 : quote361.valid := by
  refine Or.inl ⟨caps358,terms358,stamp358,checked358,ready358,signed358,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp358 (decide (terms358.reserve ≠ 0))) (by decide +kernel)

theorem valid362 : quote362.valid := by
  refine Or.inl ⟨caps359,terms359,stamp359,checked359,ready359,signed359,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp359 (decide (terms359.reserve ≠ 0))) (by decide +kernel)

#print axioms valid362
end Erdos151.Cap21.Limit.Sorted
