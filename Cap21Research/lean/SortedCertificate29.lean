import SortedQuotes
import SortedRate174
import SortedRate175
import SortedRate176
import SortedRate177
import SortedRate178
import SortedRate179

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid363 : quote363.valid := by
  refine Or.inl ⟨caps360,terms360,stamp360,checked360,ready360,signed360,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp360 (decide (terms360.reserve ≠ 0))) (by decide +kernel)

theorem valid364 : quote364.valid := by
  refine Or.inl ⟨caps361,terms361,stamp361,checked361,ready361,signed361,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp361 (decide (terms361.reserve ≠ 0))) (by decide +kernel)

theorem valid365 : quote365.valid := by
  refine Or.inl ⟨caps362,terms362,stamp362,checked362,ready362,signed362,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp362 (decide (terms362.reserve ≠ 0))) (by decide +kernel)

theorem valid366 : quote366.valid := by
  refine Or.inl ⟨caps363,terms363,stamp363,checked363,ready363,signed363,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp363 (decide (terms363.reserve ≠ 0))) (by decide +kernel)

theorem valid367 : quote367.valid := by
  refine Or.inl ⟨caps364,terms364,stamp364,checked364,ready364,signed364,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp364 (decide (terms364.reserve ≠ 0))) (by decide +kernel)

theorem valid368 : quote368.valid := by
  refine Or.inl ⟨caps365,terms365,stamp365,checked365,ready365,signed365,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp365 (decide (terms365.reserve ≠ 0))) (by decide +kernel)

theorem valid369 : quote369.valid := by
  refine Or.inl ⟨caps366,terms366,stamp366,checked366,ready366,signed366,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp366 (decide (terms366.reserve ≠ 0))) (by decide +kernel)

theorem valid370 : quote370.valid := by
  refine Or.inl ⟨caps367,terms367,stamp367,checked367,ready367,signed367,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp367 (decide (terms367.reserve ≠ 0))) (by decide +kernel)

theorem valid371 : quote371.valid := by
  refine Or.inl ⟨caps368,terms368,stamp368,checked368,ready368,signed368,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp368 (decide (terms368.reserve ≠ 0))) (by decide +kernel)

theorem valid372 : quote372.valid := by
  refine Or.inl ⟨caps369,terms369,stamp369,checked369,ready369,signed369,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp369 (decide (terms369.reserve ≠ 0))) (by decide +kernel)

theorem valid373 : quote373.valid := by
  refine Or.inl ⟨caps370,terms370,stamp370,checked370,ready370,signed370,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp370 (decide (terms370.reserve ≠ 0))) (by decide +kernel)

theorem valid374 : quote374.valid := by
  refine Or.inl ⟨caps371,terms371,stamp371,checked371,ready371,signed371,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp371 (decide (terms371.reserve ≠ 0))) (by decide +kernel)

#print axioms valid374
end Erdos151.Cap21.Limit.Sorted
