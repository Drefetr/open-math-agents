import SortedQuotes
import SortedRate210
import SortedRate211
import SortedRate212
import SortedRate213
import SortedRate214
import SortedRate215

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid435 : quote435.valid := by
  refine Or.inl ⟨caps432,terms432,stamp432,checked432,ready432,signed432,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp432 (decide (terms432.reserve ≠ 0))) (by decide +kernel)

theorem valid436 : quote436.valid := by
  refine Or.inl ⟨caps433,terms433,stamp433,checked433,ready433,signed433,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp433 (decide (terms433.reserve ≠ 0))) (by decide +kernel)

theorem valid437 : quote437.valid := by
  refine Or.inl ⟨caps434,terms434,stamp434,checked434,ready434,signed434,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp434 (decide (terms434.reserve ≠ 0))) (by decide +kernel)

theorem valid438 : quote438.valid := by
  refine Or.inl ⟨caps435,terms435,stamp435,checked435,ready435,signed435,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp435 (decide (terms435.reserve ≠ 0))) (by decide +kernel)

theorem valid439 : quote439.valid := by
  refine Or.inl ⟨caps436,terms436,stamp436,checked436,ready436,signed436,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp436 (decide (terms436.reserve ≠ 0))) (by decide +kernel)

theorem valid440 : quote440.valid := by
  refine Or.inl ⟨caps437,terms437,stamp437,checked437,ready437,signed437,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp437 (decide (terms437.reserve ≠ 0))) (by decide +kernel)

theorem valid441 : quote441.valid := by
  refine Or.inl ⟨caps438,terms438,stamp438,checked438,ready438,signed438,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp438 (decide (terms438.reserve ≠ 0))) (by decide +kernel)

theorem valid442 : quote442.valid := by
  refine Or.inl ⟨caps439,terms439,stamp439,checked439,ready439,signed439,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp439 (decide (terms439.reserve ≠ 0))) (by decide +kernel)

theorem valid443 : quote443.valid := by
  refine Or.inl ⟨caps440,terms440,stamp440,checked440,ready440,signed440,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp440 (decide (terms440.reserve ≠ 0))) (by decide +kernel)

theorem valid444 : quote444.valid := by
  refine Or.inl ⟨caps441,terms441,stamp441,checked441,ready441,signed441,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp441 (decide (terms441.reserve ≠ 0))) (by decide +kernel)

theorem valid445 : quote445.valid := by
  refine Or.inl ⟨caps442,terms442,stamp442,checked442,ready442,signed442,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp442 (decide (terms442.reserve ≠ 0))) (by decide +kernel)

theorem valid446 : quote446.valid := by
  refine Or.inl ⟨caps443,terms443,stamp443,checked443,ready443,signed443,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp443 (decide (terms443.reserve ≠ 0))) (by decide +kernel)

#print axioms valid446
end Erdos151.Cap21.Limit.Sorted
