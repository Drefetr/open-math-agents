import SortedQuotes
import SortedRate108
import SortedRate109
import SortedRate110
import SortedRate111
import SortedRate112
import SortedRate113

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid231 : quote231.valid := by
  refine Or.inl ⟨caps228,terms228,stamp228,checked228,ready228,signed228,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp228 (decide (terms228.reserve ≠ 0))) (by decide +kernel)

theorem valid232 : quote232.valid := by
  refine Or.inl ⟨caps229,terms229,stamp229,checked229,ready229,signed229,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp229 (decide (terms229.reserve ≠ 0))) (by decide +kernel)

theorem valid233 : quote233.valid := by
  refine Or.inl ⟨caps230,terms230,stamp230,checked230,ready230,signed230,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp230 (decide (terms230.reserve ≠ 0))) (by decide +kernel)

theorem valid234 : quote234.valid := by
  refine Or.inl ⟨caps231,terms231,stamp231,checked231,ready231,signed231,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp231 (decide (terms231.reserve ≠ 0))) (by decide +kernel)

theorem valid235 : quote235.valid := by
  refine Or.inl ⟨caps232,terms232,stamp232,checked232,ready232,signed232,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp232 (decide (terms232.reserve ≠ 0))) (by decide +kernel)

theorem valid236 : quote236.valid := by
  refine Or.inl ⟨caps233,terms233,stamp233,checked233,ready233,signed233,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp233 (decide (terms233.reserve ≠ 0))) (by decide +kernel)

theorem valid237 : quote237.valid := by
  refine Or.inl ⟨caps234,terms234,stamp234,checked234,ready234,signed234,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp234 (decide (terms234.reserve ≠ 0))) (by decide +kernel)

theorem valid238 : quote238.valid := by
  refine Or.inl ⟨caps235,terms235,stamp235,checked235,ready235,signed235,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp235 (decide (terms235.reserve ≠ 0))) (by decide +kernel)

theorem valid239 : quote239.valid := by
  refine Or.inl ⟨caps236,terms236,stamp236,checked236,ready236,signed236,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp236 (decide (terms236.reserve ≠ 0))) (by decide +kernel)

theorem valid240 : quote240.valid := by
  refine Or.inl ⟨caps237,terms237,stamp237,checked237,ready237,signed237,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp237 (decide (terms237.reserve ≠ 0))) (by decide +kernel)

theorem valid241 : quote241.valid := by
  refine Or.inl ⟨caps238,terms238,stamp238,checked238,ready238,signed238,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp238 (decide (terms238.reserve ≠ 0))) (by decide +kernel)

theorem valid242 : quote242.valid := by
  refine Or.inl ⟨caps239,terms239,stamp239,checked239,ready239,signed239,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp239 (decide (terms239.reserve ≠ 0))) (by decide +kernel)

#print axioms valid242
end Erdos151.Cap21.Limit.Sorted
