import SortedQuotes
import SortedRate090
import SortedRate091
import SortedRate092
import SortedRate093
import SortedRate094
import SortedRate095

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid195 : quote195.valid := by
  refine Or.inl ⟨caps192,terms192,stamp192,checked192,ready192,signed192,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp192 (decide (terms192.reserve ≠ 0))) (by decide +kernel)

theorem valid196 : quote196.valid := by
  refine Or.inl ⟨caps193,terms193,stamp193,checked193,ready193,signed193,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp193 (decide (terms193.reserve ≠ 0))) (by decide +kernel)

theorem valid197 : quote197.valid := by
  refine Or.inl ⟨caps194,terms194,stamp194,checked194,ready194,signed194,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp194 (decide (terms194.reserve ≠ 0))) (by decide +kernel)

theorem valid198 : quote198.valid := by
  refine Or.inl ⟨caps195,terms195,stamp195,checked195,ready195,signed195,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp195 (decide (terms195.reserve ≠ 0))) (by decide +kernel)

theorem valid199 : quote199.valid := by
  refine Or.inl ⟨caps196,terms196,stamp196,checked196,ready196,signed196,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp196 (decide (terms196.reserve ≠ 0))) (by decide +kernel)

theorem valid200 : quote200.valid := by
  refine Or.inl ⟨caps197,terms197,stamp197,checked197,ready197,signed197,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp197 (decide (terms197.reserve ≠ 0))) (by decide +kernel)

theorem valid201 : quote201.valid := by
  refine Or.inl ⟨caps198,terms198,stamp198,checked198,ready198,signed198,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp198 (decide (terms198.reserve ≠ 0))) (by decide +kernel)

theorem valid202 : quote202.valid := by
  refine Or.inl ⟨caps199,terms199,stamp199,checked199,ready199,signed199,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp199 (decide (terms199.reserve ≠ 0))) (by decide +kernel)

theorem valid203 : quote203.valid := by
  refine Or.inl ⟨caps200,terms200,stamp200,checked200,ready200,signed200,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp200 (decide (terms200.reserve ≠ 0))) (by decide +kernel)

theorem valid204 : quote204.valid := by
  refine Or.inl ⟨caps201,terms201,stamp201,checked201,ready201,signed201,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp201 (decide (terms201.reserve ≠ 0))) (by decide +kernel)

theorem valid205 : quote205.valid := by
  refine Or.inl ⟨caps202,terms202,stamp202,checked202,ready202,signed202,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp202 (decide (terms202.reserve ≠ 0))) (by decide +kernel)

theorem valid206 : quote206.valid := by
  refine Or.inl ⟨caps203,terms203,stamp203,checked203,ready203,signed203,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp203 (decide (terms203.reserve ≠ 0))) (by decide +kernel)

#print axioms valid206
end Erdos151.Cap21.Limit.Sorted
