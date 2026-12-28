import SortedQuotes
import SortedRate102
import SortedRate103
import SortedRate104
import SortedRate105
import SortedRate106
import SortedRate107

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid219 : quote219.valid := by
  refine Or.inl ⟨caps216,terms216,stamp216,checked216,ready216,signed216,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp216 (decide (terms216.reserve ≠ 0))) (by decide +kernel)

theorem valid220 : quote220.valid := by
  refine Or.inl ⟨caps217,terms217,stamp217,checked217,ready217,signed217,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp217 (decide (terms217.reserve ≠ 0))) (by decide +kernel)

theorem valid221 : quote221.valid := by
  refine Or.inl ⟨caps218,terms218,stamp218,checked218,ready218,signed218,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp218 (decide (terms218.reserve ≠ 0))) (by decide +kernel)

theorem valid222 : quote222.valid := by
  refine Or.inl ⟨caps219,terms219,stamp219,checked219,ready219,signed219,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp219 (decide (terms219.reserve ≠ 0))) (by decide +kernel)

theorem valid223 : quote223.valid := by
  refine Or.inl ⟨caps220,terms220,stamp220,checked220,ready220,signed220,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp220 (decide (terms220.reserve ≠ 0))) (by decide +kernel)

theorem valid224 : quote224.valid := by
  refine Or.inl ⟨caps221,terms221,stamp221,checked221,ready221,signed221,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp221 (decide (terms221.reserve ≠ 0))) (by decide +kernel)

theorem valid225 : quote225.valid := by
  refine Or.inl ⟨caps222,terms222,stamp222,checked222,ready222,signed222,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp222 (decide (terms222.reserve ≠ 0))) (by decide +kernel)

theorem valid226 : quote226.valid := by
  refine Or.inl ⟨caps223,terms223,stamp223,checked223,ready223,signed223,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp223 (decide (terms223.reserve ≠ 0))) (by decide +kernel)

theorem valid227 : quote227.valid := by
  refine Or.inl ⟨caps224,terms224,stamp224,checked224,ready224,signed224,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp224 (decide (terms224.reserve ≠ 0))) (by decide +kernel)

theorem valid228 : quote228.valid := by
  refine Or.inl ⟨caps225,terms225,stamp225,checked225,ready225,signed225,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp225 (decide (terms225.reserve ≠ 0))) (by decide +kernel)

theorem valid229 : quote229.valid := by
  refine Or.inl ⟨caps226,terms226,stamp226,checked226,ready226,signed226,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp226 (decide (terms226.reserve ≠ 0))) (by decide +kernel)

theorem valid230 : quote230.valid := by
  refine Or.inl ⟨caps227,terms227,stamp227,checked227,ready227,signed227,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp227 (decide (terms227.reserve ≠ 0))) (by decide +kernel)

#print axioms valid230
end Erdos151.Cap21.Limit.Sorted
