import SortedQuotes
import SortedRate150
import SortedRate151
import SortedRate152
import SortedRate153
import SortedRate154
import SortedRate155

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid315 : quote315.valid := by
  refine Or.inl ⟨caps312,terms312,stamp312,checked312,ready312,signed312,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp312 (decide (terms312.reserve ≠ 0))) (by decide +kernel)

theorem valid316 : quote316.valid := by
  refine Or.inl ⟨caps313,terms313,stamp313,checked313,ready313,signed313,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp313 (decide (terms313.reserve ≠ 0))) (by decide +kernel)

theorem valid317 : quote317.valid := by
  refine Or.inl ⟨caps314,terms314,stamp314,checked314,ready314,signed314,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp314 (decide (terms314.reserve ≠ 0))) (by decide +kernel)

theorem valid318 : quote318.valid := by
  refine Or.inl ⟨caps315,terms315,stamp315,checked315,ready315,signed315,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp315 (decide (terms315.reserve ≠ 0))) (by decide +kernel)

theorem valid319 : quote319.valid := by
  refine Or.inl ⟨caps316,terms316,stamp316,checked316,ready316,signed316,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp316 (decide (terms316.reserve ≠ 0))) (by decide +kernel)

theorem valid320 : quote320.valid := by
  refine Or.inl ⟨caps317,terms317,stamp317,checked317,ready317,signed317,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp317 (decide (terms317.reserve ≠ 0))) (by decide +kernel)

theorem valid321 : quote321.valid := by
  refine Or.inl ⟨caps318,terms318,stamp318,checked318,ready318,signed318,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp318 (decide (terms318.reserve ≠ 0))) (by decide +kernel)

theorem valid322 : quote322.valid := by
  refine Or.inl ⟨caps319,terms319,stamp319,checked319,ready319,signed319,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp319 (decide (terms319.reserve ≠ 0))) (by decide +kernel)

theorem valid323 : quote323.valid := by
  refine Or.inl ⟨caps320,terms320,stamp320,checked320,ready320,signed320,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp320 (decide (terms320.reserve ≠ 0))) (by decide +kernel)

theorem valid324 : quote324.valid := by
  refine Or.inl ⟨caps321,terms321,stamp321,checked321,ready321,signed321,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp321 (decide (terms321.reserve ≠ 0))) (by decide +kernel)

theorem valid325 : quote325.valid := by
  refine Or.inl ⟨caps322,terms322,stamp322,checked322,ready322,signed322,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp322 (decide (terms322.reserve ≠ 0))) (by decide +kernel)

theorem valid326 : quote326.valid := by
  refine Or.inl ⟨caps323,terms323,stamp323,checked323,ready323,signed323,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp323 (decide (terms323.reserve ≠ 0))) (by decide +kernel)

#print axioms valid326
end Erdos151.Cap21.Limit.Sorted
