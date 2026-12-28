import SortedQuotes
import SortedRate132
import SortedRate133
import SortedRate134
import SortedRate135
import SortedRate136
import SortedRate137

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid279 : quote279.valid := by
  refine Or.inl ⟨caps276,terms276,stamp276,checked276,ready276,signed276,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp276 (decide (terms276.reserve ≠ 0))) (by decide +kernel)

theorem valid280 : quote280.valid := by
  refine Or.inl ⟨caps277,terms277,stamp277,checked277,ready277,signed277,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp277 (decide (terms277.reserve ≠ 0))) (by decide +kernel)

theorem valid281 : quote281.valid := by
  refine Or.inl ⟨caps278,terms278,stamp278,checked278,ready278,signed278,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp278 (decide (terms278.reserve ≠ 0))) (by decide +kernel)

theorem valid282 : quote282.valid := by
  refine Or.inl ⟨caps279,terms279,stamp279,checked279,ready279,signed279,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp279 (decide (terms279.reserve ≠ 0))) (by decide +kernel)

theorem valid283 : quote283.valid := by
  refine Or.inl ⟨caps280,terms280,stamp280,checked280,ready280,signed280,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp280 (decide (terms280.reserve ≠ 0))) (by decide +kernel)

theorem valid284 : quote284.valid := by
  refine Or.inl ⟨caps281,terms281,stamp281,checked281,ready281,signed281,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp281 (decide (terms281.reserve ≠ 0))) (by decide +kernel)

theorem valid285 : quote285.valid := by
  refine Or.inl ⟨caps282,terms282,stamp282,checked282,ready282,signed282,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp282 (decide (terms282.reserve ≠ 0))) (by decide +kernel)

theorem valid286 : quote286.valid := by
  refine Or.inl ⟨caps283,terms283,stamp283,checked283,ready283,signed283,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp283 (decide (terms283.reserve ≠ 0))) (by decide +kernel)

theorem valid287 : quote287.valid := by
  refine Or.inl ⟨caps284,terms284,stamp284,checked284,ready284,signed284,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp284 (decide (terms284.reserve ≠ 0))) (by decide +kernel)

theorem valid288 : quote288.valid := by
  refine Or.inl ⟨caps285,terms285,stamp285,checked285,ready285,signed285,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp285 (decide (terms285.reserve ≠ 0))) (by decide +kernel)

theorem valid289 : quote289.valid := by
  refine Or.inl ⟨caps286,terms286,stamp286,checked286,ready286,signed286,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp286 (decide (terms286.reserve ≠ 0))) (by decide +kernel)

theorem valid290 : quote290.valid := by
  refine Or.inl ⟨caps287,terms287,stamp287,checked287,ready287,signed287,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp287 (decide (terms287.reserve ≠ 0))) (by decide +kernel)

#print axioms valid290
end Erdos151.Cap21.Limit.Sorted
