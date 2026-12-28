import SortedQuotes
import SortedRate030
import SortedRate031
import SortedRate032
import SortedRate033
import SortedRate034
import SortedRate035

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid75 : quote75.valid := by
  refine Or.inl ⟨caps72,terms72,stamp72,checked72,ready72,signed72,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp72 (decide (terms72.reserve ≠ 0))) (by decide +kernel)

theorem valid76 : quote76.valid := by
  refine Or.inl ⟨caps73,terms73,stamp73,checked73,ready73,signed73,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp73 (decide (terms73.reserve ≠ 0))) (by decide +kernel)

theorem valid77 : quote77.valid := by
  refine Or.inl ⟨caps74,terms74,stamp74,checked74,ready74,signed74,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp74 (decide (terms74.reserve ≠ 0))) (by decide +kernel)

theorem valid78 : quote78.valid := by
  refine Or.inl ⟨caps75,terms75,stamp75,checked75,ready75,signed75,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp75 (decide (terms75.reserve ≠ 0))) (by decide +kernel)

theorem valid79 : quote79.valid := by
  refine Or.inl ⟨caps76,terms76,stamp76,checked76,ready76,signed76,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp76 (decide (terms76.reserve ≠ 0))) (by decide +kernel)

theorem valid80 : quote80.valid := by
  refine Or.inl ⟨caps77,terms77,stamp77,checked77,ready77,signed77,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp77 (decide (terms77.reserve ≠ 0))) (by decide +kernel)

theorem valid81 : quote81.valid := by
  refine Or.inl ⟨caps78,terms78,stamp78,checked78,ready78,signed78,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp78 (decide (terms78.reserve ≠ 0))) (by decide +kernel)

theorem valid82 : quote82.valid := by
  refine Or.inl ⟨caps79,terms79,stamp79,checked79,ready79,signed79,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp79 (decide (terms79.reserve ≠ 0))) (by decide +kernel)

theorem valid83 : quote83.valid := by
  refine Or.inl ⟨caps80,terms80,stamp80,checked80,ready80,signed80,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp80 (decide (terms80.reserve ≠ 0))) (by decide +kernel)

theorem valid84 : quote84.valid := by
  refine Or.inl ⟨caps81,terms81,stamp81,checked81,ready81,signed81,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp81 (decide (terms81.reserve ≠ 0))) (by decide +kernel)

theorem valid85 : quote85.valid := by
  refine Or.inl ⟨caps82,terms82,stamp82,checked82,ready82,signed82,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp82 (decide (terms82.reserve ≠ 0))) (by decide +kernel)

theorem valid86 : quote86.valid := by
  refine Or.inl ⟨caps83,terms83,stamp83,checked83,ready83,signed83,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp83 (decide (terms83.reserve ≠ 0))) (by decide +kernel)

#print axioms valid86
end Erdos151.Cap21.Limit.Sorted
