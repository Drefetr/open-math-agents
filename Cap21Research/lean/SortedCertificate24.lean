import SortedQuotes
import SortedRate144
import SortedRate145
import SortedRate146
import SortedRate147
import SortedRate148
import SortedRate149

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid303 : quote303.valid := by
  refine Or.inl ⟨caps300,terms300,stamp300,checked300,ready300,signed300,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp300 (decide (terms300.reserve ≠ 0))) (by decide +kernel)

theorem valid304 : quote304.valid := by
  refine Or.inl ⟨caps301,terms301,stamp301,checked301,ready301,signed301,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp301 (decide (terms301.reserve ≠ 0))) (by decide +kernel)

theorem valid305 : quote305.valid := by
  refine Or.inl ⟨caps302,terms302,stamp302,checked302,ready302,signed302,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp302 (decide (terms302.reserve ≠ 0))) (by decide +kernel)

theorem valid306 : quote306.valid := by
  refine Or.inl ⟨caps303,terms303,stamp303,checked303,ready303,signed303,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp303 (decide (terms303.reserve ≠ 0))) (by decide +kernel)

theorem valid307 : quote307.valid := by
  refine Or.inl ⟨caps304,terms304,stamp304,checked304,ready304,signed304,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp304 (decide (terms304.reserve ≠ 0))) (by decide +kernel)

theorem valid308 : quote308.valid := by
  refine Or.inl ⟨caps305,terms305,stamp305,checked305,ready305,signed305,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp305 (decide (terms305.reserve ≠ 0))) (by decide +kernel)

theorem valid309 : quote309.valid := by
  refine Or.inl ⟨caps306,terms306,stamp306,checked306,ready306,signed306,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp306 (decide (terms306.reserve ≠ 0))) (by decide +kernel)

theorem valid310 : quote310.valid := by
  refine Or.inl ⟨caps307,terms307,stamp307,checked307,ready307,signed307,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp307 (decide (terms307.reserve ≠ 0))) (by decide +kernel)

theorem valid311 : quote311.valid := by
  refine Or.inl ⟨caps308,terms308,stamp308,checked308,ready308,signed308,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp308 (decide (terms308.reserve ≠ 0))) (by decide +kernel)

theorem valid312 : quote312.valid := by
  refine Or.inl ⟨caps309,terms309,stamp309,checked309,ready309,signed309,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp309 (decide (terms309.reserve ≠ 0))) (by decide +kernel)

theorem valid313 : quote313.valid := by
  refine Or.inl ⟨caps310,terms310,stamp310,checked310,ready310,signed310,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp310 (decide (terms310.reserve ≠ 0))) (by decide +kernel)

theorem valid314 : quote314.valid := by
  refine Or.inl ⟨caps311,terms311,stamp311,checked311,ready311,signed311,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp311 (decide (terms311.reserve ≠ 0))) (by decide +kernel)

#print axioms valid314
end Erdos151.Cap21.Limit.Sorted
