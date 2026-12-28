import SortedQuotes
import SortedRate138
import SortedRate139
import SortedRate140
import SortedRate141
import SortedRate142
import SortedRate143

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid291 : quote291.valid := by
  refine Or.inl ⟨caps288,terms288,stamp288,checked288,ready288,signed288,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp288 (decide (terms288.reserve ≠ 0))) (by decide +kernel)

theorem valid292 : quote292.valid := by
  refine Or.inl ⟨caps289,terms289,stamp289,checked289,ready289,signed289,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp289 (decide (terms289.reserve ≠ 0))) (by decide +kernel)

theorem valid293 : quote293.valid := by
  refine Or.inl ⟨caps290,terms290,stamp290,checked290,ready290,signed290,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp290 (decide (terms290.reserve ≠ 0))) (by decide +kernel)

theorem valid294 : quote294.valid := by
  refine Or.inl ⟨caps291,terms291,stamp291,checked291,ready291,signed291,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp291 (decide (terms291.reserve ≠ 0))) (by decide +kernel)

theorem valid295 : quote295.valid := by
  refine Or.inl ⟨caps292,terms292,stamp292,checked292,ready292,signed292,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp292 (decide (terms292.reserve ≠ 0))) (by decide +kernel)

theorem valid296 : quote296.valid := by
  refine Or.inl ⟨caps293,terms293,stamp293,checked293,ready293,signed293,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp293 (decide (terms293.reserve ≠ 0))) (by decide +kernel)

theorem valid297 : quote297.valid := by
  refine Or.inl ⟨caps294,terms294,stamp294,checked294,ready294,signed294,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp294 (decide (terms294.reserve ≠ 0))) (by decide +kernel)

theorem valid298 : quote298.valid := by
  refine Or.inl ⟨caps295,terms295,stamp295,checked295,ready295,signed295,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp295 (decide (terms295.reserve ≠ 0))) (by decide +kernel)

theorem valid299 : quote299.valid := by
  refine Or.inl ⟨caps296,terms296,stamp296,checked296,ready296,signed296,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp296 (decide (terms296.reserve ≠ 0))) (by decide +kernel)

theorem valid300 : quote300.valid := by
  refine Or.inl ⟨caps297,terms297,stamp297,checked297,ready297,signed297,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp297 (decide (terms297.reserve ≠ 0))) (by decide +kernel)

theorem valid301 : quote301.valid := by
  refine Or.inl ⟨caps298,terms298,stamp298,checked298,ready298,signed298,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp298 (decide (terms298.reserve ≠ 0))) (by decide +kernel)

theorem valid302 : quote302.valid := by
  refine Or.inl ⟨caps299,terms299,stamp299,checked299,ready299,signed299,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp299 (decide (terms299.reserve ≠ 0))) (by decide +kernel)

#print axioms valid302
end Erdos151.Cap21.Limit.Sorted
