import SortedQuotes
import SortedRate072
import SortedRate073
import SortedRate074
import SortedRate075
import SortedRate076
import SortedRate077

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid159 : quote159.valid := by
  refine Or.inl ⟨caps156,terms156,stamp156,checked156,ready156,signed156,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp156 (decide (terms156.reserve ≠ 0))) (by decide +kernel)

theorem valid160 : quote160.valid := by
  refine Or.inl ⟨caps157,terms157,stamp157,checked157,ready157,signed157,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp157 (decide (terms157.reserve ≠ 0))) (by decide +kernel)

theorem valid161 : quote161.valid := by
  refine Or.inl ⟨caps158,terms158,stamp158,checked158,ready158,signed158,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp158 (decide (terms158.reserve ≠ 0))) (by decide +kernel)

theorem valid162 : quote162.valid := by
  refine Or.inl ⟨caps159,terms159,stamp159,checked159,ready159,signed159,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp159 (decide (terms159.reserve ≠ 0))) (by decide +kernel)

theorem valid163 : quote163.valid := by
  refine Or.inl ⟨caps160,terms160,stamp160,checked160,ready160,signed160,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp160 (decide (terms160.reserve ≠ 0))) (by decide +kernel)

theorem valid164 : quote164.valid := by
  refine Or.inl ⟨caps161,terms161,stamp161,checked161,ready161,signed161,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp161 (decide (terms161.reserve ≠ 0))) (by decide +kernel)

theorem valid165 : quote165.valid := by
  refine Or.inl ⟨caps162,terms162,stamp162,checked162,ready162,signed162,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp162 (decide (terms162.reserve ≠ 0))) (by decide +kernel)

theorem valid166 : quote166.valid := by
  refine Or.inl ⟨caps163,terms163,stamp163,checked163,ready163,signed163,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp163 (decide (terms163.reserve ≠ 0))) (by decide +kernel)

theorem valid167 : quote167.valid := by
  refine Or.inl ⟨caps164,terms164,stamp164,checked164,ready164,signed164,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp164 (decide (terms164.reserve ≠ 0))) (by decide +kernel)

theorem valid168 : quote168.valid := by
  refine Or.inl ⟨caps165,terms165,stamp165,checked165,ready165,signed165,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp165 (decide (terms165.reserve ≠ 0))) (by decide +kernel)

theorem valid169 : quote169.valid := by
  refine Or.inl ⟨caps166,terms166,stamp166,checked166,ready166,signed166,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp166 (decide (terms166.reserve ≠ 0))) (by decide +kernel)

theorem valid170 : quote170.valid := by
  refine Or.inl ⟨caps167,terms167,stamp167,checked167,ready167,signed167,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp167 (decide (terms167.reserve ≠ 0))) (by decide +kernel)

#print axioms valid170
end Erdos151.Cap21.Limit.Sorted
