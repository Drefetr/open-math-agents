import SortedQuotes
import SortedRate096
import SortedRate097
import SortedRate098
import SortedRate099
import SortedRate100
import SortedRate101

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid207 : quote207.valid := by
  refine Or.inl ⟨caps204,terms204,stamp204,checked204,ready204,signed204,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp204 (decide (terms204.reserve ≠ 0))) (by decide +kernel)

theorem valid208 : quote208.valid := by
  refine Or.inl ⟨caps205,terms205,stamp205,checked205,ready205,signed205,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp205 (decide (terms205.reserve ≠ 0))) (by decide +kernel)

theorem valid209 : quote209.valid := by
  refine Or.inl ⟨caps206,terms206,stamp206,checked206,ready206,signed206,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp206 (decide (terms206.reserve ≠ 0))) (by decide +kernel)

theorem valid210 : quote210.valid := by
  refine Or.inl ⟨caps207,terms207,stamp207,checked207,ready207,signed207,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp207 (decide (terms207.reserve ≠ 0))) (by decide +kernel)

theorem valid211 : quote211.valid := by
  refine Or.inl ⟨caps208,terms208,stamp208,checked208,ready208,signed208,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp208 (decide (terms208.reserve ≠ 0))) (by decide +kernel)

theorem valid212 : quote212.valid := by
  refine Or.inl ⟨caps209,terms209,stamp209,checked209,ready209,signed209,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp209 (decide (terms209.reserve ≠ 0))) (by decide +kernel)

theorem valid213 : quote213.valid := by
  refine Or.inl ⟨caps210,terms210,stamp210,checked210,ready210,signed210,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp210 (decide (terms210.reserve ≠ 0))) (by decide +kernel)

theorem valid214 : quote214.valid := by
  refine Or.inl ⟨caps211,terms211,stamp211,checked211,ready211,signed211,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp211 (decide (terms211.reserve ≠ 0))) (by decide +kernel)

theorem valid215 : quote215.valid := by
  refine Or.inl ⟨caps212,terms212,stamp212,checked212,ready212,signed212,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp212 (decide (terms212.reserve ≠ 0))) (by decide +kernel)

theorem valid216 : quote216.valid := by
  refine Or.inl ⟨caps213,terms213,stamp213,checked213,ready213,signed213,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp213 (decide (terms213.reserve ≠ 0))) (by decide +kernel)

theorem valid217 : quote217.valid := by
  refine Or.inl ⟨caps214,terms214,stamp214,checked214,ready214,signed214,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp214 (decide (terms214.reserve ≠ 0))) (by decide +kernel)

theorem valid218 : quote218.valid := by
  refine Or.inl ⟨caps215,terms215,stamp215,checked215,ready215,signed215,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp215 (decide (terms215.reserve ≠ 0))) (by decide +kernel)

#print axioms valid218
end Erdos151.Cap21.Limit.Sorted
