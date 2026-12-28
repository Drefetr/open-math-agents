import SortedQuotes
import SortedRate084
import SortedRate085
import SortedRate086
import SortedRate087
import SortedRate088
import SortedRate089

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid183 : quote183.valid := by
  refine Or.inl ⟨caps180,terms180,stamp180,checked180,ready180,signed180,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp180 (decide (terms180.reserve ≠ 0))) (by decide +kernel)

theorem valid184 : quote184.valid := by
  refine Or.inl ⟨caps181,terms181,stamp181,checked181,ready181,signed181,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp181 (decide (terms181.reserve ≠ 0))) (by decide +kernel)

theorem valid185 : quote185.valid := by
  refine Or.inl ⟨caps182,terms182,stamp182,checked182,ready182,signed182,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp182 (decide (terms182.reserve ≠ 0))) (by decide +kernel)

theorem valid186 : quote186.valid := by
  refine Or.inl ⟨caps183,terms183,stamp183,checked183,ready183,signed183,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp183 (decide (terms183.reserve ≠ 0))) (by decide +kernel)

theorem valid187 : quote187.valid := by
  refine Or.inl ⟨caps184,terms184,stamp184,checked184,ready184,signed184,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp184 (decide (terms184.reserve ≠ 0))) (by decide +kernel)

theorem valid188 : quote188.valid := by
  refine Or.inl ⟨caps185,terms185,stamp185,checked185,ready185,signed185,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp185 (decide (terms185.reserve ≠ 0))) (by decide +kernel)

theorem valid189 : quote189.valid := by
  refine Or.inl ⟨caps186,terms186,stamp186,checked186,ready186,signed186,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp186 (decide (terms186.reserve ≠ 0))) (by decide +kernel)

theorem valid190 : quote190.valid := by
  refine Or.inl ⟨caps187,terms187,stamp187,checked187,ready187,signed187,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp187 (decide (terms187.reserve ≠ 0))) (by decide +kernel)

theorem valid191 : quote191.valid := by
  refine Or.inl ⟨caps188,terms188,stamp188,checked188,ready188,signed188,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp188 (decide (terms188.reserve ≠ 0))) (by decide +kernel)

theorem valid192 : quote192.valid := by
  refine Or.inl ⟨caps189,terms189,stamp189,checked189,ready189,signed189,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp189 (decide (terms189.reserve ≠ 0))) (by decide +kernel)

theorem valid193 : quote193.valid := by
  refine Or.inl ⟨caps190,terms190,stamp190,checked190,ready190,signed190,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp190 (decide (terms190.reserve ≠ 0))) (by decide +kernel)

theorem valid194 : quote194.valid := by
  refine Or.inl ⟨caps191,terms191,stamp191,checked191,ready191,signed191,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp191 (decide (terms191.reserve ≠ 0))) (by decide +kernel)

#print axioms valid194
end Erdos151.Cap21.Limit.Sorted
