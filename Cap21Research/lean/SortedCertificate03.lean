import SortedQuotes
import SortedRate018
import SortedRate019
import SortedRate020
import SortedRate021
import SortedRate022
import SortedRate023

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid51 : quote51.valid := by
  refine Or.inl ⟨caps48,terms48,stamp48,checked48,ready48,signed48,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp48 (decide (terms48.reserve ≠ 0))) (by decide +kernel)

theorem valid52 : quote52.valid := by
  refine Or.inl ⟨caps49,terms49,stamp49,checked49,ready49,signed49,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp49 (decide (terms49.reserve ≠ 0))) (by decide +kernel)

theorem valid53 : quote53.valid := by
  refine Or.inl ⟨caps50,terms50,stamp50,checked50,ready50,signed50,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp50 (decide (terms50.reserve ≠ 0))) (by decide +kernel)

theorem valid54 : quote54.valid := by
  refine Or.inl ⟨caps51,terms51,stamp51,checked51,ready51,signed51,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp51 (decide (terms51.reserve ≠ 0))) (by decide +kernel)

theorem valid55 : quote55.valid := by
  refine Or.inl ⟨caps52,terms52,stamp52,checked52,ready52,signed52,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp52 (decide (terms52.reserve ≠ 0))) (by decide +kernel)

theorem valid56 : quote56.valid := by
  refine Or.inl ⟨caps53,terms53,stamp53,checked53,ready53,signed53,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp53 (decide (terms53.reserve ≠ 0))) (by decide +kernel)

theorem valid57 : quote57.valid := by
  refine Or.inl ⟨caps54,terms54,stamp54,checked54,ready54,signed54,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp54 (decide (terms54.reserve ≠ 0))) (by decide +kernel)

theorem valid58 : quote58.valid := by
  refine Or.inl ⟨caps55,terms55,stamp55,checked55,ready55,signed55,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp55 (decide (terms55.reserve ≠ 0))) (by decide +kernel)

theorem valid59 : quote59.valid := by
  refine Or.inl ⟨caps56,terms56,stamp56,checked56,ready56,signed56,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp56 (decide (terms56.reserve ≠ 0))) (by decide +kernel)

theorem valid60 : quote60.valid := by
  refine Or.inl ⟨caps57,terms57,stamp57,checked57,ready57,signed57,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp57 (decide (terms57.reserve ≠ 0))) (by decide +kernel)

theorem valid61 : quote61.valid := by
  refine Or.inl ⟨caps58,terms58,stamp58,checked58,ready58,signed58,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp58 (decide (terms58.reserve ≠ 0))) (by decide +kernel)

theorem valid62 : quote62.valid := by
  refine Or.inl ⟨caps59,terms59,stamp59,checked59,ready59,signed59,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp59 (decide (terms59.reserve ≠ 0))) (by decide +kernel)

#print axioms valid62
end Erdos151.Cap21.Limit.Sorted
