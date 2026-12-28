import SortedQuotes
import SortedRate024
import SortedRate025
import SortedRate026
import SortedRate027
import SortedRate028
import SortedRate029

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid63 : quote63.valid := by
  refine Or.inl ⟨caps60,terms60,stamp60,checked60,ready60,signed60,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp60 (decide (terms60.reserve ≠ 0))) (by decide +kernel)

theorem valid64 : quote64.valid := by
  refine Or.inl ⟨caps61,terms61,stamp61,checked61,ready61,signed61,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp61 (decide (terms61.reserve ≠ 0))) (by decide +kernel)

theorem valid65 : quote65.valid := by
  refine Or.inl ⟨caps62,terms62,stamp62,checked62,ready62,signed62,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp62 (decide (terms62.reserve ≠ 0))) (by decide +kernel)

theorem valid66 : quote66.valid := by
  refine Or.inl ⟨caps63,terms63,stamp63,checked63,ready63,signed63,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp63 (decide (terms63.reserve ≠ 0))) (by decide +kernel)

theorem valid67 : quote67.valid := by
  refine Or.inl ⟨caps64,terms64,stamp64,checked64,ready64,signed64,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp64 (decide (terms64.reserve ≠ 0))) (by decide +kernel)

theorem valid68 : quote68.valid := by
  refine Or.inl ⟨caps65,terms65,stamp65,checked65,ready65,signed65,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp65 (decide (terms65.reserve ≠ 0))) (by decide +kernel)

theorem valid69 : quote69.valid := by
  refine Or.inl ⟨caps66,terms66,stamp66,checked66,ready66,signed66,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp66 (decide (terms66.reserve ≠ 0))) (by decide +kernel)

theorem valid70 : quote70.valid := by
  refine Or.inl ⟨caps67,terms67,stamp67,checked67,ready67,signed67,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp67 (decide (terms67.reserve ≠ 0))) (by decide +kernel)

theorem valid71 : quote71.valid := by
  refine Or.inl ⟨caps68,terms68,stamp68,checked68,ready68,signed68,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp68 (decide (terms68.reserve ≠ 0))) (by decide +kernel)

theorem valid72 : quote72.valid := by
  refine Or.inl ⟨caps69,terms69,stamp69,checked69,ready69,signed69,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp69 (decide (terms69.reserve ≠ 0))) (by decide +kernel)

theorem valid73 : quote73.valid := by
  refine Or.inl ⟨caps70,terms70,stamp70,checked70,ready70,signed70,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp70 (decide (terms70.reserve ≠ 0))) (by decide +kernel)

theorem valid74 : quote74.valid := by
  refine Or.inl ⟨caps71,terms71,stamp71,checked71,ready71,signed71,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp71 (decide (terms71.reserve ≠ 0))) (by decide +kernel)

#print axioms valid74
end Erdos151.Cap21.Limit.Sorted
