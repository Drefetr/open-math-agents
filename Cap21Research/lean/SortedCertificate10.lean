import SortedQuotes
import SortedRate060
import SortedRate061
import SortedRate062
import SortedRate063
import SortedRate064
import SortedRate065

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid135 : quote135.valid := by
  refine Or.inl ⟨caps132,terms132,stamp132,checked132,ready132,signed132,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp132 (decide (terms132.reserve ≠ 0))) (by decide +kernel)

theorem valid136 : quote136.valid := by
  refine Or.inl ⟨caps133,terms133,stamp133,checked133,ready133,signed133,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp133 (decide (terms133.reserve ≠ 0))) (by decide +kernel)

theorem valid137 : quote137.valid := by
  refine Or.inl ⟨caps134,terms134,stamp134,checked134,ready134,signed134,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp134 (decide (terms134.reserve ≠ 0))) (by decide +kernel)

theorem valid138 : quote138.valid := by
  refine Or.inl ⟨caps135,terms135,stamp135,checked135,ready135,signed135,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp135 (decide (terms135.reserve ≠ 0))) (by decide +kernel)

theorem valid139 : quote139.valid := by
  refine Or.inl ⟨caps136,terms136,stamp136,checked136,ready136,signed136,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp136 (decide (terms136.reserve ≠ 0))) (by decide +kernel)

theorem valid140 : quote140.valid := by
  refine Or.inl ⟨caps137,terms137,stamp137,checked137,ready137,signed137,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp137 (decide (terms137.reserve ≠ 0))) (by decide +kernel)

theorem valid141 : quote141.valid := by
  refine Or.inl ⟨caps138,terms138,stamp138,checked138,ready138,signed138,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp138 (decide (terms138.reserve ≠ 0))) (by decide +kernel)

theorem valid142 : quote142.valid := by
  refine Or.inl ⟨caps139,terms139,stamp139,checked139,ready139,signed139,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp139 (decide (terms139.reserve ≠ 0))) (by decide +kernel)

theorem valid143 : quote143.valid := by
  refine Or.inl ⟨caps140,terms140,stamp140,checked140,ready140,signed140,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp140 (decide (terms140.reserve ≠ 0))) (by decide +kernel)

theorem valid144 : quote144.valid := by
  refine Or.inl ⟨caps141,terms141,stamp141,checked141,ready141,signed141,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp141 (decide (terms141.reserve ≠ 0))) (by decide +kernel)

theorem valid145 : quote145.valid := by
  refine Or.inl ⟨caps142,terms142,stamp142,checked142,ready142,signed142,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp142 (decide (terms142.reserve ≠ 0))) (by decide +kernel)

theorem valid146 : quote146.valid := by
  refine Or.inl ⟨caps143,terms143,stamp143,checked143,ready143,signed143,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp143 (decide (terms143.reserve ≠ 0))) (by decide +kernel)

#print axioms valid146
end Erdos151.Cap21.Limit.Sorted
