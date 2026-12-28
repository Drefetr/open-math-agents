import SortedQuotes
import SortedRate066
import SortedRate067
import SortedRate068
import SortedRate069
import SortedRate070
import SortedRate071

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid147 : quote147.valid := by
  refine Or.inl ⟨caps144,terms144,stamp144,checked144,ready144,signed144,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp144 (decide (terms144.reserve ≠ 0))) (by decide +kernel)

theorem valid148 : quote148.valid := by
  refine Or.inl ⟨caps145,terms145,stamp145,checked145,ready145,signed145,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp145 (decide (terms145.reserve ≠ 0))) (by decide +kernel)

theorem valid149 : quote149.valid := by
  refine Or.inl ⟨caps146,terms146,stamp146,checked146,ready146,signed146,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp146 (decide (terms146.reserve ≠ 0))) (by decide +kernel)

theorem valid150 : quote150.valid := by
  refine Or.inl ⟨caps147,terms147,stamp147,checked147,ready147,signed147,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp147 (decide (terms147.reserve ≠ 0))) (by decide +kernel)

theorem valid151 : quote151.valid := by
  refine Or.inl ⟨caps148,terms148,stamp148,checked148,ready148,signed148,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp148 (decide (terms148.reserve ≠ 0))) (by decide +kernel)

theorem valid152 : quote152.valid := by
  refine Or.inl ⟨caps149,terms149,stamp149,checked149,ready149,signed149,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp149 (decide (terms149.reserve ≠ 0))) (by decide +kernel)

theorem valid153 : quote153.valid := by
  refine Or.inl ⟨caps150,terms150,stamp150,checked150,ready150,signed150,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp150 (decide (terms150.reserve ≠ 0))) (by decide +kernel)

theorem valid154 : quote154.valid := by
  refine Or.inl ⟨caps151,terms151,stamp151,checked151,ready151,signed151,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp151 (decide (terms151.reserve ≠ 0))) (by decide +kernel)

theorem valid155 : quote155.valid := by
  refine Or.inl ⟨caps152,terms152,stamp152,checked152,ready152,signed152,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp152 (decide (terms152.reserve ≠ 0))) (by decide +kernel)

theorem valid156 : quote156.valid := by
  refine Or.inl ⟨caps153,terms153,stamp153,checked153,ready153,signed153,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp153 (decide (terms153.reserve ≠ 0))) (by decide +kernel)

theorem valid157 : quote157.valid := by
  refine Or.inl ⟨caps154,terms154,stamp154,checked154,ready154,signed154,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp154 (decide (terms154.reserve ≠ 0))) (by decide +kernel)

theorem valid158 : quote158.valid := by
  refine Or.inl ⟨caps155,terms155,stamp155,checked155,ready155,signed155,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp155 (decide (terms155.reserve ≠ 0))) (by decide +kernel)

#print axioms valid158
end Erdos151.Cap21.Limit.Sorted
