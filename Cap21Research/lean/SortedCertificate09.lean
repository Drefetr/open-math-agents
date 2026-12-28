import SortedQuotes
import SortedRate054
import SortedRate055
import SortedRate056
import SortedRate057
import SortedRate058
import SortedRate059

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid123 : quote123.valid := by
  refine Or.inl ⟨caps120,terms120,stamp120,checked120,ready120,signed120,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp120 (decide (terms120.reserve ≠ 0))) (by decide +kernel)

theorem valid124 : quote124.valid := by
  refine Or.inl ⟨caps121,terms121,stamp121,checked121,ready121,signed121,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp121 (decide (terms121.reserve ≠ 0))) (by decide +kernel)

theorem valid125 : quote125.valid := by
  refine Or.inl ⟨caps122,terms122,stamp122,checked122,ready122,signed122,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp122 (decide (terms122.reserve ≠ 0))) (by decide +kernel)

theorem valid126 : quote126.valid := by
  refine Or.inl ⟨caps123,terms123,stamp123,checked123,ready123,signed123,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp123 (decide (terms123.reserve ≠ 0))) (by decide +kernel)

theorem valid127 : quote127.valid := by
  refine Or.inl ⟨caps124,terms124,stamp124,checked124,ready124,signed124,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp124 (decide (terms124.reserve ≠ 0))) (by decide +kernel)

theorem valid128 : quote128.valid := by
  refine Or.inl ⟨caps125,terms125,stamp125,checked125,ready125,signed125,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp125 (decide (terms125.reserve ≠ 0))) (by decide +kernel)

theorem valid129 : quote129.valid := by
  refine Or.inl ⟨caps126,terms126,stamp126,checked126,ready126,signed126,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp126 (decide (terms126.reserve ≠ 0))) (by decide +kernel)

theorem valid130 : quote130.valid := by
  refine Or.inl ⟨caps127,terms127,stamp127,checked127,ready127,signed127,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp127 (decide (terms127.reserve ≠ 0))) (by decide +kernel)

theorem valid131 : quote131.valid := by
  refine Or.inl ⟨caps128,terms128,stamp128,checked128,ready128,signed128,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp128 (decide (terms128.reserve ≠ 0))) (by decide +kernel)

theorem valid132 : quote132.valid := by
  refine Or.inl ⟨caps129,terms129,stamp129,checked129,ready129,signed129,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp129 (decide (terms129.reserve ≠ 0))) (by decide +kernel)

theorem valid133 : quote133.valid := by
  refine Or.inl ⟨caps130,terms130,stamp130,checked130,ready130,signed130,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp130 (decide (terms130.reserve ≠ 0))) (by decide +kernel)

theorem valid134 : quote134.valid := by
  refine Or.inl ⟨caps131,terms131,stamp131,checked131,ready131,signed131,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp131 (decide (terms131.reserve ≠ 0))) (by decide +kernel)

#print axioms valid134
end Erdos151.Cap21.Limit.Sorted
