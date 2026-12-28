import SortedQuotes
import SortedRate036
import SortedRate037
import SortedRate038
import SortedRate039
import SortedRate040
import SortedRate041

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid87 : quote87.valid := by
  refine Or.inl ⟨caps84,terms84,stamp84,checked84,ready84,signed84,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp84 (decide (terms84.reserve ≠ 0))) (by decide +kernel)

theorem valid88 : quote88.valid := by
  refine Or.inl ⟨caps85,terms85,stamp85,checked85,ready85,signed85,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp85 (decide (terms85.reserve ≠ 0))) (by decide +kernel)

theorem valid89 : quote89.valid := by
  refine Or.inl ⟨caps86,terms86,stamp86,checked86,ready86,signed86,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp86 (decide (terms86.reserve ≠ 0))) (by decide +kernel)

theorem valid90 : quote90.valid := by
  refine Or.inl ⟨caps87,terms87,stamp87,checked87,ready87,signed87,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp87 (decide (terms87.reserve ≠ 0))) (by decide +kernel)

theorem valid91 : quote91.valid := by
  refine Or.inl ⟨caps88,terms88,stamp88,checked88,ready88,signed88,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp88 (decide (terms88.reserve ≠ 0))) (by decide +kernel)

theorem valid92 : quote92.valid := by
  refine Or.inl ⟨caps89,terms89,stamp89,checked89,ready89,signed89,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp89 (decide (terms89.reserve ≠ 0))) (by decide +kernel)

theorem valid93 : quote93.valid := by
  refine Or.inl ⟨caps90,terms90,stamp90,checked90,ready90,signed90,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp90 (decide (terms90.reserve ≠ 0))) (by decide +kernel)

theorem valid94 : quote94.valid := by
  refine Or.inl ⟨caps91,terms91,stamp91,checked91,ready91,signed91,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp91 (decide (terms91.reserve ≠ 0))) (by decide +kernel)

theorem valid95 : quote95.valid := by
  refine Or.inl ⟨caps92,terms92,stamp92,checked92,ready92,signed92,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp92 (decide (terms92.reserve ≠ 0))) (by decide +kernel)

theorem valid96 : quote96.valid := by
  refine Or.inl ⟨caps93,terms93,stamp93,checked93,ready93,signed93,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp93 (decide (terms93.reserve ≠ 0))) (by decide +kernel)

theorem valid97 : quote97.valid := by
  refine Or.inl ⟨caps94,terms94,stamp94,checked94,ready94,signed94,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp94 (decide (terms94.reserve ≠ 0))) (by decide +kernel)

theorem valid98 : quote98.valid := by
  refine Or.inl ⟨caps95,terms95,stamp95,checked95,ready95,signed95,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp95 (decide (terms95.reserve ≠ 0))) (by decide +kernel)

#print axioms valid98
end Erdos151.Cap21.Limit.Sorted
