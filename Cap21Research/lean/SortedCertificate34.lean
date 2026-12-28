import SortedQuotes
import SortedRate204
import SortedRate205
import SortedRate206
import SortedRate207
import SortedRate208
import SortedRate209

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid423 : quote423.valid := by
  refine Or.inl ⟨caps420,terms420,stamp420,checked420,ready420,signed420,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp420 (decide (terms420.reserve ≠ 0))) (by decide +kernel)

theorem valid424 : quote424.valid := by
  refine Or.inl ⟨caps421,terms421,stamp421,checked421,ready421,signed421,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp421 (decide (terms421.reserve ≠ 0))) (by decide +kernel)

theorem valid425 : quote425.valid := by
  refine Or.inl ⟨caps422,terms422,stamp422,checked422,ready422,signed422,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp422 (decide (terms422.reserve ≠ 0))) (by decide +kernel)

theorem valid426 : quote426.valid := by
  refine Or.inl ⟨caps423,terms423,stamp423,checked423,ready423,signed423,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp423 (decide (terms423.reserve ≠ 0))) (by decide +kernel)

theorem valid427 : quote427.valid := by
  refine Or.inl ⟨caps424,terms424,stamp424,checked424,ready424,signed424,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp424 (decide (terms424.reserve ≠ 0))) (by decide +kernel)

theorem valid428 : quote428.valid := by
  refine Or.inl ⟨caps425,terms425,stamp425,checked425,ready425,signed425,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp425 (decide (terms425.reserve ≠ 0))) (by decide +kernel)

theorem valid429 : quote429.valid := by
  refine Or.inl ⟨caps426,terms426,stamp426,checked426,ready426,signed426,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp426 (decide (terms426.reserve ≠ 0))) (by decide +kernel)

theorem valid430 : quote430.valid := by
  refine Or.inl ⟨caps427,terms427,stamp427,checked427,ready427,signed427,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp427 (decide (terms427.reserve ≠ 0))) (by decide +kernel)

theorem valid431 : quote431.valid := by
  refine Or.inl ⟨caps428,terms428,stamp428,checked428,ready428,signed428,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp428 (decide (terms428.reserve ≠ 0))) (by decide +kernel)

theorem valid432 : quote432.valid := by
  refine Or.inl ⟨caps429,terms429,stamp429,checked429,ready429,signed429,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp429 (decide (terms429.reserve ≠ 0))) (by decide +kernel)

theorem valid433 : quote433.valid := by
  refine Or.inl ⟨caps430,terms430,stamp430,checked430,ready430,signed430,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp430 (decide (terms430.reserve ≠ 0))) (by decide +kernel)

theorem valid434 : quote434.valid := by
  refine Or.inl ⟨caps431,terms431,stamp431,checked431,ready431,signed431,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp431 (decide (terms431.reserve ≠ 0))) (by decide +kernel)

#print axioms valid434
end Erdos151.Cap21.Limit.Sorted
