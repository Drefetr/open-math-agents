import SortedQuotes
import SortedRate048
import SortedRate049
import SortedRate050
import SortedRate051
import SortedRate052
import SortedRate053

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid111 : quote111.valid := by
  refine Or.inl ⟨caps108,terms108,stamp108,checked108,ready108,signed108,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp108 (decide (terms108.reserve ≠ 0))) (by decide +kernel)

theorem valid112 : quote112.valid := by
  refine Or.inl ⟨caps109,terms109,stamp109,checked109,ready109,signed109,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp109 (decide (terms109.reserve ≠ 0))) (by decide +kernel)

theorem valid113 : quote113.valid := by
  refine Or.inl ⟨caps110,terms110,stamp110,checked110,ready110,signed110,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp110 (decide (terms110.reserve ≠ 0))) (by decide +kernel)

theorem valid114 : quote114.valid := by
  refine Or.inl ⟨caps111,terms111,stamp111,checked111,ready111,signed111,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp111 (decide (terms111.reserve ≠ 0))) (by decide +kernel)

theorem valid115 : quote115.valid := by
  refine Or.inl ⟨caps112,terms112,stamp112,checked112,ready112,signed112,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp112 (decide (terms112.reserve ≠ 0))) (by decide +kernel)

theorem valid116 : quote116.valid := by
  refine Or.inl ⟨caps113,terms113,stamp113,checked113,ready113,signed113,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp113 (decide (terms113.reserve ≠ 0))) (by decide +kernel)

theorem valid117 : quote117.valid := by
  refine Or.inl ⟨caps114,terms114,stamp114,checked114,ready114,signed114,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp114 (decide (terms114.reserve ≠ 0))) (by decide +kernel)

theorem valid118 : quote118.valid := by
  refine Or.inl ⟨caps115,terms115,stamp115,checked115,ready115,signed115,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp115 (decide (terms115.reserve ≠ 0))) (by decide +kernel)

theorem valid119 : quote119.valid := by
  refine Or.inl ⟨caps116,terms116,stamp116,checked116,ready116,signed116,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp116 (decide (terms116.reserve ≠ 0))) (by decide +kernel)

theorem valid120 : quote120.valid := by
  refine Or.inl ⟨caps117,terms117,stamp117,checked117,ready117,signed117,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp117 (decide (terms117.reserve ≠ 0))) (by decide +kernel)

theorem valid121 : quote121.valid := by
  refine Or.inl ⟨caps118,terms118,stamp118,checked118,ready118,signed118,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp118 (decide (terms118.reserve ≠ 0))) (by decide +kernel)

theorem valid122 : quote122.valid := by
  refine Or.inl ⟨caps119,terms119,stamp119,checked119,ready119,signed119,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp119 (decide (terms119.reserve ≠ 0))) (by decide +kernel)

#print axioms valid122
end Erdos151.Cap21.Limit.Sorted
