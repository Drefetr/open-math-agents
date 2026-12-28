import SortedQuotes
import SortedRate006
import SortedRate007
import SortedRate008
import SortedRate009
import SortedRate010
import SortedRate011

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid21 : quote21.valid := by
  refine Or.inl ⟨caps18,terms18,stamp18,checked18,ready18,signed18,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp18 (decide (terms18.reserve ≠ 0))) (by decide +kernel)

theorem valid22 : quote22.valid := by
  refine Or.inl ⟨caps19,terms19,stamp19,checked19,ready19,signed19,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp19 (decide (terms19.reserve ≠ 0))) (by decide +kernel)

theorem valid23 : quote23.valid := by
  refine Or.inl ⟨caps20,terms20,stamp20,checked20,ready20,signed20,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp20 (decide (terms20.reserve ≠ 0))) (by decide +kernel)

theorem valid24 : quote24.valid := by
  refine Or.inl ⟨caps21,terms21,stamp21,checked21,ready21,signed21,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp21 (decide (terms21.reserve ≠ 0))) (by decide +kernel)

theorem valid25 : quote25.valid := by
  refine Or.inl ⟨caps22,terms22,stamp22,checked22,ready22,signed22,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp22 (decide (terms22.reserve ≠ 0))) (by decide +kernel)

theorem valid26 : quote26.valid := by
  refine Or.inl ⟨caps23,terms23,stamp23,checked23,ready23,signed23,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp23 (decide (terms23.reserve ≠ 0))) (by decide +kernel)

theorem valid27 : quote27.valid := by
  refine Or.inl ⟨caps24,terms24,stamp24,checked24,ready24,signed24,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp24 (decide (terms24.reserve ≠ 0))) (by decide +kernel)

theorem valid28 : quote28.valid := by
  refine Or.inl ⟨caps25,terms25,stamp25,checked25,ready25,signed25,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp25 (decide (terms25.reserve ≠ 0))) (by decide +kernel)

theorem valid29 : quote29.valid := by
  refine Or.inl ⟨caps26,terms26,stamp26,checked26,ready26,signed26,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp26 (decide (terms26.reserve ≠ 0))) (by decide +kernel)

theorem valid30 : quote30.valid := by
  refine Or.inl ⟨caps27,terms27,stamp27,checked27,ready27,signed27,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp27 (decide (terms27.reserve ≠ 0))) (by decide +kernel)

theorem valid31 : quote31.valid := by
  refine Or.inl ⟨caps28,terms28,stamp28,checked28,ready28,signed28,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp28 (decide (terms28.reserve ≠ 0))) (by decide +kernel)

theorem valid32 : quote32.valid := by
  refine Or.inl ⟨caps29,terms29,stamp29,checked29,ready29,signed29,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp29 (decide (terms29.reserve ≠ 0))) (by decide +kernel)

theorem valid33 : quote33.valid := by
  refine Or.inl ⟨caps30,terms30,stamp30,checked30,ready30,signed30,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp30 (decide (terms30.reserve ≠ 0))) (by decide +kernel)

theorem valid34 : quote34.valid := by
  refine Or.inl ⟨caps31,terms31,stamp31,checked31,ready31,signed31,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp31 (decide (terms31.reserve ≠ 0))) (by decide +kernel)

theorem valid35 : quote35.valid := by
  refine Or.inl ⟨caps32,terms32,stamp32,checked32,ready32,signed32,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp32 (decide (terms32.reserve ≠ 0))) (by decide +kernel)

theorem valid36 : quote36.valid := by
  refine Or.inl ⟨caps33,terms33,stamp33,checked33,ready33,signed33,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp33 (decide (terms33.reserve ≠ 0))) (by decide +kernel)

theorem valid37 : quote37.valid := by
  refine Or.inl ⟨caps34,terms34,stamp34,checked34,ready34,signed34,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp34 (decide (terms34.reserve ≠ 0))) (by decide +kernel)

theorem valid38 : quote38.valid := by
  refine Or.inl ⟨caps35,terms35,stamp35,checked35,ready35,signed35,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp35 (decide (terms35.reserve ≠ 0))) (by decide +kernel)

#print axioms valid38
end Erdos151.Cap21.Limit.Sorted
