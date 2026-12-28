import SortedQuotes
import SortedRate000
import SortedRate001
import SortedRate002
import SortedRate003
import SortedRate004
import SortedRate005

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid0 : quote0.valid := reuse proved0
theorem valid1 : quote1.valid := reuse proved1
theorem valid2 : quote2.valid := reuse proved8
theorem valid3 : quote3.valid := by
  refine Or.inl ⟨caps0,terms0,stamp0,checked0,ready0,signed0,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp0 (decide (terms0.reserve ≠ 0))) (by decide +kernel)

theorem valid4 : quote4.valid := by
  refine Or.inl ⟨caps1,terms1,stamp1,checked1,ready1,signed1,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp1 (decide (terms1.reserve ≠ 0))) (by decide +kernel)

theorem valid5 : quote5.valid := by
  refine Or.inl ⟨caps2,terms2,stamp2,checked2,ready2,signed2,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp2 (decide (terms2.reserve ≠ 0))) (by decide +kernel)

theorem valid6 : quote6.valid := by
  refine Or.inl ⟨caps3,terms3,stamp3,checked3,ready3,signed3,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp3 (decide (terms3.reserve ≠ 0))) (by decide +kernel)

theorem valid7 : quote7.valid := by
  refine Or.inl ⟨caps4,terms4,stamp4,checked4,ready4,signed4,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp4 (decide (terms4.reserve ≠ 0))) (by decide +kernel)

theorem valid8 : quote8.valid := by
  refine Or.inl ⟨caps5,terms5,stamp5,checked5,ready5,signed5,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp5 (decide (terms5.reserve ≠ 0))) (by decide +kernel)

theorem valid9 : quote9.valid := by
  refine Or.inl ⟨caps6,terms6,stamp6,checked6,ready6,signed6,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp6 (decide (terms6.reserve ≠ 0))) (by decide +kernel)

theorem valid10 : quote10.valid := by
  refine Or.inl ⟨caps7,terms7,stamp7,checked7,ready7,signed7,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp7 (decide (terms7.reserve ≠ 0))) (by decide +kernel)

theorem valid11 : quote11.valid := by
  refine Or.inl ⟨caps8,terms8,stamp8,checked8,ready8,signed8,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp8 (decide (terms8.reserve ≠ 0))) (by decide +kernel)

theorem valid12 : quote12.valid := by
  refine Or.inl ⟨caps9,terms9,stamp9,checked9,ready9,signed9,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp9 (decide (terms9.reserve ≠ 0))) (by decide +kernel)

theorem valid13 : quote13.valid := by
  refine Or.inl ⟨caps10,terms10,stamp10,checked10,ready10,signed10,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp10 (decide (terms10.reserve ≠ 0))) (by decide +kernel)

theorem valid14 : quote14.valid := by
  refine Or.inl ⟨caps11,terms11,stamp11,checked11,ready11,signed11,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp11 (decide (terms11.reserve ≠ 0))) (by decide +kernel)

theorem valid15 : quote15.valid := by
  refine Or.inl ⟨caps12,terms12,stamp12,checked12,ready12,signed12,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp12 (decide (terms12.reserve ≠ 0))) (by decide +kernel)

theorem valid16 : quote16.valid := by
  refine Or.inl ⟨caps13,terms13,stamp13,checked13,ready13,signed13,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp13 (decide (terms13.reserve ≠ 0))) (by decide +kernel)

theorem valid17 : quote17.valid := by
  refine Or.inl ⟨caps14,terms14,stamp14,checked14,ready14,signed14,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp14 (decide (terms14.reserve ≠ 0))) (by decide +kernel)

theorem valid18 : quote18.valid := by
  refine Or.inl ⟨caps15,terms15,stamp15,checked15,ready15,signed15,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp15 (decide (terms15.reserve ≠ 0))) (by decide +kernel)

theorem valid19 : quote19.valid := by
  refine Or.inl ⟨caps16,terms16,stamp16,checked16,ready16,signed16,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp16 (decide (terms16.reserve ≠ 0))) (by decide +kernel)

theorem valid20 : quote20.valid := by
  refine Or.inl ⟨caps17,terms17,stamp17,checked17,ready17,signed17,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp17 (decide (terms17.reserve ≠ 0))) (by decide +kernel)

#print axioms valid20
end Erdos151.Cap21.Limit.Sorted
