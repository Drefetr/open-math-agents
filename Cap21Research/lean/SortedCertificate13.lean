import SortedQuotes
import SortedRate078
import SortedRate079
import SortedRate080
import SortedRate081
import SortedRate082
import SortedRate083

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid171 : quote171.valid := by
  refine Or.inl ⟨caps168,terms168,stamp168,checked168,ready168,signed168,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp168 (decide (terms168.reserve ≠ 0))) (by decide +kernel)

theorem valid172 : quote172.valid := by
  refine Or.inl ⟨caps169,terms169,stamp169,checked169,ready169,signed169,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp169 (decide (terms169.reserve ≠ 0))) (by decide +kernel)

theorem valid173 : quote173.valid := by
  refine Or.inl ⟨caps170,terms170,stamp170,checked170,ready170,signed170,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp170 (decide (terms170.reserve ≠ 0))) (by decide +kernel)

theorem valid174 : quote174.valid := by
  refine Or.inl ⟨caps171,terms171,stamp171,checked171,ready171,signed171,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp171 (decide (terms171.reserve ≠ 0))) (by decide +kernel)

theorem valid175 : quote175.valid := by
  refine Or.inl ⟨caps172,terms172,stamp172,checked172,ready172,signed172,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp172 (decide (terms172.reserve ≠ 0))) (by decide +kernel)

theorem valid176 : quote176.valid := by
  refine Or.inl ⟨caps173,terms173,stamp173,checked173,ready173,signed173,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp173 (decide (terms173.reserve ≠ 0))) (by decide +kernel)

theorem valid177 : quote177.valid := by
  refine Or.inl ⟨caps174,terms174,stamp174,checked174,ready174,signed174,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp174 (decide (terms174.reserve ≠ 0))) (by decide +kernel)

theorem valid178 : quote178.valid := by
  refine Or.inl ⟨caps175,terms175,stamp175,checked175,ready175,signed175,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp175 (decide (terms175.reserve ≠ 0))) (by decide +kernel)

theorem valid179 : quote179.valid := by
  refine Or.inl ⟨caps176,terms176,stamp176,checked176,ready176,signed176,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp176 (decide (terms176.reserve ≠ 0))) (by decide +kernel)

theorem valid180 : quote180.valid := by
  refine Or.inl ⟨caps177,terms177,stamp177,checked177,ready177,signed177,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp177 (decide (terms177.reserve ≠ 0))) (by decide +kernel)

theorem valid181 : quote181.valid := by
  refine Or.inl ⟨caps178,terms178,stamp178,checked178,ready178,signed178,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp178 (decide (terms178.reserve ≠ 0))) (by decide +kernel)

theorem valid182 : quote182.valid := by
  refine Or.inl ⟨caps179,terms179,stamp179,checked179,ready179,signed179,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp179 (decide (terms179.reserve ≠ 0))) (by decide +kernel)

#print axioms valid182
end Erdos151.Cap21.Limit.Sorted
