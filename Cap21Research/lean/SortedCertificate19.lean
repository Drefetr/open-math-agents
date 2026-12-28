import SortedQuotes
import SortedRate114
import SortedRate115
import SortedRate116
import SortedRate117
import SortedRate118
import SortedRate119

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid243 : quote243.valid := by
  refine Or.inl ⟨caps240,terms240,stamp240,checked240,ready240,signed240,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp240 (decide (terms240.reserve ≠ 0))) (by decide +kernel)

theorem valid244 : quote244.valid := by
  refine Or.inl ⟨caps241,terms241,stamp241,checked241,ready241,signed241,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp241 (decide (terms241.reserve ≠ 0))) (by decide +kernel)

theorem valid245 : quote245.valid := by
  refine Or.inl ⟨caps242,terms242,stamp242,checked242,ready242,signed242,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp242 (decide (terms242.reserve ≠ 0))) (by decide +kernel)

theorem valid246 : quote246.valid := by
  refine Or.inl ⟨caps243,terms243,stamp243,checked243,ready243,signed243,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp243 (decide (terms243.reserve ≠ 0))) (by decide +kernel)

theorem valid247 : quote247.valid := by
  refine Or.inl ⟨caps244,terms244,stamp244,checked244,ready244,signed244,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp244 (decide (terms244.reserve ≠ 0))) (by decide +kernel)

theorem valid248 : quote248.valid := by
  refine Or.inl ⟨caps245,terms245,stamp245,checked245,ready245,signed245,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp245 (decide (terms245.reserve ≠ 0))) (by decide +kernel)

theorem valid249 : quote249.valid := by
  refine Or.inl ⟨caps246,terms246,stamp246,checked246,ready246,signed246,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp246 (decide (terms246.reserve ≠ 0))) (by decide +kernel)

theorem valid250 : quote250.valid := by
  refine Or.inl ⟨caps247,terms247,stamp247,checked247,ready247,signed247,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp247 (decide (terms247.reserve ≠ 0))) (by decide +kernel)

theorem valid251 : quote251.valid := by
  refine Or.inl ⟨caps248,terms248,stamp248,checked248,ready248,signed248,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp248 (decide (terms248.reserve ≠ 0))) (by decide +kernel)

theorem valid252 : quote252.valid := by
  refine Or.inl ⟨caps249,terms249,stamp249,checked249,ready249,signed249,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp249 (decide (terms249.reserve ≠ 0))) (by decide +kernel)

theorem valid253 : quote253.valid := by
  refine Or.inl ⟨caps250,terms250,stamp250,checked250,ready250,signed250,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp250 (decide (terms250.reserve ≠ 0))) (by decide +kernel)

theorem valid254 : quote254.valid := by
  refine Or.inl ⟨caps251,terms251,stamp251,checked251,ready251,signed251,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp251 (decide (terms251.reserve ≠ 0))) (by decide +kernel)

#print axioms valid254
end Erdos151.Cap21.Limit.Sorted
