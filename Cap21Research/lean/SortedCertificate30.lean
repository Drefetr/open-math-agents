import SortedQuotes
import SortedRate180
import SortedRate181
import SortedRate182
import SortedRate183
import SortedRate184
import SortedRate185

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid375 : quote375.valid := by
  refine Or.inl ⟨caps372,terms372,stamp372,checked372,ready372,signed372,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp372 (decide (terms372.reserve ≠ 0))) (by decide +kernel)

theorem valid376 : quote376.valid := by
  refine Or.inl ⟨caps373,terms373,stamp373,checked373,ready373,signed373,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp373 (decide (terms373.reserve ≠ 0))) (by decide +kernel)

theorem valid377 : quote377.valid := by
  refine Or.inl ⟨caps374,terms374,stamp374,checked374,ready374,signed374,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp374 (decide (terms374.reserve ≠ 0))) (by decide +kernel)

theorem valid378 : quote378.valid := by
  refine Or.inl ⟨caps375,terms375,stamp375,checked375,ready375,signed375,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp375 (decide (terms375.reserve ≠ 0))) (by decide +kernel)

theorem valid379 : quote379.valid := by
  refine Or.inl ⟨caps376,terms376,stamp376,checked376,ready376,signed376,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp376 (decide (terms376.reserve ≠ 0))) (by decide +kernel)

theorem valid380 : quote380.valid := by
  refine Or.inl ⟨caps377,terms377,stamp377,checked377,ready377,signed377,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp377 (decide (terms377.reserve ≠ 0))) (by decide +kernel)

theorem valid381 : quote381.valid := by
  refine Or.inl ⟨caps378,terms378,stamp378,checked378,ready378,signed378,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp378 (decide (terms378.reserve ≠ 0))) (by decide +kernel)

theorem valid382 : quote382.valid := by
  refine Or.inl ⟨caps379,terms379,stamp379,checked379,ready379,signed379,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp379 (decide (terms379.reserve ≠ 0))) (by decide +kernel)

theorem valid383 : quote383.valid := by
  refine Or.inl ⟨caps380,terms380,stamp380,checked380,ready380,signed380,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp380 (decide (terms380.reserve ≠ 0))) (by decide +kernel)

theorem valid384 : quote384.valid := by
  refine Or.inl ⟨caps381,terms381,stamp381,checked381,ready381,signed381,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp381 (decide (terms381.reserve ≠ 0))) (by decide +kernel)

theorem valid385 : quote385.valid := by
  refine Or.inl ⟨caps382,terms382,stamp382,checked382,ready382,signed382,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp382 (decide (terms382.reserve ≠ 0))) (by decide +kernel)

theorem valid386 : quote386.valid := by
  refine Or.inl ⟨caps383,terms383,stamp383,checked383,ready383,signed383,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp383 (decide (terms383.reserve ≠ 0))) (by decide +kernel)

#print axioms valid386
end Erdos151.Cap21.Limit.Sorted
