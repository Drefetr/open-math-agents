import SortedQuotes
import SortedRate198
import SortedRate199
import SortedRate200
import SortedRate201
import SortedRate202
import SortedRate203

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid411 : quote411.valid := by
  refine Or.inl ⟨caps408,terms408,stamp408,checked408,ready408,signed408,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp408 (decide (terms408.reserve ≠ 0))) (by decide +kernel)

theorem valid412 : quote412.valid := by
  refine Or.inl ⟨caps409,terms409,stamp409,checked409,ready409,signed409,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp409 (decide (terms409.reserve ≠ 0))) (by decide +kernel)

theorem valid413 : quote413.valid := by
  refine Or.inl ⟨caps410,terms410,stamp410,checked410,ready410,signed410,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp410 (decide (terms410.reserve ≠ 0))) (by decide +kernel)

theorem valid414 : quote414.valid := by
  refine Or.inl ⟨caps411,terms411,stamp411,checked411,ready411,signed411,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp411 (decide (terms411.reserve ≠ 0))) (by decide +kernel)

theorem valid415 : quote415.valid := by
  refine Or.inl ⟨caps412,terms412,stamp412,checked412,ready412,signed412,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp412 (decide (terms412.reserve ≠ 0))) (by decide +kernel)

theorem valid416 : quote416.valid := by
  refine Or.inl ⟨caps413,terms413,stamp413,checked413,ready413,signed413,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp413 (decide (terms413.reserve ≠ 0))) (by decide +kernel)

theorem valid417 : quote417.valid := by
  refine Or.inl ⟨caps414,terms414,stamp414,checked414,ready414,signed414,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp414 (decide (terms414.reserve ≠ 0))) (by decide +kernel)

theorem valid418 : quote418.valid := by
  refine Or.inl ⟨caps415,terms415,stamp415,checked415,ready415,signed415,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp415 (decide (terms415.reserve ≠ 0))) (by decide +kernel)

theorem valid419 : quote419.valid := by
  refine Or.inl ⟨caps416,terms416,stamp416,checked416,ready416,signed416,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp416 (decide (terms416.reserve ≠ 0))) (by decide +kernel)

theorem valid420 : quote420.valid := by
  refine Or.inl ⟨caps417,terms417,stamp417,checked417,ready417,signed417,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp417 (decide (terms417.reserve ≠ 0))) (by decide +kernel)

theorem valid421 : quote421.valid := by
  refine Or.inl ⟨caps418,terms418,stamp418,checked418,ready418,signed418,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp418 (decide (terms418.reserve ≠ 0))) (by decide +kernel)

theorem valid422 : quote422.valid := by
  refine Or.inl ⟨caps419,terms419,stamp419,checked419,ready419,signed419,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp419 (decide (terms419.reserve ≠ 0))) (by decide +kernel)

#print axioms valid422
end Erdos151.Cap21.Limit.Sorted
