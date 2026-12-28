import SortedQuotes
import SortedRate186
import SortedRate187
import SortedRate188
import SortedRate189
import SortedRate190
import SortedRate191

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid387 : quote387.valid := by
  refine Or.inl ⟨caps384,terms384,stamp384,checked384,ready384,signed384,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp384 (decide (terms384.reserve ≠ 0))) (by decide +kernel)

theorem valid388 : quote388.valid := by
  refine Or.inl ⟨caps385,terms385,stamp385,checked385,ready385,signed385,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp385 (decide (terms385.reserve ≠ 0))) (by decide +kernel)

theorem valid389 : quote389.valid := by
  refine Or.inl ⟨caps386,terms386,stamp386,checked386,ready386,signed386,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp386 (decide (terms386.reserve ≠ 0))) (by decide +kernel)

theorem valid390 : quote390.valid := by
  refine Or.inl ⟨caps387,terms387,stamp387,checked387,ready387,signed387,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp387 (decide (terms387.reserve ≠ 0))) (by decide +kernel)

theorem valid391 : quote391.valid := by
  refine Or.inl ⟨caps388,terms388,stamp388,checked388,ready388,signed388,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp388 (decide (terms388.reserve ≠ 0))) (by decide +kernel)

theorem valid392 : quote392.valid := by
  refine Or.inl ⟨caps389,terms389,stamp389,checked389,ready389,signed389,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp389 (decide (terms389.reserve ≠ 0))) (by decide +kernel)

theorem valid393 : quote393.valid := by
  refine Or.inl ⟨caps390,terms390,stamp390,checked390,ready390,signed390,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp390 (decide (terms390.reserve ≠ 0))) (by decide +kernel)

theorem valid394 : quote394.valid := by
  refine Or.inl ⟨caps391,terms391,stamp391,checked391,ready391,signed391,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp391 (decide (terms391.reserve ≠ 0))) (by decide +kernel)

theorem valid395 : quote395.valid := by
  refine Or.inl ⟨caps392,terms392,stamp392,checked392,ready392,signed392,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp392 (decide (terms392.reserve ≠ 0))) (by decide +kernel)

theorem valid396 : quote396.valid := by
  refine Or.inl ⟨caps393,terms393,stamp393,checked393,ready393,signed393,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp393 (decide (terms393.reserve ≠ 0))) (by decide +kernel)

theorem valid397 : quote397.valid := by
  refine Or.inl ⟨caps394,terms394,stamp394,checked394,ready394,signed394,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp394 (decide (terms394.reserve ≠ 0))) (by decide +kernel)

theorem valid398 : quote398.valid := by
  refine Or.inl ⟨caps395,terms395,stamp395,checked395,ready395,signed395,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp395 (decide (terms395.reserve ≠ 0))) (by decide +kernel)

#print axioms valid398
end Erdos151.Cap21.Limit.Sorted
