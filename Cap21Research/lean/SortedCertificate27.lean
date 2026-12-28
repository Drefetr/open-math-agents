import SortedQuotes
import SortedRate162
import SortedRate163
import SortedRate164
import SortedRate165
import SortedRate166
import SortedRate167

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid339 : quote339.valid := by
  refine Or.inl ⟨caps336,terms336,stamp336,checked336,ready336,signed336,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp336 (decide (terms336.reserve ≠ 0))) (by decide +kernel)

theorem valid340 : quote340.valid := by
  refine Or.inl ⟨caps337,terms337,stamp337,checked337,ready337,signed337,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp337 (decide (terms337.reserve ≠ 0))) (by decide +kernel)

theorem valid341 : quote341.valid := by
  refine Or.inl ⟨caps338,terms338,stamp338,checked338,ready338,signed338,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp338 (decide (terms338.reserve ≠ 0))) (by decide +kernel)

theorem valid342 : quote342.valid := by
  refine Or.inl ⟨caps339,terms339,stamp339,checked339,ready339,signed339,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp339 (decide (terms339.reserve ≠ 0))) (by decide +kernel)

theorem valid343 : quote343.valid := by
  refine Or.inl ⟨caps340,terms340,stamp340,checked340,ready340,signed340,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp340 (decide (terms340.reserve ≠ 0))) (by decide +kernel)

theorem valid344 : quote344.valid := by
  refine Or.inl ⟨caps341,terms341,stamp341,checked341,ready341,signed341,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp341 (decide (terms341.reserve ≠ 0))) (by decide +kernel)

theorem valid345 : quote345.valid := by
  refine Or.inl ⟨caps342,terms342,stamp342,checked342,ready342,signed342,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp342 (decide (terms342.reserve ≠ 0))) (by decide +kernel)

theorem valid346 : quote346.valid := by
  refine Or.inl ⟨caps343,terms343,stamp343,checked343,ready343,signed343,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp343 (decide (terms343.reserve ≠ 0))) (by decide +kernel)

theorem valid347 : quote347.valid := by
  refine Or.inl ⟨caps344,terms344,stamp344,checked344,ready344,signed344,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp344 (decide (terms344.reserve ≠ 0))) (by decide +kernel)

theorem valid348 : quote348.valid := by
  refine Or.inl ⟨caps345,terms345,stamp345,checked345,ready345,signed345,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp345 (decide (terms345.reserve ≠ 0))) (by decide +kernel)

theorem valid349 : quote349.valid := by
  refine Or.inl ⟨caps346,terms346,stamp346,checked346,ready346,signed346,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp346 (decide (terms346.reserve ≠ 0))) (by decide +kernel)

theorem valid350 : quote350.valid := by
  refine Or.inl ⟨caps347,terms347,stamp347,checked347,ready347,signed347,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp347 (decide (terms347.reserve ≠ 0))) (by decide +kernel)

#print axioms valid350
end Erdos151.Cap21.Limit.Sorted
