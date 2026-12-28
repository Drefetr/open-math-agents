import SortedQuotes
import SortedRate012
import SortedRate013
import SortedRate014
import SortedRate015
import SortedRate016
import SortedRate017

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid39 : quote39.valid := by
  refine Or.inl ⟨caps36,terms36,stamp36,checked36,ready36,signed36,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp36 (decide (terms36.reserve ≠ 0))) (by decide +kernel)

theorem valid40 : quote40.valid := by
  refine Or.inl ⟨caps37,terms37,stamp37,checked37,ready37,signed37,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp37 (decide (terms37.reserve ≠ 0))) (by decide +kernel)

theorem valid41 : quote41.valid := by
  refine Or.inl ⟨caps38,terms38,stamp38,checked38,ready38,signed38,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp38 (decide (terms38.reserve ≠ 0))) (by decide +kernel)

theorem valid42 : quote42.valid := by
  refine Or.inl ⟨caps39,terms39,stamp39,checked39,ready39,signed39,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp39 (decide (terms39.reserve ≠ 0))) (by decide +kernel)

theorem valid43 : quote43.valid := by
  refine Or.inl ⟨caps40,terms40,stamp40,checked40,ready40,signed40,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp40 (decide (terms40.reserve ≠ 0))) (by decide +kernel)

theorem valid44 : quote44.valid := by
  refine Or.inl ⟨caps41,terms41,stamp41,checked41,ready41,signed41,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp41 (decide (terms41.reserve ≠ 0))) (by decide +kernel)

theorem valid45 : quote45.valid := by
  refine Or.inl ⟨caps42,terms42,stamp42,checked42,ready42,signed42,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp42 (decide (terms42.reserve ≠ 0))) (by decide +kernel)

theorem valid46 : quote46.valid := by
  refine Or.inl ⟨caps43,terms43,stamp43,checked43,ready43,signed43,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp43 (decide (terms43.reserve ≠ 0))) (by decide +kernel)

theorem valid47 : quote47.valid := by
  refine Or.inl ⟨caps44,terms44,stamp44,checked44,ready44,signed44,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp44 (decide (terms44.reserve ≠ 0))) (by decide +kernel)

theorem valid48 : quote48.valid := by
  refine Or.inl ⟨caps45,terms45,stamp45,checked45,ready45,signed45,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp45 (decide (terms45.reserve ≠ 0))) (by decide +kernel)

theorem valid49 : quote49.valid := by
  refine Or.inl ⟨caps46,terms46,stamp46,checked46,ready46,signed46,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp46 (decide (terms46.reserve ≠ 0))) (by decide +kernel)

theorem valid50 : quote50.valid := by
  refine Or.inl ⟨caps47,terms47,stamp47,checked47,ready47,signed47,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp47 (decide (terms47.reserve ≠ 0))) (by decide +kernel)

#print axioms valid50
end Erdos151.Cap21.Limit.Sorted
