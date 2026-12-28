import SortedQuotes
import SortedRate120
import SortedRate121
import SortedRate122
import SortedRate123
import SortedRate124
import SortedRate125

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Maximum

theorem valid255 : quote255.valid := by
  refine Or.inl ⟨caps252,terms252,stamp252,checked252,ready252,signed252,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp252 (decide (terms252.reserve ≠ 0))) (by decide +kernel)

theorem valid256 : quote256.valid := by
  refine Or.inl ⟨caps253,terms253,stamp253,checked253,ready253,signed253,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp253 (decide (terms253.reserve ≠ 0))) (by decide +kernel)

theorem valid257 : quote257.valid := by
  refine Or.inl ⟨caps254,terms254,stamp254,checked254,ready254,signed254,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp254 (decide (terms254.reserve ≠ 0))) (by decide +kernel)

theorem valid258 : quote258.valid := by
  refine Or.inl ⟨caps255,terms255,stamp255,checked255,ready255,signed255,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp255 (decide (terms255.reserve ≠ 0))) (by decide +kernel)

theorem valid259 : quote259.valid := by
  refine Or.inl ⟨caps256,terms256,stamp256,checked256,ready256,signed256,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp256 (decide (terms256.reserve ≠ 0))) (by decide +kernel)

theorem valid260 : quote260.valid := by
  refine Or.inl ⟨caps257,terms257,stamp257,checked257,ready257,signed257,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp257 (decide (terms257.reserve ≠ 0))) (by decide +kernel)

theorem valid261 : quote261.valid := by
  refine Or.inl ⟨caps258,terms258,stamp258,checked258,ready258,signed258,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp258 (decide (terms258.reserve ≠ 0))) (by decide +kernel)

theorem valid262 : quote262.valid := by
  refine Or.inl ⟨caps259,terms259,stamp259,checked259,ready259,signed259,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp259 (decide (terms259.reserve ≠ 0))) (by decide +kernel)

theorem valid263 : quote263.valid := by
  refine Or.inl ⟨caps260,terms260,stamp260,checked260,ready260,signed260,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp260 (decide (terms260.reserve ≠ 0))) (by decide +kernel)

theorem valid264 : quote264.valid := by
  refine Or.inl ⟨caps261,terms261,stamp261,checked261,ready261,signed261,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp261 (decide (terms261.reserve ≠ 0))) (by decide +kernel)

theorem valid265 : quote265.valid := by
  refine Or.inl ⟨caps262,terms262,stamp262,checked262,ready262,signed262,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp262 (decide (terms262.reserve ≠ 0))) (by decide +kernel)

theorem valid266 : quote266.valid := by
  refine Or.inl ⟨caps263,terms263,stamp263,checked263,ready263,signed263,?_⟩
  change Quote.mk _ _ _ = Quote.mk _ _ _
  exact congrArg (fun a => Quote.mk a stamp263 (decide (terms263.reserve ≠ 0))) (by decide +kernel)

#print axioms valid266
end Erdos151.Cap21.Limit.Sorted
