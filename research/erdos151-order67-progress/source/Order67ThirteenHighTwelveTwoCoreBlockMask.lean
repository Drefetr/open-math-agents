import Order67ThirteenHighTwelveTwoCoreRowCoverage

import Order67ThirteenHighTwelveTwoCoreTraceData

/-! Four sorted row blocks give the canonical two-core mask function. -/
namespace Erdos151.Order67.RankTwelveSupport
open MaximumCutTerra

theorem two_core_blocks_to_code_mask (m : Fin 11 → Nat) (c0 c1 c2 c3 : Nat)
    (hc : c0+c1+c2+c3=11) (hrows : List.ofFn m = twoCoreBlocks c0 c1 c2 c3) :
    ∀ j, m j = twoCodeMask c3 c1 c2 j.val := by
  intro j
  have hi := congrArg (fun l : List Nat => l[j.val]?) hrows
  have hj : j.val < 11 := j.isLt
  have hc0 : 11-(c3+c1+c2)=c0 := by omega
  simp only [List.getElem?_ofFn, if_pos hj] at hi
  simp only [twoCoreBlocks, List.getElem?_append, List.length_append, List.length_replicate,
    List.getElem?_replicate] at hi
  simp only [twoCodeMask,hc0]
  split_ifs at hi ⊢ <;> simp_all <;> omega

#print axioms two_core_blocks_to_code_mask
end Erdos151.Order67.RankTwelveSupport
