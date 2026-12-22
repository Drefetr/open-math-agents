import Order67ThirteenHighTwelveEightTenP5SupportBudget
import Order67ThirteenHighTwelveEightTenZeroDeficit

/-! Every exterior high has at most two family contacts in the five-path model. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenP5Frame G H)

include f in
theorem exterior_family_cap (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) :
    ∀ y ∈ H \ eightTenHighs G H, bareContacts G (eightTenHighs G H) y ≤ 2 := by
  classical
  let P := eightTenHighs G H
  let v := f.vertex 1
  obtain ⟨J,hJ,hJ12,hJ6,_,hRet,hTotal,hDef⟩ := f.exact_zero_terminal ctx hH hAlpha h8
  have hvP := f.path_vertex_family 1
  have hvH := (filter_subset _ _) hvP
  obtain ⟨hEq,hOff⟩ := rank_twelve_eight_ten_zero_deficit_terminal ctx hH hAlpha hvH hJ hJ12 hJ6 hRet.ge hTotal hDef
  have hJP : (J ∩ P).card = 6 := by
    change (J ∩ H) = (J ∩ P) at hEq
    rw [← hEq,hJ6]
  have hPath := f.path_support_le_three hJ
  have hIso := card_le_card (inter_subset_right : J ∩ f.isolateSet ⊆ f.isolateSet)
  rw [f.isolate_card h8] at hIso
  have hCut := f.path_partition_count J
  change _ = (J ∩ P).card at hCut
  have hAlt := f.path_support_three_is_alternate hJ (by omega)
  have hAllI : J ∩ f.isolateSet = f.isolateSet := by
    apply eq_of_subset_of_card_le inter_subset_right
    rw [f.isolate_card h8]
    omega
  intro y hy
  have hyv : y ≠ v := fun h => (mem_sdiff.mp hy).2 (h.symm ▸ hvP)
  have hSub : P.filter (Bare G y) ⊆ J.filter (Bare G y) := by
    intro x hx
    obtain ⟨hxP,hyx⟩ := mem_filter.mp hx
    apply mem_filter.mpr ⟨?_,hyx⟩
    by_cases hxC : x ∈ f.pathSet
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hxC
      by_cases hI : 0 < i.val ∧ i.val < 4
      · exact (f.path_interior_misses_exterior hI hy (flipBare hyx)).elim
      · have hi := i.isLt
        have hEnds : i = 0 ∨ i = 4 := by
          rcases (show i.val = 0 ∨ i.val = 4 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hAltIn : f.vertex i ∈ f.alternate := by
          apply mem_map.mpr
          rcases hEnds with rfl | rfl
          · exact ⟨0,by decide,rfl⟩
          · exact ⟨4,by decide,rfl⟩
        exact (mem_inter.mp (hAlt.symm ▸ hAltIn)).1
    · have hxI : x ∈ f.isolateSet := mem_sdiff.mpr ⟨hxP,hxC⟩
      exact (mem_inter.mp (hAllI.symm ▸ hxI)).1
  have h := card_le_card hSub
  change bareContacts G P y ≤ bareContacts G J y at h
  exact h.trans (hOff y hyv)

#print axioms exterior_family_cap
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
