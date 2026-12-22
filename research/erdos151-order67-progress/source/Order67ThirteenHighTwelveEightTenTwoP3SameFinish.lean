import Order67ThirteenHighTwelveEightTenTwoP3SameLeafRows

/-! A shared isolate pair forces a low to see the four selected path leaves. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H}

theorem same_isolate_pair_impossible (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v : Fin 67} (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet)
    (huv : u ≠ v) (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v) : False := by
  classical
  obtain ⟨K⟩ := f.isolate_probe_exists ctx hH hAlpha hu
  obtain ⟨s⟩ := same_pair_shape_exists t ctx hH hAlpha h8 hu hv huv hA hEq K
  obtain ⟨a,ha,hRegA⟩ := f.regular_leaf_exists t ctx hH hAlpha h8 0
  obtain ⟨b,hb,hRegB⟩ := f.regular_leaf_exists t ctx hH hAlpha h8 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have haLeaf := f.leaves_lookup 0 a ha
  have hbLeaf := f.leaves_lookup 1 b hb
  have hbT : f.path 1 b ∈ f.isolateSet ∪ f.leaves 1 := mem_union_right _ hbLeaf
  obtain ⟨l,hl,hbl⟩ := s.leaf_target_crossings t ctx hH hAlpha h8 hA hEq h01 a ha (f.path 1 b) hbT
  have hla := (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hlB : l ∈ bareRow G (f.path 1 b) \ H := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hbl⟩,(mem_sdiff.mp hl).2⟩
  have hL1 := s.leaf_low_profile t ctx hH hAlpha h8 hu hv huv hA hEq K h01 a ha hRegA hl ⟨f.path 1 b,hbLeaf,hbl⟩
  have hL0 := s.leaf_low_profile t ctx hH hAlpha h8 hu hv huv hA hEq K h01.symm b hb hRegB hlB ⟨f.path 0 a,haLeaf,hla⟩
  have hSel := (f.isolate_family_support ctx hH hAlpha hu hv huv hA K.indep K.omits K.four K.row K.columns).1 hEq
  have hSub : f.allLeaves ⊆ K.anchors.filter (Bare G l) := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact mem_filter.mpr ⟨(mem_inter.mp ((hSel.2 0).symm ▸ hw)).1,flipBare (hL0 w hw)⟩
    · exact mem_filter.mpr ⟨(mem_inter.mp ((hSel.2 1).symm ▸ hw)).1,flipBare (hL1 w hw)⟩
  have hLower := card_le_card hSub
  rw [f.all_leaves_card] at hLower
  change 4 ≤ bareContacts G K.anchors l at hLower
  have huH : u ∈ H := (filter_subset _ _) (mem_sdiff.mp hu).1
  have hlU : l ≠ u := fun h => (mem_sdiff.mp hl).2 (h.symm ▸ huH)
  have hUpper := K.off l hlU
  omega

#print axioms same_isolate_pair_impossible
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
