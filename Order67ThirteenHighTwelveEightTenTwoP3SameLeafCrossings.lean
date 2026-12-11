import Order67ThirteenHighTwelveEightTenTwoP3SameCycleCrossings

/-! Each regular leaf's low row meets both isolates and the opposite leaves. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H} {u : Fin 67}

theorem SamePairShape.leaf_target_crossings {v : Fin 67} (s : SamePairShape f u) (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8)
    (hA : f.isolateSet = {u,v}) (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    {i j : Fin 2} (hij : i ≠ j) (a : Fin 3) (ha : a ≠ 1) :
    ∀ x ∈ f.isolateSet ∪ f.leaves j, ∃ l ∈ bareRow G (f.path i a) \ H, Bare G x l := by
  classical
  let P := eightTenHighs G H
  let w := f.path i a
  let b := f.middle i
  let c := s.side i
  let T := f.isolateSet ∪ f.leaves j
  have hPH : P ⊆ H := filter_subset _ _
  have hbP := f.path_vertex_family i 1
  have hbIn : b ∈ f.pathSet i := mem_map.mpr ⟨1,mem_univ _,rfl⟩
  have hcX := s.side_outside i
  have hT : T ⊆ P := union_subset sdiff_subset ((f.leaves_subset j).trans (f.path_subset j))
  have hbMiss : b ∉ T := by
    intro h
    rcases mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp (f.path_disjoint_isolates i) hbIn h
    · exact Finset.disjoint_left.mp (f.disjoint_path_sets hij) hbIn (f.leaves_subset j h)
  have hbc : b ≠ c := by
    intro h
    apply (mem_sdiff.mp hcX).2
    change c ∈ P
    exact h ▸ (show b ∈ P from hbP)
  have hwb := (f.path_adjacency i a 1).mpr (Or.inr ⟨ha,rfl⟩)
  have hwc := f.path_single_mate_sees_leaves (s.side_rows i) w (f.leaves_lookup i a ha)
  obtain ⟨hwH,hw8,_⟩ := mem_filter.mp (f.path_vertex_family i a)
  have hPure (x : Fin 67) (hx : x ∈ T) : PureAt G x := by
    obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp (hT hx)
    exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
  have hMissB (x : Fin 67) (hx : x ∈ T) : ¬ G.Adj x b := by
    intro hxb
    have h := hPure x hx b hxb
    rcases mem_union.mp hx with hA | hL
    · have hN := f.isolates x hA
      have hp := card_pos.mpr (show (P.filter (Bare G x)).Nonempty from ⟨b,mem_filter.mpr ⟨hbP,h⟩⟩)
      change 0 < bareContacts G P x at hp
      exact (Nat.ne_of_gt hp) hN
    · obtain ⟨l,_,rfl⟩ := mem_map.mp hL
      exact f.separated j i hij.symm l 1 h
  have hMissC (x : Fin 67) (hx : x ∈ T) : ¬ G.Adj x c := by
    intro hxc
    have h := hPure x hx c hxc
    rcases mem_union.mp hx with hxA | hxL
    · rw [hA,mem_insert,mem_singleton] at hxA
      have hR : c ∈ exteriorRow (G := G) (H := H) x := mem_filter.mpr ⟨hcX,h⟩
      rcases hxA with rfl | rfl
      · exact s.avoid_pair i hR
      · exact s.avoid_pair i (hEq.symm ▸ hR)
    · have hcM : c ∈ f.pathMates i := by change s.side i ∈ f.pathMates i; rw [s.side_rows]; exact mem_singleton_self _
      have hcN : c ∈ f.pathMates j := mem_filter.mpr ⟨hcX,x,hxL,h⟩
      exact Finset.disjoint_left.mp (f.path_mates_disjoint t ctx hH hAlpha h8 hij) hcM hcN
  intro x hx
  have hxb : x ≠ b := fun h => hbMiss (h ▸ hx)
  have hxc : x ≠ c := by
    intro h
    apply (mem_sdiff.mp hcX).2
    change c ∈ P
    exact h ▸ hT hx
  obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha hwH hw8
    (hPH hbP) (mem_sdiff.mp hcX).1 (hPH (hT hx)) hbc hxb hxc hwb hwc (hMissB x hx) (hMissC x hx)
  exact ⟨l,hl,hPure x hx l hxl⟩

#print axioms SamePairShape.leaf_target_crossings
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
