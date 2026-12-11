import Order67ThirteenHighTwelveSevenSpokeTwoP3Supports
import Order67ThirteenHighTwelveEightTenRegularTerminal

/-! The exclusive-low supply forces a deficit-one terminal at a path center. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

open Classical in
theorem one_isolate_middle_deficit_one (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP7 : (eightTenHighs G H).card = 7) :
    ∃ i : Fin 2, t.deficit ⟨f.middle i,f.path_vertex_family i 1⟩ = 1 := by
  let P := eightTenHighs G H
  let L := P.biUnion (exclusiveLows G H)
  have hPH : P ⊆ H := filter_subset _ _
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [f.one_isolate_card hP7]; decide : 0 < f.isolateSet.card)
  obtain ⟨J,hJ,hJ12,hJ6,hJ4,_,_,_,_,_,_,_⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha (mem_sdiff.mp hu).1 (f.isolates u hu)
  have hUpper := rank_twelve_eight_ten_family_coverage ctx hJ hJ12 hJ6
  change L.card ≤ 33 + 2 * (J ∩ P).card at hUpper
  change (J ∩ P).card = 4 at hJ4
  have hSupply := t.family_supply ctx hH hAlpha
  change 4 * P.card + (∑ x : P, t.deficit x) ≤ L.card at hSupply
  rw [show P.card = 7 from hP7] at hSupply
  have hLt : ∃ x : P, t.deficit x < 2 := by
    by_contra! h
    have hSum := sum_le_sum (s := (univ : Finset P)) (f := fun _ => (2 : ℕ))
      (g := t.deficit) (fun x _ => h x)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe,hP7] at hSum
    change 14 ≤ ∑ x : P, t.deficit x at hSum
    omega
  obtain ⟨x,hx⟩ := hLt
  obtain ⟨hOut,hCount,_⟩ := t.row_deficit_budget ctx hH hAlpha x
  have hFam := f.one_isolate_family_cap hP7 (t.indep x)
  have hD1 : t.deficit x = 1 := by omega
  have hxPath : x.val ∈ f.pathSet 0 ∪ f.pathSet 1 := by
    by_contra hn
    have hIso : x.val ∈ f.isolateSet := mem_sdiff.mpr ⟨x.property,hn⟩
    have hZero := f.isolates x.val hIso
    have hTwo := family_degree_cut x.property
    omega
  have hMid (i : Fin 2) (hi : x.val ∈ f.pathSet i) : x.val = f.middle i := by
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    by_cases h : a = 1
    · exact ha.symm.trans (congrArg (f.path i) h)
    · have hEdge := (f.path_adjacency i a 1).mpr (Or.inr ⟨h,rfl⟩)
      have hAdj : Bare G x.val (f.middle i) := ha ▸ hEdge
      have hIn : f.middle i ∈ t.anchors x := t.keep x
        (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hAdj⟩,hPH (f.path_vertex_family i 1)⟩)
      have hCap := f.one_isolate_selected_middle_cap hP7 (t.indep x) hIn
      omega
  have hFind : ∃ i : Fin 2, x.val = f.middle i := (mem_union.mp hxPath).elim
    (fun h => ⟨0,hMid 0 h⟩) (fun h => ⟨1,hMid 1 h⟩)
  obtain ⟨i,hi⟩ := hFind
  exact ⟨i,(congrArg t.deficit (Subtype.ext hi)).symm.trans hD1⟩

#print axioms one_isolate_middle_deficit_one
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
