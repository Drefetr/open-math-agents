import Order67ThirteenHighTwelveEightTenP5PathCrossings
import Order67ThirteenHighTwelveEightTenFiveChain
import Order67ThirteenHighTwelveSevenSpokeFourProfiles

/-! In the five-path shape, an isolate terminal again selects the alternating triple. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem five_path_two_isolates_impossible (f : EightTenP5Frame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP7 : (eightTenHighs G H).card = 7) : False := by
  let P := eightTenHighs G H
  let I := f.isolateSet
  have hPH : P ⊆ H := filter_subset _ _
  have hI2 : I.card = 2 := by
    change (P \ univ.map f.vertex).card = 2
    rw [card_sdiff_of_subset f.path_subset,hP7,card_map,card_univ,Fintype.card_fin]
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [hI2]; decide : 0 < I.card)
  have huP := (mem_sdiff.mp hu).1
  obtain ⟨J,hJ,_,_,hJ4,hRow,hRet,_,_,_,hSix,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha huP (f.isolates u hu)
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hSmall : J ∩ I ⊆ I.erase u := fun _ hx => mem_erase.mpr
    ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hI1 := card_le_card hSmall
  rw [card_erase_of_mem hu,hI2] at hI1
  have hCut := f.path_partition_count J
  change (J ∩ f.pathSet).card + (J ∩ I).card = (J ∩ P).card at hCut
  change (J ∩ P).card = 4 at hJ4
  have hAlt := f.path_support_three_is_alternate hJ (by omega : 3 ≤ (J ∩ f.pathSet).card)
  have hAltJ : f.alternate ⊆ J := fun _ h => (mem_inter.mp (hAlt.symm ▸ h)).1
  let Q := (H \ P).filter (Bare G u)
  have hQX : Q ⊆ H \ P := filter_subset _ _
  have hQ2 : Q.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card huP (f.isolates u hu)
  have hRowQ : (J ∩ H) \ P = Q := hRow
  have hQJ : Q ⊆ J := fun _ h => (mem_inter.mp (mem_sdiff.mp (hRowQ.symm ▸ h)).1).1
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp hQ2
  have ha : a ∈ Q := by rw [hAB]; exact mem_insert_self _ _
  have hb : b ∈ Q := by rw [hAB]; simp
  have hNe (i : Fin 5) (y : Fin 67) (hy : y ∈ Q) : f.vertex i ≠ y :=
    fun h => (mem_sdiff.mp (hQX hy)).2 (h ▸ f.path_vertex_family i)
  have hPure (i : Fin 5) : PureAt G (f.vertex i) := by
    obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp (f.path_vertex_family i)
    exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
  have hMiss (i : Fin 5) (y : Fin 67) (hy : y ∈ Q) : ¬ G.Adj (f.vertex i) y := by
    intro hxy
    by_cases hi : i ∈ ({0,2,4} : Finset (Fin 5))
    · exact hJ (hAltJ (mem_map.mpr ⟨i,hi,rfl⟩)) (hQJ hy) (hNe i y hy) hxy
    · have hInt : 0 < i.val ∧ i.val < 4 := by fin_cases i <;> simp_all
      exact f.path_interior_misses_exterior hInt (hQX hy) (hPure i y hxy)
  obtain ⟨huH,hu8,_⟩ := mem_filter.mp huP
  have hCross (i : Fin 5) : ∃ l ∈ bareRow G u \ H, Bare G (f.vertex i) l := by
    obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha huH hu8
      (mem_sdiff.mp (hQX ha)).1 (mem_sdiff.mp (hQX hb)).1 (hPH (f.path_vertex_family i)) hab
      (hNe i a ha) (hNe i b hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hMiss i a ha) (hMiss i b hb)
    exact ⟨l,hl,hPure i l hxl⟩
  refine rank_twelve_eight_spokes_five_high_chain_impossible huH hu8 hSix f.vertex
    (fun i => hPH (f.path_vertex_family i)) ?_ ?_ hCross hAltJ hOff
  · intro i he
    exact (mem_sdiff.mp hu).2 (mem_map.mpr ⟨i,mem_univ _,he⟩)
  · intro i j he
    have hij : i < j := by change i.val < j.val; omega
    exact (f.path_edges i j hij).mpr he

#print axioms five_path_two_isolates_impossible
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
