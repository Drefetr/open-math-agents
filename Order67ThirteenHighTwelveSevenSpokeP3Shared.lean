import Order67ThirteenHighTwelveSevenSpokeP3TwinCounts
import Order67ThirteenHighTwelveSevenSpokeP3TerminalLabels
import Order67ThirteenHighTwelveEightTenIsolateResidualLink
import Order67ThirteenHighTwelveEightTenCycleLows

/-! A shared endpoint mate supplies the third cycle in the two-pair crossing argument. -/
namespace Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

open Classical in
theorem twin_cycle (F : SevenTenP3Frame G H k) {u : Fin 67}
    (hu : u ∈ univ.map F.isolates) (huC : (sevenTenP3IsolateClass F u).card = 2) :
    BareFourCycle G (sevenTenP3IsolateClass F u) (isolateExterior G H u) := by
  refine ⟨huC,rank_twelve_eight_ten_isolate_neighbor_pair_card (F.isolates_subset hu) (F.isolate_zero hu),?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (SixIsolateProbe.pair_outside u hy)).2
      (F.isolates_subset ((mem_filter.mp hx).1)))
  · intro x hx y hy
    exact (mem_filter.mp ((mem_filter.mp hx).2.symm ▸ hy : y ∈ isolateExterior G H x)).2

open Classical in
theorem twin_family_count_of_pair_member (F : SevenTenP3Frame G H k) {u x : Fin 67}
    (huC : (sevenTenP3IsolateClass F u).card = 2) (hx : x ∈ isolateExterior G H u) :
    2 ≤ bareContacts G (eightTenHighs G H) x := by
  rw [← huC]
  apply card_le_card
  intro t ht
  have htkey : isolateExterior G H t = isolateExterior G H u := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨F.isolates_subset (mem_filter.mp ht).1,flipBare (mem_filter.mp (htkey.symm ▸ hx)).2⟩

open Classical in
theorem shared_mate_links_residual (F : SevenTenP3Frame G H k)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {u v x y : Fin 67} (hZ : twinResidual G H u v = {x,y})
    (hx : x ∈ twinResidual G H u v)
    (hL : (H \ eightTenHighs G H).filter (Bare G (F.path 0)) = {x})
    (hTot : bareContacts G H x = 2 + bareContacts G (twinResidual G H u v) x)
    (hHigh : 2 ≤ bareContacts G H x ∧ bareContacts G H x ≤ 3) : Bare G x y ∧ PureAt G x := by
  let a := F.path 0
  have hxX := (mem_sdiff.mp hx).1
  have hAX : Bare G a x := (mem_filter.mp (hL.symm ▸ mem_singleton_self x)).2
  obtain ⟨haH,ha8,ha10⟩ := mem_filter.mp (F.path_family 0)
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hRetTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha haH ha10 ha8
  have hxJ : x ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hAX⟩,(mem_sdiff.mp hxX).1⟩)
  have hLab := rank_twelve_eight_ten_exterior_anchor_degree_two_to_four ctx hH hAlpha haH
    (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩,(mem_sdiff.mp hxX).2⟩)
    hJ hJ12 hJ6 hRet.ge hRetTot hHigh.1 (hHigh.2.trans (by decide))
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
  have hx7 : spokes G H x = 7 := by omega
  have hPos : 0 < bareContacts G (twinResidual G H u v) x := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((twinResidual G H u v).filter (Bare G x)).card from hPos)
  obtain ⟨hzM,hxz⟩ := mem_filter.mp hz
  rw [hZ,mem_insert,mem_singleton] at hzM
  have hxy : Bare G x y := (hzM.resolve_left hxz.1.ne.symm) ▸ hxz
  have hyX : y ∈ H \ eightTenHighs G H := (mem_sdiff.mp (hZ.symm ▸ mem_insert_of_mem (mem_singleton_self y)
    : y ∈ twinResidual G H u v)).1
  exact ⟨hxy,rank_twelve_ten_seven_pure_with_exterior_mate ctx hH hAlpha (mem_sdiff.mp hxX).1 hLab.1 hx7 hyX hxy⟩

#print axioms shared_mate_links_residual
end Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame
