import Order67ThirteenHighTwelveSevenSpokeTwoP3Exterior
import Order67ThirteenHighTwelveEightTenIsolateResidualLink

/-! The two actual terminals overfill a column adjacent to their exterior anchor. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem two_three_paths_one_isolate_impossible (f : EightTenTwoP3Frame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP7 : (eightTenHighs G H).card = 7) : False := by
  let P := eightTenHighs G H
  let X := H \ P
  obtain ⟨u,hu⟩ := card_eq_one.mp (f.one_isolate_card hP7)
  have huIso : u ∈ f.isolateSet := hu.symm ▸ mem_singleton_self u
  have huP := (mem_sdiff.mp huIso).1
  have huZero := f.isolates u huIso
  obtain ⟨t⟩ := EightTenTerminalFamily.exists_family ctx hH hAlpha
  obtain ⟨i,w,hwX,hwJ,hExpose,hw3,hWbare,hOff⟩ := f.one_isolate_regular_exterior t ctx hH hAlpha hP7
  let J := t.anchors ⟨f.middle i,f.path_vertex_family i 1⟩
  change w ∈ J at hwJ
  change J ∩ P = f.exposeSet at hExpose
  change ∀ x ≠ f.middle i, bareContacts G J x ≤ 2 at hOff
  obtain ⟨K,hK,_,hK6,hK4,hRow,hRet,_,hGrade,hSp,_,hKoff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha huP huZero
  have hCols := rank_twelve_eight_ten_isolate_columns hH huP huZero hK hK6 hRow hRet hGrade hSp hKoff
  have huK := omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) u)
  have hKLeaves := f.one_isolate_omits_isolate_support hu hK huK hK4
  let Q := X.filter (Bare G u)
  have hRowQ : (K ∩ H) \ P = Q := hRow
  have hQ2 : Q.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card huP huZero
  have hLink : ∀ x ∈ Q, Bare G x w :=
    rank_twelve_eight_ten_isolate_residual_link ctx hH hAlpha huP huZero hwX
      (fun h => hWbare u huP (flipBare h)) hWbare
  let N := H.filter (Bare G w)
  have hN3 : N.card = 3 := hw3
  have hQN : Q ⊆ N := fun x hx =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,flipBare (hLink x hx)⟩
  have hPos : 0 < (N \ Q).card := by rw [card_sdiff_of_subset hQN,hN3,hQ2] <;> decide
  obtain ⟨y,hy⟩ := card_pos.mp hPos
  obtain ⟨hyN,hyQ⟩ := mem_sdiff.mp hy
  obtain ⟨hyH,hwy⟩ := mem_filter.mp hyN
  have hyP : y ∉ P := fun h => hWbare y h hwy
  have hyK : y ∉ K := fun h => hyQ (hRowQ ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hyH⟩,hyP⟩)
  let A := (K ∩ H).filter (Bare G y)
  have hA : A.card = 2 := hCols y (mem_sdiff.mpr ⟨hyH,hyK⟩)
  have hAJ : A ⊆ J.filter (Bare G y) := by
    intro x hx
    obtain ⟨hxK,hyx⟩ := mem_filter.mp hx
    have hxP : x ∈ P := by
      by_contra h
      have hxQ : x ∈ Q := hRowQ ▸ mem_sdiff.mpr ⟨hxK,h⟩
      exact hwy.2 ⟨x,(hLink x hxQ).1,hyx.1.symm⟩
    have hxL : x ∈ f.allLeaves := hKLeaves ▸ mem_inter.mpr ⟨(mem_inter.mp hxK).1,hxP⟩
    have hxE : x ∈ f.exposeSet := mem_union_left _ hxL
    exact mem_filter.mpr ⟨(mem_inter.mp (hExpose.symm ▸ hxE)).1,hyx⟩
  have hwNot : w ∉ A := by
    intro h
    have hwK := (mem_filter.mp h).1
    have hwQ : w ∈ Q := hRowQ ▸ mem_sdiff.mpr ⟨hwK,(mem_sdiff.mp hwX).2⟩
    exact hWbare u huP (flipBare (mem_filter.mp hwQ).2)
  have hThree := card_le_card (insert_subset (mem_filter.mpr ⟨hwJ,flipBare hwy⟩) hAJ)
  rw [card_insert_of_notMem hwNot,hA] at hThree
  have hNe : y ≠ f.middle i := fun h => hyP (h.symm ▸ f.path_vertex_family i 1)
  exact (by decide : ¬ 3 ≤ 2) (hThree.trans (hOff y hNe))

#print axioms two_three_paths_one_isolate_impossible
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
