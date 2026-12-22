import Order67ThirteenHighTenTopScoreSecondTen

/-! Actual nine-vertex starting probes for the exterior histogram at a grade-ten pivot. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem exterior_nine_start {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {y : Fin 67}
    (caseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card=9 ∧ (I∩H).card≤2 ∧
      bareRow G y ⊆ I ∧ ∀ z∈I, G.Adj y z := by
  classical
  have cut := (ManyHigh.bare_row_cut (G:=G) (H:=H) y).1
  rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2] at cut
  change bareContacts G H y + bareContacts G (lows H) y = bareDegree G y at cut
  have pick : ∃ T : Finset (Fin 67), T ⊆ nonbareOrdinary G y ∧ G.IsIndepSet T ∧
      bareDegree G y+T.card=9 ∧ bareContacts G H y+(T∩H).card≤2 := by
    rcases caseY with ⟨hd,hg⟩ | ⟨hd,hg,hl⟩ | ⟨hd,hg,hl⟩
    · exact ⟨∅,empty_subset _,by simp,by simp [hg],by simp [hd]⟩
    · have hsome : ∃ z ∈ lows H, G.Adj y z ∧ ¬ Bare G y z := by
        by_contra! h
        have hSub : (lows H).filter (G.Adj y) ⊆ (lows H).filter (Bare G y) := by
          intro z hz
          obtain ⟨hz,hzA⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨hz,h z hz hzA⟩
        have hle := card_le_card hSub
        change ordinaryContacts G (lows H) y ≤ bareContacts G (lows H) y at hle
        omega
      obtain ⟨z,hz,he,hnb⟩ := hsome
      have hzH := (mem_sdiff.mp hz).2
      exact ⟨{z},singleton_subset_iff.mpr (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hnb⟩),
        by simp,by simp [hg],by simp [hd,hzH]⟩
    · have impure : ¬ PureAt G y := by
        intro h
        have heq : (lows H).filter (G.Adj y) = (lows H).filter (Bare G y) := by
          ext z
          simp only [mem_filter]
          exact ⟨fun h' => ⟨h'.1,h z h'.2⟩,fun h' => ⟨h'.1,h'.2.1⟩⟩
        have he : ordinaryContacts G (lows H) y = bareContacts G (lows H) y := congrArg card heq
        have hp : purity G y=1 := if_pos h
        omega
      unfold PureAt at impure
      push_neg at impure
      obtain ⟨z,he,hnb⟩ := impure
      have Hcard := card_le_card (show ({z} : Finset (Fin 67)) ∩ H ⊆ {z} from inter_subset_left)
      have h1 : ({z} : Finset (Fin 67)).card=1 := card_singleton _
      exact ⟨{z},singleton_subset_iff.mpr (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hnb⟩),
        by simp,by simp [hg],by omega⟩
  obtain ⟨T,hT,hi,h9,hh⟩ := pick
  obtain ⟨hI,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hi hT
  refine ⟨bareRow G y ∪ T,hI,?_,?_,subset_union_left,?_⟩
  · rwa [card_union_of_disjoint hDis,TwelveHighUpper.bare_row_card]
  · rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (by rwa [(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2])
  · intro z hz
    rcases mem_union.mp hz with h | h
    · exact (mem_filter.mp h).2.1
    · exact (G.mem_neighborFinset _ _).mp (mem_filter.mp (hT h)).1

#print axioms exterior_nine_start
end Erdos151.Order67.RankTenJoint