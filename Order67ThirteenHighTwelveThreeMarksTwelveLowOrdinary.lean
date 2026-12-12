import Order67ThirteenHighTwelveThreeMarksTwelveLow
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! The low reservoir has no ordinary contacts to the eight selected highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing (flipBare)
open TwelveHighUpper (eightTenHighs)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_all_nine_seven_ordinary_twelve_low_reservoir
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    ∃ e : Endpoint G H (ManyHigh.bareRow G x), e.J.card = 12 ∧ e.width = 8 ∧
      ∃ D : Finset (Fin 67), D ⊆ lows H ∧ 12 ≤ D.card ∧
        (∀ l ∈ D, ∀ z ∈ e.J ∩ H, ¬ G.Adj z l) ∧
        ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4 := by
  obtain ⟨e,hn,hw,_,hPool⟩ :=
    three_marks_all_nine_seven_root_twelve_low_reservoir ctx hH hAlpha hP h hm hRows hxH hx8
  let S := e.J ∩ H
  let D := (lows H).filter fun l => bareContacts G S l = 0
  have hDsub : D ⊆ lows H := filter_subset _ _
  have hDcard : 12 ≤ D.card := hPool
  have hPure (z : Fin 67) (hz : z ∈ S) : PureAt G z := by
    have hzH := (mem_inter.mp hz).2
    by_cases hz8 : spokes G H z = 8
    · intro v hzv
      by_cases hvH : v ∈ H
      · exact ((h.1 z hzH hz8).1 v hvH hzv).elim
      · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hz8 hvH hzv
    · exact three_marks_all_nine_seven_unmarked_pure ctx hH hAlpha h hm hRows hzH hz8
  have hMiss (l : Fin 67) (hl : l ∈ D) (z : Fin 67) (hz : z ∈ S) : ¬ G.Adj z l := by
    intro hzl
    have hBare : Bare G l z := flipBare (hPure z hz l hzl)
    have hPos : 0 < bareContacts G S l := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hBare⟩⟩
    have hZero := (mem_filter.mp hl).2
    omega
  have hSind : G.IsIndepSet S := by
    intro a ha b hb hab hAdj
    exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab hAdj
  have hAlphaD (T : Finset (Fin 67)) (hT : T ⊆ D) (hTind : G.IsIndepSet T) : T.card ≤ 4 := by
    have hDis : Disjoint S T := Finset.disjoint_left.mpr (fun z hzS hzT => by
      have hzH := (mem_inter.mp hzS).2
      have hzLow := hDsub (hT hzT)
      exact (mem_sdiff.mp hzLow).2 hzH)
    have hUnion : G.IsIndepSet ((S ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hAdj
      rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
      · exact hSind haS hbS hab hAdj
      · exact hMiss b (hT hbT) a haS hAdj
      · exact hMiss a (hT haT) b hbS hAdj.symm
      · exact hTind haT hbT hab hAdj
    have hCard := hUnion.card_le_indepNum
    rw [card_union_of_disjoint hDis] at hCard
    change e.width + T.card ≤ G.indepNum at hCard
    omega
  exact ⟨e,hn,hw,D,hDsub,hDcard,hMiss,hAlphaD⟩

#print axioms three_marks_all_nine_seven_ordinary_twelve_low_reservoir
end Erdos151.Order67.AfterIsolation
