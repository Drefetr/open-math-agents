import Order67ThirteenHighTwelveLeafCorePureLeaf
import Order67ThirteenHighTwelveTwoMarksNineSevenLowPure
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! Eleven unmarked highs of bare high degree at most two permit at most five selected nines. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem two_mark_degree_two_independent_nines {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z=8)).card=2)
    (hD : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2) (hi : G.IsIndepSet J) :
    ((J ∩ H).filter (fun z => bareDegree G z=9)).card ≤ 5 := by
  let A := (J ∩ H).filter (fun z => bareDegree G z=9)
  let M := H.filter (fun z => spokes G H z=8)
  let U := H \ M
  let O := U \ A
  have hu : U.card=11 := by
    change (H \ M).card=11
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show M.card=2 from hm]
  have hzA (z : Fin 67) (hz : z ∈ A) : z ∈ U ∧ z ∈ J ∧ bareContacts G H z=2 := by
    obtain ⟨hzJH,hz9⟩ := mem_filter.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzJH
    have hOff : spokes G H z ≠ 8 := fun hh => (by omega : bareDegree G z ≠ 8) (marked_grade h z hzH hh)
    have hd := hD z hzH hOff
    have hs := ctx.spokesCap z hzH
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    exact ⟨mem_sdiff.mpr ⟨hzH,fun hmz => hOff (mem_filter.mp hmz).2⟩,hzJ,by omega⟩
  have hAU : A ⊆ U := fun z hz => (hzA z hz).1
  have hAO (z : Fin 67) (hz : z ∈ A) : bareContacts G O z=2 := by
    have hEq : O.filter (Bare G z)=H.filter (Bare G z) := by
      ext y
      constructor
      · intro hy
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1,(mem_filter.mp hy).2⟩
      · intro hy
        obtain ⟨hyH,hb⟩ := mem_filter.mp hy
        have hzH := (mem_sdiff.mp (hAU hz)).1
        have hyM : y ∉ M := fun hh => (h.1 y hyH (mem_filter.mp hh).2).1 z hzH hb.1.symm
        have hyA : y ∉ A := fun hh => hi (hzA z hz).2.1 (hzA y hh).2.1 hb.1.ne hb.1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,hyM⟩,hyA⟩,hb⟩
    exact (congrArg card hEq).trans (hzA z hz).2.2
  have hOA (z : Fin 67) (hz : z ∈ O) : bareContacts G A z ≤ 2 := by
    obtain ⟨hzH,hzM⟩ := mem_sdiff.mp (mem_sdiff.mp hz).1
    have hOff : spokes G H z ≠ 8 := fun hh => hzM (mem_filter.mpr ⟨hzH,hh⟩)
    exact (card_le_card (filter_subset_filter (Bare G z) (hAU.trans (sdiff_subset : U ⊆ H)))).trans (hD z hzH hOff)
  have hs := sum_le_sum hOA
  rw [sum_bareContacts_comm,sum_congr rfl hAO,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  have hCount := card_sdiff_add_card_inter U A
  rw [inter_eq_right.mpr hAU,hu] at hCount
  change O.card+A.card=11 at hCount
  change A.card ≤ 5
  omega

theorem two_mark_seven_spoke_low_pure_of_positive_high_degree
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H)
    (hH : H.card=13) (ha : G.indepNum=12) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z=8)).card=2) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hD : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    {z : Fin 67} (hz : z ∈ H) (h7 : spokes G H z=7) (hPos : 1 ≤ bareContacts G H z) :
    ∀ l ∉ H, G.Adj z l → Bare G z l := by
  have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
  have hd := hD z hz (by omega)
  rcases (show bareDegree G z=8 ∨ bareDegree G z=9 by omega) with h8 | h9
  · exact leaf_core_eight_seven_low_pure ctx ha hCap
      (fun _ hJ => two_mark_degree_two_independent_nines ctx hH h hm hD hJ) hz h8 h7
  · exact fun _ hL he => two_marks_grade_ten_nine_seven_low_pure ctx hH ha h hm
      (fun y hy => (hCap y hy).trans (by decide)) hz h9 h7 hL he

#print axioms two_mark_degree_two_independent_nines
#print axioms two_mark_seven_spoke_low_pure_of_positive_high_degree
end Erdos151.Order67.AfterIsolation
