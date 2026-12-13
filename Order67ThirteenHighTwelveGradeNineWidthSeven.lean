import Order67ThirteenHighTwelveGradeNineWidthSixContacts
import Order67ThirteenHighTwelveWidthSixPropagation
import Order67ThirteenHighTwelveFewRegularExcluded

/-! Eliminate width six at every positive mark count under a grade-nine ceiling. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem rank_twelve_original_positive_grade_nine_maximum_width_seven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun j => 6 ≤ bareDegree G j
    1 ≤ (H.filter (fun j => spokes G H j = 8)).card → (∀ j ∈ H, bareDegree G j ≤ 9) →
      ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 → 7 ≤ (I ∩ H).card := by
  intro H hm hCap I hi h12
  let M := H.filter fun j => spokes G H j = 8
  let U := H \ M
  let L := I ∩ H
  let R := U \ L
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hb
    exact hz (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have h := original_graph_after_isolation hG hc hn ha hm
  have hBound := (positive_maximum_width_and_marks ctx hH ha h hi h12).2.2.1
  by_contra! hSmall
  have hw : L.card = 6 := by change 6 ≤ L.card at hBound; change L.card < 7 at hSmall; omega
  obtain ⟨hm1,hDis,hOc,hRow,hCol,_⟩ := rank_twelve_original_grade_nine_width_six_contacts hG hc hn ha hi h12 hm hCap hw
  change M.card = 1 at hm1
  have hUH : U ⊆ H := sdiff_subset
  have hLU : L ⊆ U := fun j hj => mem_sdiff.mpr ⟨(mem_inter.mp hj).2,fun hM => disjoint_left.mp hDis (mem_inter.mp hj).1 hM⟩
  have hUc : U.card = 12 := by
    change (H \ M).card = 12
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hm1]
  have hOR : R = (H \ I) \ M := by
    ext j
    simp only [R,U,L,mem_sdiff,mem_inter]
    tauto
  have hRc : R.card = 6 := by rw [hOR]; exact hOc
  have hSame (y : Fin 67) (hy : y ∈ H) : bareContacts G U y = bareContacts G H y := by
    apply congrArg card
    apply Subset.antisymm (filter_subset_filter _ hUH)
    intro z hz
    obtain ⟨hzH,hb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH,fun hM => (h.1 z hzH (mem_filter.mp hM).2).1 y hy hb.1.symm⟩,hb⟩
  have hL2 (y : Fin 67) (hy : y ∈ L) : bareContacts G H y = 2 := by
    obtain ⟨hb,hs⟩ := hRow y hy
    change bareDegree G y = 9 at hb
    change spokes G H y = 7 at hs
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    rw [hb,hs] at he
    omega
  have hR2 (y : Fin 67) (hy : y ∈ R) : bareContacts G L y = 2 := (hCol y (hOR ▸ hy)).1
  have hCross (y : Fin 67) (hy : y ∈ L) : bareContacts G R y = 2 := by
    have h0 : bareContacts G L y = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun z hz =>
      hi (mem_inter.mp hy).1 (mem_inter.mp (mem_filter.mp hz).1).1 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    have he := bareContacts_partition (G := G) (I := U) (H := L) y
    rw [inter_eq_right.mpr hLU,h0,add_zero,hSame y (mem_inter.mp hy).2] at he
    exact he.trans (hL2 y hy)
  have hMin (y : Fin 67) (hy : y ∈ U) : 2 ≤ bareContacts G U y := by
    by_cases hyL : y ∈ L
    · exact ((hSame y (hUH hy)).trans (hL2 y hyL)).ge
    · exact (hR2 y (mem_sdiff.mpr ⟨hy,hyL⟩)).ge.trans (card_le_card (filter_subset_filter _ hLU))
  have hHalf (T : Finset (Fin 67)) (ht : T ⊆ U) (hI : G.IsIndepSet T) : T.card ≤ 6 :=
    (independent_width_of_two_regular_crossing ht hI hCross hR2).trans_eq hRc
  have hRest (j : Fin 67) (hj : j ∈ H \ U) : bareDegree G j ≤ 8 := by
    have hjH := (mem_sdiff.mp hj).1
    have hjM : j ∈ M := by by_contra hN; exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨hjH,hN⟩)
    exact (marked_grade h j hjH (mem_filter.mp hjM).2).le
  obtain ⟨y,hy,hBad⟩ := rank_twelve_original_few_marks_not_two_regular hG hc hn ha hm (by change M.card ≤ 2; omega)
  change y ∈ U at hy
  by_cases hyL : y ∈ L
  · exact hBad (hL2 y hyL)
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < bareContacts G L y by have := hR2 y (mem_sdiff.mpr ⟨hy,hyL⟩); omega)
    obtain ⟨hxL,hyx⟩ := mem_filter.mp hx
    obtain ⟨W,_,hKeep,hDeg⟩ := width_six_two_contacts_propagate ctx ha hH hUH hUc hMin hHalf
      (fun j hj => hCap j (hUH hj)) hRest (hLU hxL) (hRow x hxL).1 (hL2 x hxL)
    have hyW := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,flipBare hyx⟩,hUH hy⟩)
    exact hBad ((hSame y (hUH hy)).symm.trans (hDeg y hyW))

#print axioms rank_twelve_original_positive_grade_nine_maximum_width_seven
end Erdos151.Order67.AfterIsolation
