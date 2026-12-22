import Order67ThirteenHighTwelveNoPSixOneIsolateLowContactsAtMostTwoRound4
import Order67ThirteenHighTwelveNoPSixFourLeavesThreeLowImpossibleRound4
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! One exceptional mark contradicts four active leaves covering three discarded lows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_one_isolate_mixed_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 1)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (huv : Bare G u v) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let L := U.filter (fun z => 0 < bareContacts G H z)
  let E := U.filter (fun z => bareContacts G H z = 0)
  let B := L.erase u
  let C0 := (lows H).filter (Bare G u)
  have hE1 : E.card = 1 := by
    have he : H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0) = E := by ext z; simp [E,U,and_assoc]
    have hh := hIso; rw [he] at hh; exact hh
  have hLEq : L = U \ E := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,hxPos⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun he => by have hh := (mem_filter.mp he).2; omega⟩
    · intro hx
      obtain ⟨hxU,hxE⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨hxU,?_⟩
      by_contra hh
      exact hxE (mem_filter.mpr ⟨hxU,by omega⟩)
  have hL5 : L.card = 5 := by
    rw [hLEq,card_sdiff_of_subset (show E ⊆ U from filter_subset _ _),show U.card = 6 from h6,hE1]
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have huPos : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvH,huv⟩⟩
  have huL : u ∈ L := mem_filter.mpr ⟨huU,huPos⟩
  have hB4 : B.card = 4 := by change (L.erase u).card = 4; rw [card_erase_of_mem huL,hL5]
  have huB : u ∉ B := by simp [B]
  have hPositive : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card := by omega
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv
  have hK5 := rank_twelve_no_p_six_positive_isolates_mixed_terminal_five_round4 ctx hH hAlpha hP h6 hPositive
    huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR hK hD
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hUJ : J ∩ U = U.erase u := by
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    apply eq_of_subset_of_card_le hSub
    rw [card_erase_of_mem huU,show U.card = 6 from h6,hK5]
  have hBJ : B ⊆ J := by
    intro x hx
    have hxU := (mem_filter.mp (mem_erase.mp hx).2).1
    exact (mem_inter.mp (hUJ.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hx).1,hxU⟩)).1
  have hC08 : C0.card = 8 := hu8
  have hC0Low (t : Fin 67) (ht : t ∈ C0) : t ∉ H := (mem_sdiff.mp (mem_filter.mp ht).1).2
  have hRetEq : C0 ∩ J = (J \ H).filter (Bare G u) := by
    ext t
    simp only [C0,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hRet5 : (C0 ∩ J).card = 5 := by rw [hRetEq]; exact hR
  let C := C0 \ J
  have hCC := card_sdiff_add_card_inter C0 J
  change C.card + (C0 ∩ J).card = C0.card at hCC
  have hC3 : C.card = 3 := by omega
  have hLCap := rank_twelve_no_p_six_one_isolate_low_contacts_at_most_two_round4 ctx hH hAlpha hP h6 hIso huH hu8 hvH hvNot8 huv
  have hInsert : insert u B = L := by change insert u (L.erase u) = L; exact insert_erase huL
  have hHub (t : Fin 67) (ht : t ∈ C) : Bare G t u := flipBare (mem_filter.mp (mem_sdiff.mp ht).1).2
  have hCap (t : Fin 67) (ht : t ∈ C) : bareContacts G (insert u B) t ≤ 2 := by
    rw [hInsert]
    exact hLCap t (hC0Low t (mem_sdiff.mp ht).1)
  let M := H.filter (fun x => ∀ t ∈ C0, ¬ G.Adj x t)
  have hClique : G.IsClique M := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP huH hu8
  have hvM : v ∈ M := by
    refine mem_filter.mpr ⟨hvH,?_⟩
    intro t ht hvt
    exact huv.2 ⟨t,(mem_filter.mp ht).2.1.symm,hvt.symm⟩
  have hCover (w : Fin 67) (hwB : w ∈ B) : 1 ≤ bareContacts G C w := by
    have hwL := (mem_erase.mp hwB).2
    have hwU := (mem_filter.mp hwL).1
    obtain ⟨hwH,hw8⟩ := mem_filter.mp hwU
    have hwJ := hBJ hwB
    have hwv : w ≠ v := by intro he; subst w; exact hvNot8 hw8
    by_contra! hn
    have hwM : w ∈ M := by
      refine mem_filter.mpr ⟨hwH,?_⟩
      intro t ht hwt
      by_cases htJ : t ∈ J
      · exact hJ hwJ htJ hwt.ne hwt
      · have htC : t ∈ C := mem_sdiff.mpr ⟨ht,htJ⟩
        have hwtBare := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hw8 (hC0Low t ht) hwt
        have hh : 0 < bareContacts G C w := card_pos.mpr ⟨t,mem_filter.mpr ⟨htC,hwtBare⟩⟩
        omega
    have hvw := hClique hvM hwM hwv.symm
    exact hJ hvJ hwJ hvw.ne hvw
  exact rank_twelve_no_p_six_four_leaves_three_low_impossible_round4 hB4 hC3 huB hHub hCap hCover

#print axioms rank_twelve_no_p_six_one_isolate_mixed_impossible_round4
end Erdos151.Order67
