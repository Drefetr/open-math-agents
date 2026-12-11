import Order67ThirteenHighTwelveNoPTenMixedLowCenterTwoLeavesRound4
/-! A low meeting two other centers has only its given star leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_two_centers_one_leaf_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r u l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8)
    (hrH : r ∈ H) (hr8 : spokes G H r ≠ 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hup : Bare G u p)
    (hlH : l ∉ H) (hul : Bare G u l) (hql : Bare G q l) (hrl : Bare G r l) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let L := X.biUnion (fun p => U.filter (Bare G p))
    bareContacts G L l = 1 := by
  intro U X L
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have huL : u ∈ L := mem_biUnion.mpr ⟨p,hpX,mem_filter.mpr ⟨huU,flipBare hup⟩⟩
  have hUnique : ∀ t ∈ L, Bare G t l → t = u := by
    intro t htL htl
    by_contra htu
    obtain ⟨s,hsX,hts⟩ := mem_biUnion.mp htL
    have hsH := (mem_sdiff.mp hsX).1
    have hs8 : spokes G H s ≠ 8 := fun he => (mem_sdiff.mp hsX).2 (mem_filter.mpr ⟨hsH,he⟩)
    have htU := (mem_filter.mp hts).1
    have htH := (mem_filter.mp htU).1
    have ht8 := (mem_filter.mp htU).2
    have hts' := flipBare (mem_filter.mp hts).2
    by_cases hsq : s = q
    · have hsr : s ≠ r := by intro he; exact hqr (hsq.symm.trans he)
      exact rank_twelve_no_p_ten_mixed_low_center_two_leaves_impossible_round4 ctx hH hAlpha hP h10
        hpH hp8 hrH hr8 hsH hs8 hpr hsr (Ne.symm htu) huH hu8 hup htH ht8 hts' hlH hul hrl htl
    · exact rank_twelve_no_p_ten_mixed_low_center_two_leaves_impossible_round4 ctx hH hAlpha hP h10
        hpH hp8 hqH hq8 hsH hs8 hpq hsq (Ne.symm htu) huH hu8 hup htH ht8 hts' hlH hul hql htl
  have hFilter : L.filter (Bare G l) = {u} := by
    ext t
    constructor
    · intro ht
      exact mem_singleton.mpr (hUnique t (mem_filter.mp ht).1 (flipBare (mem_filter.mp ht).2))
    · intro ht
      have he := mem_singleton.mp ht
      subst t
      exact mem_filter.mpr ⟨huL,flipBare hul⟩
  change (L.filter (Bare G l)).card = 1
  rw [hFilter,card_singleton]
#print axioms rank_twelve_no_p_ten_mixed_two_centers_one_leaf_round4
end Erdos151.Order67
