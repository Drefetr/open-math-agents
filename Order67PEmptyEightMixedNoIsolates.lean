import Order67PEmptyEightMixedStart
import Order67PEmptyEightMixedNoPairFinish
import Order67PEmptyEightMixedOnePair

/-! All eight-spoke highs have one bare high neighbour in the remaining case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_all_hubs_have_one_bare_high_contact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 1 := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  obtain ⟨⟨x,hx,y,hy,hxy⟩,hZ⟩ := noP_eight_forced_mixed_configuration
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hZle : Z.card ≤ 1 := hZ
  intro u hu hu8
  have hUpper := noP_eight_spoke_high_contacts_le_one
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  by_contra h
  have hu0 : bareContacts G H u = 0 := by omega
  have huZ : u ∈ Z := mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hu8⟩,hu0⟩
  have hPos := card_pos.mpr ⟨u,huZ⟩
  have hZ1 : Z.card = 1 := by omega
  by_cases hPair : ∃ a ∈ U, ∃ b ∈ U, Bare G a b
  · obtain ⟨a,ha,b,hb,hab⟩ := hPair
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
    have hy8 : spokes G H y ≠ 8 := fun he => hyU (mem_filter.mpr ⟨hyH,he⟩)
    exact noP_eight_mixed_one_isolate_internal_pair_impossible hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hZ1 hxH hx8 hyH hy8 hxy ha hb hab
  · apply noP_eight_one_isolate_no_pair_impossible hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hZ1
    intro a ha ha8 b hb hb8 hab
    exact hPair ⟨a,mem_filter.mpr ⟨ha,ha8⟩,b,mem_filter.mpr ⟨hb,hb8⟩,hab⟩

#print axioms noP_eight_all_hubs_have_one_bare_high_contact

end Erdos151.Order67.ThirteenHighThirteen
