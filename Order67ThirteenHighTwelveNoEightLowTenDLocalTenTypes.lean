import Order67ThirteenHighTwelveNoEightLowTenDLocalTenKeep

/-! A D local ten selects the low-ten hub and four A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_high_types
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) :
    p ∈ I ∧ (∀ x ∈ I ∩ H, x ≠ p → bareDegree G x = 9 ∧ spokes G H x = 7) := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hdS : d ∈ S := hd
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hdS).2).1
  have hdType := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 d hdS
  have hpd : Bare G p d := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hdS)).1).2
  have hdp : Bare G d p := ⟨hpd.1.symm, fun ⟨r, hdr, hpr⟩ => hpd.2 ⟨r, hpr, hdr⟩⟩
  have hKeep := rank_twelve_no_eight_low_ten_d_local_ten_retains_highs c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hdH hdType.1 hdType.2.1 hI hLocal hI10 hWidth hRet hTotal
  have hpI : p ∈ I := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdp⟩, hpH⟩)
  refine ⟨hpI, ?_⟩
  intro x hx hxp
  have hxI := (mem_inter.mp hx).1
  have hxH := (mem_inter.mp hx).2
  have hxA : x ∈ A := by
    by_contra hxA
    have hxS : x ∈ S := mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
    have hpx : Bare G p x := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hxS)).1).2
    exact (hI hpI hxI (Ne.symm hxp)) hpx.1
  exact (mem_filter.mp hxA).2

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_high_types
end Erdos151.Order67
