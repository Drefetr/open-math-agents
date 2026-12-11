import Order67ThirteenHighTwelveNoEightLowTenDHasTwin

/-! A local ten makes the D twin an omitted vertex with three high contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_twin_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d e : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (he : e ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hTwin : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G e) =
      (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).filter (Bare G d))
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) : e ∉ I ∧ 3 ≤ bareContacts G (I ∩ H) e := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let B := bareRow G d ∩ H
  have hdS : d ∈ S := hd
  have heS : e ∈ S := he
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hdS).2).1
  have hdType := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 d hdS
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hpe : Bare G p e := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ heS)).1).2
  have hep : Bare G e p := ⟨hpe.1.symm, fun ⟨r, her, hpr⟩ => hpe.2 ⟨r, hpr, her⟩⟩
  have hpI := (rank_twelve_no_eight_low_ten_d_local_ten_high_types c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal).1
  have heI : e ∉ I := by
    intro heI
    exact (hI hpI heI hpe.1.ne) hpe.1
  have hKeep := rank_twelve_no_eight_low_ten_d_local_ten_retains_highs c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hdH hdType.1 hdType.2.1 hI hLocal hI10 hWidth hRet hTotal
  have hB3 : B.card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    change B.card + spokes G H d = bareDegree G d at hc
    omega
  have hSub : B ⊆ (I ∩ H).filter (Bare G e) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hdx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxe : Bare G e x := by
      by_cases hxp : x = p
      . subst x; exact hep
      . have hxA : x ∈ A := by
          by_contra hxA
          have hxS : x ∈ S := mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
          exact (hRow.2 hdS hxS hdx.1.ne) hdx.1
        have hxTwin : x ∈ A.filter (Bare G e) := hTwin.symm ▸ (mem_filter.mpr ⟨hxA, hdx⟩)
        exact (mem_filter.mp hxTwin).2
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hx, hxH⟩, hxe⟩
  have hc := card_le_card hSub
  change B.card ≤ bareContacts G (I ∩ H) e at hc
  exact ⟨heI, by omega⟩

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_twin_contacts
end Erdos151.Order67
