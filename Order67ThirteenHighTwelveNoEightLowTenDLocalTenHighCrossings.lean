import Order67ThirteenHighTwelveNoEightLowTenATwoDContacts

/-! A D local ten sends fourteen selected-high contacts to the six D highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_high_crossings
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) :
    (∑ s ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
      bareContacts G (I ∩ H) s) = 14 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := I ∩ H
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hS6 : S.card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  have hpContact : bareContacts G S p = 6 := by
    change (S.filter (Bare G p)).card = 6
    have he : S.filter (Bare G p) = S := filter_eq_self.mpr (by
      intro x hx
      exact (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hx)).1).2)
    rw [he, hS6]
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hd).2).1
  have hT5 : T.card = 5 := (rank_twelve_no_eight_low_ten_d_local_ten_width c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hdH hI hLocal hI10 hWidth hRet hTotal).1
  have hType := rank_twelve_no_eight_low_ten_d_local_ten_high_types c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  have hpT : p ∈ T := mem_inter.mpr ⟨hType.1, hpH⟩
  have hOthers : ∀ x ∈ T.erase p, bareContacts G S x = 2 := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    have hxType := hType.2 x hxT (mem_erase.mp hx).1
    exact rank_twelve_no_eight_low_ten_a_two_d_contacts c hH hAlpha hSpokes
      hpH hp10 hp4 hvH hv9 hv7 (mem_inter.mp hxT).2 hxType.1 hxType.2
  have hCard : (T.erase p).card = 4 := by rw [card_erase_of_mem hpT, hT5]
  have hSum : (∑ x ∈ T.erase p, bareContacts G S x) = 8 := by
    rw [sum_congr rfl (fun x hx => hOthers x hx), sum_const, smul_eq_mul, hCard]
  have hSplit := sum_erase_add T (fun x => bareContacts G S x) hpT
  have hCross := sum_bareContacts_comm (G := G) S T
  change (∑ s ∈ S, bareContacts G T s) = 14
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_high_crossings
end Erdos151.Order67
