import Order67ThirteenHighTwelveNoEightLowTenDLocalTenHighCrossings

/-! At most one high-contact shortage occurs among the six D highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_d_shortage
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
      (2 - bareContacts G (I ∩ H) s)) ≤ 1 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := I ∩ H
  have hdS : d ∈ S := hd
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hdS).2).1
  have hdType := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 d hdS
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hS6 : S.card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  have hpI := (rank_twelve_no_eight_low_ten_d_local_ten_high_types c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal).1
  have hSsub : S ⊆ univ \ I := by
    intro s hs
    have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hs)).1).2
    exact mem_sdiff.mpr ⟨mem_univ _, fun hsI => (hI hpI hsI hps.1.ne) hps.1⟩
  have hCap := rank_twelve_no_eight_low_ten_d_local_ten_excess c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  have hCross := rank_twelve_no_eight_low_ten_d_local_ten_high_crossings c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hI hLocal hI10 hWidth hRet hTotal
  change (∑ s ∈ S, bareContacts G T s) = 14 at hCross
  have hHighD : bareContacts G T d ≤ 3 := by
    have hs : T.filter (Bare G d) ⊆ bareRow G d ∩ H := by
      intro x hx
      have hxT := (mem_filter.mp hx).1
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, (mem_inter.mp hxT).2⟩
    have hc := card_le_card hs
    have hcut := (bare_row_cut (G := G) (H := H) d).1
    change bareContacts G T d ≤ (bareRow G d ∩ H).card at hc
    omega
  have hEach : ∀ s ∈ S.erase d, bareContacts G T s - 2 ≤ bareContacts G I s - 2 := by
    intro s hs
    have hm : bareContacts G T s ≤ bareContacts G I s :=
      card_le_card (filter_subset_filter (Bare G s) inter_subset_left)
    omega
  have hSum := sum_le_sum hEach
  have hSub := sum_le_sum_of_subset_of_nonneg (s := S.erase d) (t := (univ \ I).erase d)
    (f := fun s => bareContacts G I s - 2) (erase_subset_erase _ hSsub) (by intros; omega)
  have hSplitS := sum_erase_add S (fun s => bareContacts G T s - 2) hdS
  have hSplitU := sum_erase_add (univ \ I) (fun s => bareContacts G I s - 2) (hSsub hdS)
  have hHighEx : (∑ s ∈ S, (bareContacts G T s - 2)) ≤ 3 := by omega
  have hBalance := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) T S
  change (∑ s ∈ S, (2 - bareContacts G T s)) ≤ 1
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_d_shortage
end Erdos151.Order67
