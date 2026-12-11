import Order67ThirteenHighTwelveNoEightLowTenDElevenOmitHubSelectedDCap

/-! The marked budget forces two selected-high contacts at every other omitted D. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_d_contacts
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (bareRow G d) J 2) (hpJ : p ∉ J)
    (hTotal : 7 ≤ bareContacts G J d) :
    ∀ q ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
      q ∉ J → q ≠ d → 2 ≤ bareContacts G (J ∩ H) q := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := J ∩ H
  let K := T ∩ S
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hd).2).1
  have hRet := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_retains_five c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hChain hpJ
  have hSat := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_saturated c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hChain hpJ hTotal
  have hT6 : T.card = 6 := hSat.1
  have hdJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) d)
  have hTypes := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hPcontact : bareContacts G T p = K.card := by
    have he : T.filter (Bare G p) = K := by
      ext x
      simp only [mem_filter, K, mem_inter]
      constructor
      . intro hx
        have hxS : x ∈ S := hRow.1 ▸ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx.2⟩, (mem_inter.mp hx.1).2⟩)
        exact ⟨hx.1, hxS⟩
      . intro hx
        have hxp : Bare G p x := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hx.2)).1).2
        exact ⟨hx.1, hxp⟩
    change (T.filter (Bare G p)).card = K.card
    rw [he]
  have hKcap : K.card ≤ 2 := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_selected_d_cap
    c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hChain hpJ hTotal
  have hDelta : (∑ x ∈ T, (7 - spokes G H x)) = K.card := by
    have hEach : ∀ x ∈ T, 7 - spokes G H x = if x ∈ S then 1 else 0 := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      by_cases hxS : x ∈ S
      . have hx6 := (hTypes x hxS).2.1
        simp [hxS, hx6]
      . have hxp : x ≠ p := fun he => hpJ (he ▸ (mem_inter.mp hx).1)
        have hxA : x ∈ A := by
          by_contra hxA
          exact hxS (mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩)
        have hx7 := (mem_filter.mp hxA).2.2
        simp [hxS, hx7]
    rw [sum_congr rfl hEach, ← sum_filter]
    have he : T.filter (fun x => x ∈ S) = K := by ext x; simp [K]
    rw [he]
    simp
  have hDef : spokeDeficit G H J = T.card + K.card := by
    unfold spokeDeficit
    change (∑ x ∈ T, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ T, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hc := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp [hDelta]
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨hdH, hdJ⟩)
  change effective G J + bareContacts G (J \ H) d + spokeDeficit G H J + markedShortage G H J d ≤
    5 * J.card + 2 * H.card + T.card at hBudget
  rw [hDef, hJ11, hH, hT6] at hBudget
  have hShort : K.card + markedShortage G H J d ≤ 2 := by omega
  change ∀ q ∈ S, q ∉ J → q ≠ d → 2 ≤ bareContacts G T q
  intro q hqS hqJ hqd
  have hqH : q ∈ H := (mem_sdiff.mp (mem_erase.mp hqS).2).1
  have hqp : q ≠ p := (mem_erase.mp hqS).1
  have hpd : p ≠ d := Ne.symm (mem_erase.mp hd).1
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,q} : Finset (Fin 67)))
    (t := (H \ J).erase d) (f := fun x => 2 - bareContacts G T x)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
        . exact mem_erase.mpr ⟨hpd, mem_sdiff.mpr ⟨hpH, hpJ⟩⟩
        . exact mem_erase.mpr ⟨hqd, mem_sdiff.mpr ⟨hqH, hqJ⟩⟩)
    (by intros; omega)
  simp [Ne.symm hqp] at hPair
  change (2 - bareContacts G T p) + (2 - bareContacts G T q) ≤ markedShortage G H J d at hPair
  rw [hPcontact] at hPair
  omega

#print axioms rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_d_contacts
end Erdos151.Order67
