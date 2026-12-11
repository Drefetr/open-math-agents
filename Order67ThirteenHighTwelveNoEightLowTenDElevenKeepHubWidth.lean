import Order67ThirteenHighTwelveNoEightLowTenDElevenOmitHubFivePrivate
import Order67ThirteenHighTwelveNoEightLowTenATwoDContacts

/-! An eleven D probe retaining the hub selects seven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_retained_hub_width
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 7) (hpJ : p ∈ J)
    (hTotal : 7 ≤ bareContacts G J d) : (J ∩ H).card = 7 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := J ∩ H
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
  have hSsub : S ⊆ univ \ J := by
    intro s hs
    have hps : Bare G p s := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hs)).1).2
    exact mem_sdiff.mpr ⟨mem_univ _, fun hsJ => (hJ hpJ hsJ hps.1.ne) hps.1⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ, hpH⟩
  have hTypes : ∀ x ∈ T.erase p, bareDegree G x = 9 ∧ spokes G H x = 7 := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    have hxH := (mem_inter.mp hxT).2
    have hxp := (mem_erase.mp hx).1
    have hxA : x ∈ A := by
      by_contra hxA
      have hxS : x ∈ S := mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
      exact (mem_sdiff.mp (hSsub hxS)).2 (mem_inter.mp hxT).1
    exact (mem_filter.mp hxA).2
  have hpContact : bareContacts G S p = 6 := by
    change (S.filter (Bare G p)).card = 6
    have he : S.filter (Bare G p) = S := filter_eq_self.mpr (by
      intro x hx
      exact (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hx)).1).2)
    rw [he, hS6]
  have hEachContact : ∀ x ∈ T.erase p, bareContacts G S x = 2 := by
    intro x hx
    have ht := hTypes x hx
    exact rank_twelve_no_eight_low_ten_a_two_d_contacts c hH hAlpha hSpokes
      hpH hp10 hp4 hvH hv9 hv7 (mem_inter.mp (mem_of_mem_erase hx)).2 ht.1 ht.2
  have hContactSum : (∑ x ∈ T.erase p, bareContacts G S x) = 2 * (T.erase p).card := by
    rw [sum_congr rfl hEachContact, sum_const, smul_eq_mul, Nat.mul_comm]
  have hSumSplit := sum_erase_add T (fun x => bareContacts G S x) hpT
  have hCross := sum_bareContacts_comm (G := G) S T
  have hCardErase := card_erase_of_mem hpT
  have hTpos : 0 < T.card := card_pos.mpr ⟨p, hpT⟩
  have hCrossEq : (∑ s ∈ S, bareContacts G T s) = 2 * T.card + 4 := by omega
  have hHighD : bareContacts G T d ≤ 3 := by
    have hs : T.filter (Bare G d) ⊆ bareRow G d ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, (mem_inter.mp (mem_filter.mp hx).1).2⟩
    have hc := card_le_card hs
    have hcut := (bare_row_cut (G := G) (H := H) d).1
    change bareContacts G T d ≤ (bareRow G d ∩ H).card at hc
    omega
  have hExCompare : ∀ s ∈ S.erase d, bareContacts G T s - 2 ≤ bareContacts G J s - 2 := by
    intro s hs
    have hm : bareContacts G T s ≤ bareContacts G J s := card_le_card (filter_subset_filter (Bare G s) inter_subset_left)
    omega
  have hEach := sum_le_sum hExCompare
  have hSub := sum_le_sum_of_subset_of_nonneg (s := S.erase d) (t := (univ \ J).erase d)
    (f := fun s => bareContacts G J s - 2) (erase_subset_erase _ hSsub) (by intros; omega)
  have hExS := sum_erase_add S (fun s => bareContacts G T s - 2) hdS
  have hExU := sum_erase_add (univ \ J) (fun s => bareContacts G J s - 2) (hSsub hdS)
  have hBalance := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) T S
  have hHigh : (∑ x ∈ T, bareDegree G x) = 9 * (T.erase p).card + 10 := by
    have he : (∑ x ∈ T.erase p, bareDegree G x) = 9 * (T.erase p).card := by
      rw [sum_congr rfl (fun x hx => (hTypes x hx).1), sum_const, smul_eq_mul, Nat.mul_comm]
    have hs := sum_erase_add T (fun x => bareDegree G x) hpT
    omega
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card ≤ 7 at hWidth
  change T.card = 7
  omega

#print axioms rank_twelve_no_eight_low_ten_d_eleven_retained_hub_width
end Erdos151.Order67
