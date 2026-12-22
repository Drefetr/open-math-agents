import Order67ThirteenHighTwelveNoEightLowTenDElevenOmitHubDContacts
import Order67ThirteenHighTwelveNoEightLowTenDLowMissesHub

/-! An omitted-hub eleven D probe has five private low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_five_private
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (bareRow G d) J 2) (hpJ : p ∉ J)
    (hTotal : 7 ≤ bareContacts G J d) :
    5 ≤ (lowTenDPrivate G H ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) p d).card := by
  let S := (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p
  have hRet := (rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_retains_five c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hChain hpJ).2
  have hSat := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_saturated c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hChain hpJ hTotal
  have hHigh := rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_d_contacts c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hd hJ hLocal hJ11 hChain hpJ hTotal
  have hSub : (J \ H).filter (Bare G d) ⊆ lowTenDPrivate G H S p d := by
    intro x hx
    obtain ⟨hxLow, hdx⟩ := mem_filter.mp hx
    obtain ⟨hxJ, hxH⟩ := mem_sdiff.mp hxLow
    apply mem_filter.mpr
    refine ⟨by simp [lows, hxH], hdx, ?_, ?_⟩
    . exact rank_twelve_no_eight_low_ten_d_low_misses_hub c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 hd hdx
    . intro q hqS hqd hqx
      by_cases hqJ : q ∈ J
      . have hqxNe : q ≠ x := fun he => hxH (he ▸ (mem_sdiff.mp (mem_erase.mp hqS).2).1)
        exact (hJ hqJ hxJ hqxNe) hqx.1
      . have hqHigh := hHigh q hqS hqJ hqd
        have hqCap := hSat.2.2 q hqJ hqd
        let Q := (J ∩ H).filter (Bare G q)
        have hxNot : x ∉ Q := by intro hxQ; exact hxH (mem_inter.mp (mem_filter.mp hxQ).1).2
        have hs : insert x Q ⊆ J.filter (Bare G q) := by
          intro y hy
          simp only [mem_insert] at hy
          rcases hy with rfl | hy
          . exact mem_filter.mpr ⟨hxJ, hqx⟩
          . exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
        have hc := card_le_card hs
        rw [card_insert_of_notMem hxNot] at hc
        change Q.card + 1 ≤ bareContacts G J q at hc
        change 2 ≤ Q.card at hqHigh
        omega
  have hc := card_le_card hSub
  change bareContacts G (J \ H) d ≤ (lowTenDPrivate G H S p d).card at hc
  change 5 ≤ (lowTenDPrivate G H S p d).card
  omega

#print axioms rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_five_private
end Erdos151.Order67
