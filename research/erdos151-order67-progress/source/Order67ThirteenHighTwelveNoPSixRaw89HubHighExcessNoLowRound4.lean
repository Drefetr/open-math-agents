import Order67ThirteenHighTwelveNoPSixOneIsolateFiveTerminalRawCapRound4

/-! A raw-89 terminal with hub and high-column excess has no low excess. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)
open Classical in
theorem rank_twelve_no_p_six_raw89_hub_high_excess_no_low_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (huH : u ∈ H) (huJ : u ∉ J) (hu6 : 6 ≤ bareContacts G J u)
    (hzH : z ∈ H) (hzJ : z ∉ J) (hzu : z ≠ u) (hz3 : 3 ≤ bareContacts G J z)
    (hRaw89 : (∑ x ∈ J, bareDegree G x) ≤ 89) :
    ∀ t ∉ H, bareContacts G J t ≤ 2 := by
  let O : Finset (Fin 67) := univ \ J
  let e (x : Fin 67) := bareContacts G J x - 2
  have huO : u ∈ O := mem_sdiff.mpr ⟨mem_univ _,huJ⟩
  have hzO : z ∈ O.erase u := mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨mem_univ _,hzJ⟩⟩
  have hPartU := sum_erase_add O e huO
  have hPartZ := sum_erase_add (O.erase u) e hzO
  change (∑ x ∈ O.erase u, e x) + (bareContacts G J u - 2) = _ at hPartU
  change (∑ x ∈ (O.erase u).erase z, e x) + (bareContacts G J z - 2) = _ at hPartZ
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + ∑ x ∈ O, e x at hRaw
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hJ12
  have hBound : (∑ x ∈ O, e x) ≤ 5 := by omega
  have hZero : (∑ x ∈ (O.erase u).erase z, e x) = 0 := by omega
  intro t htH
  by_cases htJ : t ∈ J
  · have ht0 : bareContacts G J t = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyJ,hty⟩ := mem_filter.mp hy
      exact hJ htJ hyJ hty.1.ne hty.1
    omega
  · have htu : t ≠ u := fun he => htH (he ▸ huH)
    have htz : t ≠ z := fun he => htH (he ▸ hzH)
    have htO : t ∈ (O.erase u).erase z := mem_erase.mpr ⟨htz,mem_erase.mpr ⟨htu,mem_sdiff.mpr ⟨mem_univ _,htJ⟩⟩⟩
    have hh := single_le_sum (s := (O.erase u).erase z) (f := e) (fun _ _ => Nat.zero_le _) htO
    change bareContacts G J t - 2 ≤ _ at hh
    omega

#print axioms rank_twelve_no_p_six_raw89_hub_high_excess_no_low_round4
end Erdos151.Order67
