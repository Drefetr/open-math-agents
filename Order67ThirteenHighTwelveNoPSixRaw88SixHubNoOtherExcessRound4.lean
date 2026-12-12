import Order67ThirteenHighTwelveNoPSixOneIsolateFiveTerminalRawCapRound4

/-! A raw-88 maximum terminal with a six-contact hub has no excess elsewhere. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)
open Classical in
theorem rank_twelve_no_p_six_raw88_six_hub_no_other_excess_round4
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (huJ : u ∉ J) (hu6 : 6 ≤ bareContacts G J u)
    (hRaw88 : (∑ x ∈ J, bareDegree G x) ≤ 88) :
    ∀ z, z ≠ u → bareContacts G J z ≤ 2 := by
  let O : Finset (Fin 67) := univ \ J
  let e (x : Fin 67) := bareContacts G J x - 2
  have hPart := sum_erase_add O e (show u ∈ O from mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  change (∑ x ∈ O.erase u, e x) + (bareContacts G J u - 2) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + ∑ x ∈ O, e x at hRaw
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hJ12
  have hBound : (∑ x ∈ O, e x) ≤ 4 := by omega
  have hZero : (∑ x ∈ O.erase u, e x) = 0 := by omega
  intro z hzu
  by_cases hzJ : z ∈ J
  · have hz0 : bareContacts G J z = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyJ,hzy⟩ := mem_filter.mp hy
      exact hJ hzJ hyJ hzy.1.ne hzy.1
    omega
  · have hzO : z ∈ O.erase u := mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨mem_univ _,hzJ⟩⟩
    have hh := single_le_sum (s := O.erase u) (f := e) (fun _ _ => Nat.zero_le _) hzO
    change bareContacts G J z - 2 ≤ _ at hh
    omega

#print axioms rank_twelve_no_p_six_raw88_six_hub_no_other_excess_round4
end Erdos151.Order67
