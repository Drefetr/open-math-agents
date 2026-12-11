import Order67ThirteenHighTenSelectedMateDeltaSixColumnsRound4
/-! Exact remaining shortage after the omitted selected-branch mark. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_omitted_mark_residual_shortage_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hH : H.card = 13) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v z : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0) :
    (∑ x ∈ K ∩ H, (7 - spokes G H x)) +
      (∑ x ∈ ((H \ K).erase v).erase z, (2 - bareContacts G (K ∩ H) x)) ≤ 6 := by
  let T := K ∩ H
  let R := (H \ K).erase v
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have hzv : z ≠ v := by intro he; subst z; omega
  have hzR : z ∈ R := mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨hzH,hzK⟩⟩
  have hSpokeEq : spokeDeficit G H K = (∑ x ∈ T, (7 - spokes G H x)) + 5 := by
    have hh := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
    rw [hWidth] at hh
    simpa [T,Nat.add_comm] using hh
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  rw [hSpokeEq] at hCap
  have hErase := sum_erase_add (s := R) (f := fun x => 2 - bareContacts G T x) hzR
  change bareContacts G T z = 0 at hzContact
  rw [hzContact] at hErase
  change (∑ x ∈ T, (7 - spokes G H x)) + 5 + (∑ x ∈ R, (2 - bareContacts G T x)) ≤ 13 at hCap
  change (∑ x ∈ T, (7 - spokes G H x)) + (∑ x ∈ R.erase z, (2 - bareContacts G T x)) ≤ 6
  omega
#print axioms thirteen_ten_selected_omitted_mark_residual_shortage_round4
end
end Erdos151.Order67.ElevenHighThirteen
