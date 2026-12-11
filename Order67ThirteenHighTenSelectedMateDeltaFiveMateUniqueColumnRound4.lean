import Order67ThirteenHighTenSelectedMateDeltaFiveExactColumnRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSingleColumnsRound4
/-! The unique deficient column is the actual mate exactly when its contact count is one. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_five_actual_mate_unique_deficient_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) :
    ∃ d ∈ ((H \ K).erase v).erase z,
      bareContacts G (K ∩ H) d = 1 ∧
      (d = u ↔ bareContacts G (K ∩ H) u = 1) ∧
      (∀ x ∈ (((H \ K).erase v).erase z).erase d,
        bareContacts G (K ∩ H) x = 2 ∧ bareContacts G (K \ H) x = 0) := by
  let R := ((H \ K).erase v).erase z
  let D := R.filter (fun x => bareContacts G (K ∩ H) x < 2)
  obtain ⟨hD1,hDcontact,_⟩ := thirteen_ten_selected_delta_five_exact_deficient_column_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hOther hDelta hz hzContact
  change D.card = 1 at hD1
  change ∀ x ∈ D, bareContacts G (K ∩ H) x = 1 at hDcontact
  obtain ⟨d,hD⟩ := card_eq_one.mp hD1
  have hdD : d ∈ D := by rw [hD]; simp
  have hdR : d ∈ R := (mem_filter.mp hdD).1
  have hd1 := hDcontact d hdD
  refine ⟨d,hdR,hd1,?_,?_⟩
  · constructor
    · intro he; subst d; exact hd1
    · intro hu1
      have huD : u ∈ D := mem_filter.mpr ⟨hu,by omega⟩
      rw [hD] at huD
      exact (mem_singleton.mp huD).symm
  · exact thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
        hw hw8 hDelta hz hzContact hdR hd1

#print axioms thirteen_ten_selected_delta_five_actual_mate_unique_deficient_round4
end
end Erdos151.Order67.ElevenHighThirteen
