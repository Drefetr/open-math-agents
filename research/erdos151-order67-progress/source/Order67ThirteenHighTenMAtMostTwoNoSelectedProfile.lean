import Order67ThirteenHighTenMAtMostTwoSupport
import Order67ThirteenHighTenMAtMostTwoNoSelectedNine
import Order67ThirteenHighTenSevenGradeNineSpoke

/-! The remaining two-mark, no-selected profile is concentrated on its
unique selected degree-eight high. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_no_selected_two_mark_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ w ∈ K ∩ H, bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∀ z ∈ H.filter (fun x => spokes G H x = 7),
        bareContacts G (K ∩ H) z ≤ 1) ∧
      5 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x) ∧
      ∑ x ∈ K ∩ H, (7 - spokes G H x) ≤ 6 := by
  let T := K ∩ H
  let M := H.filter (fun x => spokes G H x = 7)
  obtain hAll | ⟨w, hw, hwb, hOther⟩ :=
    thirteen_ten_six_spoke_successor_degree_profile hB hWidth hSum
  · have hmle := thirteen_ten_mle2_no_selected_all_nine_implies_m_le_one
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hNoSel hAll
    have : M.card = 2 := by simpa [M] using hm
    omega
  · have hwT : w ∈ T := by simpa [T] using hw
    have hTProfile : ∀ x ∈ T, x ≠ w → bareDegree G x = 9 := by
      simpa [T] using hOther
    have hmle : M.card ≤ 2 := by rw [hm]
    have hBudget := thirteen_ten_mle2_successor_no_selected_seven_budget
      hG hNo14 hAlpha hLow hB hH hSpokes hmle hK hK10 hv hv6 hWidth hKeep hNoSel
    have hDeltaLo : 5 ≤ ∑ x ∈ T, (7 - spokes G H x) := by simpa [T] using hBudget.1
    have hDeltaHi : (∑ x ∈ T, (7 - spokes G H x)) + M.card ≤ 8 := by
      simpa [T, M] using hBudget.2
    have hMarkContacts (z : Fin 67) (hz : z ∈ M) :
        bareContacts G T z ≤ 1 := by
      have hGlobal := thirteen_ten_seven_spoke_contacts_le_one hG hNo14 hAlpha hLow hB
        (mem_filter.mp hz).1 (mem_filter.mp hz).2
      have hsub : T.filter (Bare G z) ⊆ H.filter (Bare G z) := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,
          (mem_filter.mp hx).2⟩
      have hcard := card_le_card hsub
      have hlocal : bareContacts G T z ≤ bareContacts G H z := by
        simpa [bareContacts] using hcard
      omega
    have hm2 : M.card = 2 := by simpa [M] using hm
    have hDeltaHi' : (∑ x ∈ T, (7 - spokes G H x)) ≤ 6 := by omega
    exact ⟨w, hwT, hwb, hTProfile, hMarkContacts, hDeltaLo, hDeltaHi'⟩

#print axioms thirteen_ten_mle2_no_selected_two_mark_profile

end

end Erdos151.Order67.ElevenHighThirteen
