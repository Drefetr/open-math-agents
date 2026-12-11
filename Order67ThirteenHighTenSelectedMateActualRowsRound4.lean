import Order67ThirteenHighTenSelectedMateLocalGradesRound4
import Order67ThirteenHighTenSelectedMateNonlocalStepRound4
/-! A selected five-spoke high keeps both actual-row alternatives. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_five_mate_actual_rows_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2)
    {y : Fin 67} (hyK : y ∈ K ∩ H) (hy5 : spokes G H y = 5) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∃ z ∈ (H.filter (fun x => spokes G H x = 7)) \ K,
        bareContacts G (K ∩ H) z = 0) ∧
      ∃ u ∈ H \ K, Bare G w u ∧ u ≠ v ∧
        u ∉ H.filter (fun x => spokes G H x = 7) ∧
        11 ≤ G.degree u ∧ bareDegree G u ≤ 8 ∧
        (Bare G y u → (∀ x, G.Adj y x → Bare G y x) ∧
          (OrdinaryLocal G (bareRow G y) →
            (bareRow G y ∩ H).card = 4 ∧
            34 ≤ (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ∧
            2 ≤ ((bareRow G y ∩ H).filter (fun x => bareDegree G x = 9)).card) ∧
          (¬ OrdinaryLocal G (bareRow G y) →
            ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
              OrdinaryEnlargementStep G (bareRow G y) J ∧ y ∉ J ∧
              3 ≤ bareContacts G (J ∩ H) y ∧ 5 ≤ (J ∩ H).card ∧ (J ∩ H).card ≤ 6 ∧
              69 - 5 * (10 - (J ∩ H).card) ≤ ∑ x ∈ J ∩ H, bareDegree G x)) := by
  obtain ⟨w,hw,hw7,hw8,hOther,hOmitted,u,hu,hwu,huv,huMark,huDegree,huGrade,hPure⟩ :=
    thirteen_ten_selected_mate_four_nine_low_mate_pure hG hNo14 hAlpha hLow hGrade hH hSpokes
      hK hK10 hv hv9 hv6 hWidth hKeep hSum hSelected hm hyK hy5
  have hyne : y ≠ w := by intro he; subst y; omega
  have hy9 : bareDegree G y = 9 := hOther y hyK hyne
  refine ⟨w,hw,hw7,hw8,hOther,hOmitted,u,hu,hwu,huv,huMark,huDegree,huGrade,?_⟩
  intro hyu
  refine ⟨hPure hyu,?_,?_⟩
  · intro hLocal
    obtain ⟨hS4,hSsum,_,hN2,_⟩ := thirteen_ten_local_y_actual_row_grade_profile_round4
      hG hNo14 hLow hGrade hy9 hy5 hLocal (mem_sdiff.mp hu).1 hyu huGrade
    exact ⟨hS4,hSsum,hN2⟩
  · intro hNonlocal
    exact thirteen_ten_nonlocal_y_actual_successor_round4 hG hNo14 hAlpha hLow hGrade hy9 hy5 hNonlocal
#print axioms thirteen_ten_selected_five_mate_actual_rows_round4
end
end Erdos151.Order67.ElevenHighThirteen
