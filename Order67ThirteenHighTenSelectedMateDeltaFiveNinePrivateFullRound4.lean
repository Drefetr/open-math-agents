import Order67ThirteenHighTenSelectedMateDeltaFiveResidualMeetsRowRound4
/-! A grade-nine low-row private replacement must be a full omitted column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_grade_nine_private_is_full_column_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a p : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) (ha : a ∈ bareRow G y \ H)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hpv : p ≠ v)
    (hpPrivate : OrdinaryPrivateAt G (bareRow G y) a p) :
    p ∈ (((H \ K).erase v).erase z).erase u ∧
      bareContacts G (K ∩ H) p = 2 ∧ bareContacts G (K \ H) p = 0 := by
  have hyT := mem_of_mem_erase hy
  have hy9 := hOther y hyT (mem_erase.mp hy).1
  have hpy : p ≠ y := by
    intro he
    subst p
    let A := bareRow G y
    have haA : a ∈ A := (mem_sdiff.mp ha).1
    have hA9 : A.card = 9 := (bare_row_card y).trans hy9
    obtain ⟨r,hr⟩ := card_pos.mp (by rw [card_erase_of_mem haA,hA9]; decide : 0 < (A.erase a).card)
    have hrA := mem_of_mem_erase hr
    exact hpPrivate.2.2 r hrA (mem_erase.mp hr).1 (mem_filter.mp hrA).2.1
  have hpw : p ≠ w := by intro he; subst p; omega
  have hpK : p ∉ K := by
    intro hpK
    have hpS : p ∈ ((K ∩ H).erase w).erase y :=
      mem_erase.mpr ⟨hpy,mem_erase.mpr ⟨hpw,mem_inter.mpr ⟨hpK,hpH⟩⟩⟩
    have hMeet := thirteen_ten_delta_five_residual_selected_meets_high_row_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY p hpS
    have hPos : 0 < ((bareRow G y ∩ H).filter (Bare G p)).card := by
      change 0 < bareContacts G (bareRow G y ∩ H) p
      omega
    obtain ⟨r,hr⟩ := card_pos.mp hPos
    have hrR := (mem_filter.mp hr).1
    have hpr := (mem_filter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 (mem_inter.mp hrR).2
    exact hpPrivate.2.2 r (mem_inter.mp hrR).1 hra hpr.1
  have hpz : p ≠ z := by
    intro he
    subst p
    have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
    have hz8 := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade hzH hz7
    omega
  have hpu : p ≠ u := by intro he; subst p; omega
  have hpFull : p ∈ (((H \ K).erase v).erase z).erase u :=
    mem_erase.mpr ⟨hpu,mem_erase.mpr ⟨hpz,mem_erase.mpr ⟨hpv,mem_sdiff.mpr ⟨hpH,hpK⟩⟩⟩⟩
  have hCol := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact p hpFull
  exact ⟨hpFull,hCol.1,hCol.2⟩

#print axioms thirteen_ten_delta_five_grade_nine_private_is_full_column_round4
end
end Erdos151.Order67.ElevenHighThirteen
