import Order67ThirteenHighTenSelectedMateDeltaFiveRootLowGradePrivateSwapRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootFullPrivateSwapRound4
/-! No low-row private pair in the deficient-mate branch can include the old root and another high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_low_private_root_high_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y p a : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (ha : a ∈ bareRow G y \ H) (hpH : p ∈ H) (hpv : p ≠ v)
    (hvPrivate : OrdinaryPrivateAt G (bareRow G y) a v)
    (hpPrivate : OrdinaryPrivateAt G (bareRow G y) a p)
    (hVPmiss : ¬ G.Adj v p) : False := by
  by_cases hp8 : bareDegree G p ≤ 8
  · exact thirteen_ten_delta_five_low_private_root_low_grade_impossible_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
        hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY hHighSum ha hpH hp8 hpv hvPrivate hpPrivate hVPmiss
  have hp9 : bareDegree G p = 9 := by have hh := hGrade p hpH; omega
  by_cases hpK : p ∈ K
  · have hpw : p ≠ w := by intro he; subst p; omega
    have hpy : p ≠ y := by
      intro he
      subst p
      let A := bareRow G y
      have haA : a ∈ A := (mem_sdiff.mp ha).1
      have hy9 := hOther y (mem_of_mem_erase hy) (mem_erase.mp hy).1
      have hA9 : A.card = 9 := (bare_row_card y).trans hy9
      obtain ⟨q,hq⟩ := card_pos.mp (by rw [card_erase_of_mem haA,hA9]; decide : 0 < (A.erase a).card)
      have hqA := mem_of_mem_erase hq
      have hqa := (mem_erase.mp hq).1
      have hyq := (mem_filter.mp hqA).2
      exact hpPrivate.2.2 q hqA hqa hyq.1
    let T := K ∩ H
    let S := (T.erase w).erase y
    have hpS : p ∈ S := mem_erase.mpr ⟨hpy,mem_erase.mpr ⟨hpw,mem_inter.mpr ⟨hpK,hpH⟩⟩⟩
    have hyT := mem_of_mem_erase hy
    have hyw := (mem_erase.mp hy).1
    have hS3 : S.card = 3 := by
      have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨hyw,hyT⟩
      change ((T.erase w).erase y).card = 3
      rw [card_erase_of_mem hyTw,card_erase_of_mem hw]
      change (K ∩ H).card - 1 - 1 = 3
      omega
    have huOuter := (mem_erase.mp hu).2
    have huH := (mem_sdiff.mp (mem_erase.mp huOuter).2).1
    have huv := (mem_erase.mp huOuter).1
    have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
    have hWone : (H.filter (Bare G w)).card ≤ 1 := by
      change bareContacts G H w ≤ 1
      omega
    have huF : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
    have hNoVW : ¬ Bare G v w := by
      intro hvw
      have hwv : Bare G w v := ⟨hvw.1.symm,fun ⟨q,hqw,hqv⟩ => hvw.2 ⟨q,hqv,hqw⟩⟩
      have hvF : v ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hwv⟩
      exact huv (card_le_one.mp hWone u huF v hvF)
    obtain ⟨_,hVcontacts,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
      hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
        (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
    have hSub : T.filter (Bare G v) ⊆ S := by
      intro q hq
      have hqT := (mem_filter.mp hq).1
      have hvq := (mem_filter.mp hq).2
      have hqw : q ≠ w := by intro he; subst q; exact hNoVW hvq
      have hqy : q ≠ y := by intro he; subst q; exact hNoVY hvq.1
      exact mem_erase.mpr ⟨hqy,mem_erase.mpr ⟨hqw,hqT⟩⟩
    have hFilterEq : T.filter (Bare G v) = S := by
      apply eq_of_subset_of_card_le hSub
      change S.card ≤ bareContacts G T v
      change bareContacts G T v = 3 at hVcontacts
      omega
    have hvp : Bare G v p := by
      have hpF : p ∈ T.filter (Bare G v) := hFilterEq.symm ▸ hpS
      exact (mem_filter.mp hpF).2
    exact hVPmiss hvp.1
  · have huOuter := (mem_erase.mp hu).2
    have huv := (mem_erase.mp huOuter).1
    have hpu : p ≠ u := by intro he; subst p; omega
    have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
    have hzGrade := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade hzH hz7
    have hpz : p ≠ z := by intro he; subst p; omega
    have hp : p ∈ (((H \ K).erase v).erase z).erase u :=
      mem_erase.mpr ⟨hpu,mem_erase.mpr ⟨hpz,mem_erase.mpr ⟨hpv,mem_sdiff.mpr ⟨hpH,hpK⟩⟩⟩⟩
    exact thirteen_ten_delta_five_low_private_root_full_column_impossible_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
        hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY hHighSum ha hp hvPrivate hpPrivate hVPmiss

#print axioms thirteen_ten_delta_five_low_private_root_high_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
