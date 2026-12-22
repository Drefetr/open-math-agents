import Order67ThirteenHighTenSelectedMateDeltaFiveFourColumnsRound4
import Order67ThirteenHighTenSelectedMateFourColumnDoubleMissRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootNeighborsRound4
/-! The old root cannot see both high replacements at a low row anchor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_deficient_root_cannot_see_two_private_highs_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a x q : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v) (hKeep8 : 8 ≤ bareContacts G K v)
    (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) (ha : a ∈ bareRow G y \ H)
    (hxH : x ∈ H) (hqH : q ∈ H) (hxq : x ≠ q)
    (hx : OrdinaryPrivateAt G (bareRow G y) a x)
    (hq : OrdinaryPrivateAt G (bareRow G y) a q)
    (hvx : G.Adj v x) (hvq : G.Adj v q) : False := by
  let S := ((K ∩ H).erase w).erase y
  let R := bareRow G y ∩ H
  obtain ⟨hS3,hR4,hCross,hCap⟩ := thirteen_ten_delta_five_deficient_root_miss_four_columns_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
      hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
  obtain ⟨hSelected,_⟩ := thirteen_ten_grade_nine_root_high_neighbors_selected_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hv9 hv6 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hPure := thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hGrade hv9 hv6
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
    have hwv : Bare G w v := ⟨hvw.1.symm,fun ⟨t,htw,htv⟩ => hvw.2 ⟨t,htv,htw⟩⟩
    have hvF : v ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hwv⟩
    exact huv (card_le_one.mp hWone u huF v hvF)
  have hToS (p : Fin 67) (hpH : p ∈ H) (hvp : G.Adj v p) : p ∈ S := by
    have hpK := hSelected p hpH hvp
    have hpw : p ≠ w := by intro he; subst p; exact hNoVW (hPure w hvp)
    have hpy : p ≠ y := by intro he; subst p; exact hNoVY hvp
    exact mem_erase.mpr ⟨hpy,mem_erase.mpr ⟨hpw,mem_inter.mpr ⟨hpK,hpH⟩⟩⟩
  have hxS := hToS x hxH hvx
  have hqS := hToS q hqH hvq
  have hMissX (r : Fin 67) (hr : r ∈ R) : ¬ G.Adj x r := by
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
    exact hx.2.2 r hrA hra
  have hMissQ (r : Fin 67) (hr : r ∈ R) : ¬ G.Adj q r := by
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
    exact hq.2.2 r hrA hra
  have hRH : R ⊆ H := inter_subset_right
  exact thirteen_ten_four_columns_two_missed_three_selected_impossible_round4
    hS3 hR4 hRH hxS hqS hxq hCross (fun t ht => (hCap t ht).le) hMissX hMissQ

#print axioms thirteen_ten_delta_five_deficient_root_cannot_see_two_private_highs_round4
end
end Erdos151.Order67.ElevenHighThirteen
