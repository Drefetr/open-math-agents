import Order67ThirteenHighTenSelectedMateSuccessorTwoFullInsertionRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveFourColumnsRound4
/-! A low-drop successor cannot add two full omitted-high columns. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_five_two_full {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_two_full_columns_successor_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y x q : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70)
    (hDisj : Disjoint J K) (hRowsub : (bareRow G y ∩ H) ⊆ J)
    (hx : x ∈ (((H \ K).erase v).erase z).erase u)
    (hq : q ∈ (((H \ K).erase v).erase z).erase u)
    (hxJ : x ∈ J) (hqJ : q ∈ J) (hxq : x ≠ q)
    (hxNotRow : x ∉ bareRow G y) (hqNotRow : q ∉ bareRow G y) : False := by
  let T := K ∩ H
  let S := (T.erase w).erase y
  let R := bareRow G y ∩ H
  have hyT := mem_of_mem_erase hy
  obtain ⟨hS3,hR4,hRcross,_⟩ := thirteen_ten_delta_five_deficient_root_miss_four_columns_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
  have huOuter := (mem_erase.mp hu).2
  have huH := (mem_sdiff.mp (mem_erase.mp huOuter).2).1
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have hwU : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
  have hWmiss (p : Fin 67) (hpH : p ∈ H) (hpu : p ≠ u) : ¬ Bare G p w := by
    intro hpw
    have hpW : p ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hpH,bare_flip_five_two_full hpw⟩
    have he := card_le_one.mp hWone u hwU p hpW
    exact hpu he.symm
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  have hFullCross (p : Fin 67) (hp : p ∈ (((H \ K).erase v).erase z).erase u)
      (hpNot : p ∉ bareRow G y) : 2 ≤ bareContacts G S p := by
    have hpu : p ≠ u := (mem_erase.mp hp).1
    have hpHout := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp).2).2).2
    have hpH := (mem_sdiff.mp hpHout).1
    have hpYmiss : ¬ Bare G p y := by
      intro hpy
      have hyp := bare_flip_five_two_full hpy
      exact hpNot (mem_filter.mpr ⟨mem_univ p,hyp⟩)
    have hpContact := (hCols p hp).1
    have hErase := thirteen_ten_erase_selected_mark_contact_exact_round4 hyT (hWmiss p hpH hpu)
    simp only [hpYmiss,if_false,add_zero] at hErase
    change bareContacts G S p = bareContacts G T p at hErase
    change bareContacts G T p = 2 at hpContact
    omega
  have hSout : S ⊆ univ \ J := by
    intro t ht
    have htT := mem_of_mem_erase (mem_of_mem_erase ht)
    have htK := (mem_inter.mp htT).1
    have htJ : t ∉ J := fun hj => (disjoint_left.mp hDisj) hj htK
    exact mem_sdiff.mpr ⟨mem_univ t,htJ⟩
  have hyS : y ∉ S := by simp [S]
  have hxR : x ∉ R := fun hr => hxNotRow (mem_inter.mp hr).1
  have hqR : q ∉ R := fun hr => hqNotRow (mem_inter.mp hr).1
  exact thirteen_ten_raw_seventy_two_full_column_insertion_impossible_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap hS3 hSout hyS hR4 hRowsub
      hxJ hqJ hxq hxR hqR hRcross (hFullCross x hx hxNotRow) (hFullCross q hq hqNotRow)

#print axioms thirteen_ten_delta_five_two_full_columns_successor_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
