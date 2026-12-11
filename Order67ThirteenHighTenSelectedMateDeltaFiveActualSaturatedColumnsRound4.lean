import Order67ThirteenHighTenSelectedMateDeltaFiveAddedNineMateRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveFourRowsSaturateRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveFourColumnsExactRound4
/-! The unique grade-nine replacement is an actual full omitted high column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_actual_three_columns_saturated_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a x q : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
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
    (hxH : x ∈ H) (hqH : q ∈ H) (hxv : x ≠ v) (hqv : q ≠ v)
    (hx : OrdinaryPrivateAt G (bareRow G y) a x)
    (hq : OrdinaryPrivateAt G (bareRow G y) a q)
    (hPair : (bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
      (bareDegree G x = 9 ∧ bareDegree G q = 8))    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJshape : J = insert x (insert q ((bareRow G y).erase a)))
    (hOtherCap : ∀ t, t ∉ J → t ≠ y → bareContacts G J t ≤ 2) :
    ∃ p, (p = x ∨ p = q) ∧ bareDegree G p = 9 ∧
      p ∈ (((H \ K).erase v).erase z).erase u ∧
      spokes G H p = 6 ∧ PureAt G p ∧ Bare G p u ∧
      (∀ t ∈ ((K ∩ H).erase w).erase y,
        bareContacts G (J ∩ H) t = 2 ∧ bareContacts G J t = 2 ∧
        bareContacts G (J \ H) t = 0) := by
  let S := ((K ∩ H).erase w).erase y
  let R := bareRow G y ∩ H
  have hxJ : x ∈ J := by rw [hJshape]; simp
  have hqJ : q ∈ J := by rw [hJshape]; simp
  have hRowsub : R ⊆ J := by
    intro r hr
    have hrRow := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hrA : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
    rw [hJshape]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ hrA,hrRow⟩))
  obtain ⟨ p,hpX,hp9,hpFull,hp2,hp0,hp6,hpPure,hpu⟩ :=
    thirteen_ten_delta_five_added_nine_has_mate_round4 hG hNo14 hAlpha hLow hGrade
      hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8 hw hw8 hw7 hOther hDelta
      hz hzContact hu hwu huContact huGrade hy hy5 hNoVY ha hxH hqH hxv hqv hx hq hPair
      hJ hRowsub hxJ hqJ
  have hpJ : p ∈ J := by rcases hpX with rfl | rfl <;> assumption
  have hpNotRow : p ∉ bareRow G y := by
    rcases hpX with rfl | rfl
    · exact hx.1
    · exact hq.1
  have hpHout := (mem_erase.mp (mem_erase.mp (mem_erase.mp hpFull).2).2).2
  have hpH := (mem_sdiff.mp hpHout).1
  have hpK := (mem_sdiff.mp hpHout).2
  have hWmiss : ¬ Bare G p w := by
    intro h
    have hwRow : w ∈ bareRow G p ∩ H :=
      mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _,h⟩,(mem_inter.mp hw).2⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH hpH hp9 w hwRow hw7
  have hYmiss : ¬ Bare G p y := by
    intro h
    have hflip : Bare G y p := ⟨ h.1.symm,fun ⟨ r,hrp,hry⟩ => h.2 ⟨ r,hry,hrp⟩⟩
    exact hpNotRow (mem_filter.mpr ⟨ mem_univ _,hflip⟩)
  have hpS2 : bareContacts G S p = 2 := by
    have he := thirteen_ten_erase_selected_mark_contact_exact_round4 (mem_of_mem_erase hy) hWmiss
    simp only [hYmiss,if_false] at he
    change bareContacts G S p = bareContacts G (K ∩ H) p at he
    omega
  have hFour := thirteen_ten_delta_five_deficient_root_miss_four_columns_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
  change S.card = 3 ∧ R.card = 4 ∧ (∀ r ∈ R, bareContacts G S r = 1) ∧
    (∀ t ∈ S, bareContacts G H t = 3) at hFour
  have hNoK (r : Fin 67) (hrH : r ∈ H) (hrv : r ≠ v)
      (hrPriv : OrdinaryPrivateAt G (bareRow G y) a r) (hr9 : bareDegree G r = 9) : r ∉ K := by
    have hf := thirteen_ten_delta_five_grade_nine_private_is_full_column_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY ha hrH hr9 hrv hrPriv
    exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hf.1).2).2).2).2
  have hSnoJ (t : Fin 67) (ht : t ∈ S) : t ∉ J := by
    have htTw := (mem_erase.mp ht).2
    have htT := (mem_erase.mp htTw).2
    have htK := (mem_inter.mp htT).1
    have htw := (mem_erase.mp htTw).1
    have ht9 := hOther t htT htw
    intro htJ
    rw [hJshape] at htJ
    rcases mem_insert.mp htJ with he | htJ
    · subst t; exact hNoK x hxH hxv hx ht9 htK
    rcases mem_insert.mp htJ with he | htJ
    · subst t; exact hNoK q hqH hqv hq ht9 htK
    have hyr := (mem_filter.mp (mem_erase.mp htJ).2).2
    exact hK (mem_inter.mp (mem_of_mem_erase hy)).1 htK hyr.1.ne hyr.1
  have hCaps : ∀ t ∈ S, bareContacts G J t ≤ 2 := by
    intro t ht
    exact hOtherCap t (hSnoJ t ht) (mem_erase.mp ht).1
  have hpR : p ∉ R := fun h => hpNotRow (mem_inter.mp h).1
  have hRJ : R ⊆ J ∩ H := by
    intro r hr; exact mem_inter.mpr ⟨ hRowsub hr,(mem_inter.mp hr).2⟩
  have hResult := thirteen_ten_four_rows_and_full_column_saturate_round4 hFour.1 hFour.2.1 hpR
    hRJ (mem_inter.mpr ⟨ hpJ,hpH⟩) hFour.2.2.1 hpS2 hCaps
  exact ⟨ p,hpX,hp9,hpFull,hp6,hpPure,hpu,hResult⟩

#print axioms thirteen_ten_delta_five_actual_three_columns_saturated_round4
end
end Erdos151.Order67.ElevenHighThirteen
