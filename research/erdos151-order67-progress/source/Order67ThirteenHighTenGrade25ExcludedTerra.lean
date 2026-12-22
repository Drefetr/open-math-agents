import Order67ThirteenHighTenSelectedNineColumnTerra
import Order67ThirteenHighTenGrade25RowsTerra
import Order67ThirteenHighTenGrade25ColumnsConsumeTerra
import Order67ThirteenHighTenPivotThreeGradeShapesTerra
import Order67ThirteenHighTenExteriorFourColumnsCapTerra
import Order67ThirteenHighTenExteriorSelectedColumnTerra
import Order67ThirteenHighTenEqualityChargesTerra
import Order67ThirteenHighTenPivotChargesRetainTerra
import Order67ThirteenHighTenExteriorGradeEightTerra

/-! Single actual pivot excludes equality in the eight-high terminal budget. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem eight_pivot_grade_sum_le_twenty_four {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    bareHighExcess G H (ManyHigh.bareRow G x)≤10 →
      (∑ y∈P,(bareDegree G y-5))≤24 := by
  intro H x hx10 hx8 P hE
  by_contra! hB
  let d := bareContacts G H
  let n := (P.filter fun q => d q=3).card
  let r := (P.filter fun q => bareDegree G q=9).card
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x∈H := by by_contra hh; have := hLow x hh; omega
  have hPc : P.card=8 := hx8
  have hRows := eight_pivot_grade25_rows hG hc hn ha x hx10 hx8 hB hE
  change (∀ q∈P,1≤d q ∧ d q≤3 ∧ bareDegree G q≤9) ∧
    (1≤n ∧ n≤2) ∧ (∑ q∈P,d q)≤16+n ∧ r≤2 ∧
    ∃ y∈P, bareDegree G y=8 ∧ ((d y=2 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (d y=1 ∧ ordinaryContacts G (lows H) y-purity G y=7)) at hRows
  obtain ⟨hThin,hN,hD,hR,y,hy,hy8,hCase⟩ := hRows
  have hy2 : d y≤2 := by rcases hCase with h|h <;> omega
  have hCaseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7) := by
    rcases hCase with h|h
    · exact Or.inr (Or.inl ⟨h.1,hy8,h.2⟩)
    · exact Or.inr (Or.inr ⟨h.1,hy8,h.2⟩)
  obtain ⟨I,e,w,h10,h4,hxJ,hwJ,hA,hRet,hMJ,hStrong,hOther⟩ :=
    eight_exterior_pivot_two_charges_retain ctx hH ha hxH hx10 hx8 hy hCaseY
  let K := e.J∩H
  let S := K.erase x
  let m := (S.filter fun z => bareDegree G z=10).card
  let j := (S.filter fun z => bareDegree G z=9).card
  let k := (S.filter fun z => bareDegree G z=8).card
  let cw := bareContacts G P w
  let t := bareContacts G K w
  have hxK : x∈K := mem_inter.mpr ⟨hxJ,hxH⟩
  have hwK : w∉K := fun h => hwJ (mem_inter.mp h).1
  have hPsub : P⊆H := filter_subset _ _
  have hPind : G.IsIndepSet (↑P : Set (Fin 67)) := by
    intro z hz v hv hne
    apply TwelveHighUpper.bare_row_independent (G:=G) x _ _ hne
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hyOut : y∉e.J := fun hyJ => e.independent hxJ hyJ (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1
  obtain ⟨a,b,c,hab,hac,hbc,hS,hShapes⟩ :=
    eight_pivot_selected_three_grade_shapes ctx e ha h10 h4 hxJ hxH hx10 (mem_filter.mp hy).1 hyOut hy8 hRet
  change S={a,b,c} at hS
  let ca := bareContacts G P a
  let cb := bareContacts G P b
  let cc := bareContacts G P c
  let da := if Bare G a w then 1 else 0
  let db := if Bare G b w then 1 else 0
  let dc := if Bare G c w then 1 else 0
  have hCol := eight_exterior_four_columns_cap (show P=H.filter (Bare G x) from rfl) hPc hPind hxK hwK hA hab hac hbc hS hE
  change ca≤8 ∧ cb≤8 ∧ cc≤8 ∧ cw≤8 ∧ da≤1 ∧ db≤1 ∧ dc≤1 ∧
    (∑ q∈P,d q)=8+cw+ca+cb+cc ∧ (ca-2)+(cb-2)+(cc-2)+(cw-2)≤4 ∧ t=da+db+dc at hCol
  obtain ⟨hca,hcb,hcc,hcw,hda,hdb,hdc,hDsum,hEx,ht⟩ := hCol
  have ht3 : t≤3 := by omega
  have hCharges := eight_thin_row_charge_sums d hy hy2 (fun q hq => (hThin q hq).2.1) ht3
  change (∑ q∈P.erase y,(d q-2))=n ∧
    (∑ q∈P.erase y,(d q-2-(if d q+t≤5 then 1 else 0)))=(if t=3 then n else 0) at hCharges
  change m+j≤3 at hMJ
  change 20+bareDegree G y+(∑ q∈P.erase y,(d q-2-(if d q+t≤5 then 1 else 0)))≤24+2*m+j at hStrong
  change 20+bareDegree G y+((∑ q∈P.erase y,(d q-2))-cw)≤24+2*m+j at hOther
  rw [hCharges.1] at hOther
  rw [hCharges.2] at hStrong
  have hCharge : 28+max (if t=3 then n else 0) (n-cw) ≤ 24+2*m+j := by omega
  have hInc := eight_exterior_grade_incidence_budget ctx hH ha (show P=H.filter (Bare G x) from rfl)
    hPc hPind hxK hwK hA inter_subset_left inter_subset_right e.independent
  change 5*m+2*j+cw≤(∑ q∈P,d q)-8+t ∧ cw+4*m+j≤(∑ q∈P,d q)-8 at hInc
  have hInc8 := eight_exterior_grade_eight_incidence_budget ctx hH ha (show P=H.filter (Bare G x) from rfl)
    hPc hPind hxK hwK hA inter_subset_left inter_subset_right e.independent
  change 5*m+2*j+k+cw≤(∑ q∈P,d q)-8+t at hInc8
  have haS : a∈S := by rw [hS]; simp
  have hbS : b∈S := by rw [hS]; simp
  have hcS : c∈S := by rw [hS]; simp
  have hAK : a∈K := (mem_erase.mp haS).2
  have hBK : b∈K := (mem_erase.mp hbS).2
  have hCK : c∈K := (mem_erase.mp hcS).2
  have hCap (z : Fin 67) (hz : z∈K) : bareDegree G z ≤ 7+bareContacts G P z+(if Bare G z w then 1 else 0) := by
    have hCross := eight_exterior_selected_high_crossing hPsub hA inter_subset_left e.independent hz
    have hSp := seven_spokes ctx hH ha z (mem_inter.mp hz).2
    have hCut := (ManyHigh.bare_row_cut (G:=G) (H:=H) z).1
    rw [(ManyHigh.bare_row_cut (G:=G) (H:=H) z).2] at hCut
    change bareContacts G H z+spokes G H z=bareDegree G z at hCut
    omega
  have hGrade (z : Fin 67) (hz : z∈P) : bareDegree G z≤9 := (hThin z hz).2.2
  have hOver (z : Fin 67) (hz : z∈K) (hz10 : bareDegree G z=10) :
      19≤3*bareContacts G P z+5*(if Bare G z w then 1 else 0) :=
    eight_exterior_selected_grade_ten_column ctx ha hPsub hA inter_subset_left e.independent hz hz10 hGrade hR
  have hNineColumn (z : Fin 67) (hz : z∈K) (hz9 : bareDegree G z=9)
      (hNo : ¬Bare G z w) : bareContacts G P z≠2 :=
    eight_exterior_selected_grade_nine_column ctx ha hPsub hA
      inter_subset_left inter_subset_right e.independent hz hz9 hGrade hNo
  have hnCase : n=1 ∨ n=2 := by omega
  have hTotal : ca+cb+cc+cw≤8+n := by omega
  have hCross1 : cw+4*m+j≤ca+cb+cc+cw := by omega
  have hCross2 : cw+5*m+2*j+k≤ca+cb+cc+cw+t := by omega
  have hAgrade := hCap a hAK
  have hBgrade := hCap b hBK
  have hCgrade := hCap c hCK
  have finish (s : Nat) (hs : s<4)
      (hga : bareDegree G a=Grade25Columns.grade s 0)
      (hgb : bareDegree G b=Grade25Columns.grade s 1)
      (hgc : bareDegree G c=Grade25Columns.grade s 2)
      (hm : m=Grade25Columns.tens s) (hj : j=Grade25Columns.nines s) (hk : k=Grade25Columns.eights s) : False := by
    apply Grade25Columns.four_columns_impossible hnCase (by omega : ca<9) (by omega : cb<9)
      (by omega : cc<9) (by omega : cw<9) (by omega : da<2) (by omega : db<2) (by omega : dc<2) hs
    · exact hTotal
    · exact hEx
    · simpa [ca,da,←hga] using hAgrade
    · simpa [cb,db,←hgb] using hBgrade
    · simpa [cc,dc,←hgc] using hCgrade
    · intro hg
      have hh : bareDegree G a=10 := by omega
      change 19≤3*bareContacts G P a+5*(if Bare G a w then 1 else 0)
      exact hOver a hAK hh
    · intro hg
      have hh : bareDegree G b=10 := by omega
      change 19≤3*bareContacts G P b+5*(if Bare G b w then 1 else 0)
      exact hOver b hBK hh
    · intro hg
      have hh : bareDegree G c=10 := by omega
      change 19≤3*bareContacts G P c+5*(if Bare G c w then 1 else 0)
      exact hOver c hCK hh
    · intro hg
      by_cases he : Bare G a w
      · right; simp [da,he]
      · left
        change bareContacts G P a ≠ 2
        exact hNineColumn a hAK (by omega) he
    · intro hg
      by_cases he : Bare G b w
      · right; simp [db,he]
      · left
        change bareContacts G P b ≠ 2
        exact hNineColumn b hBK (by omega) he
    · intro hg
      by_cases he : Bare G c w
      · right; simp [dc,he]
      · left
        change bareContacts G P c ≠ 2
        exact hNineColumn c hCK (by omega) he
    · rw [←hm,←hj]; exact hCross1
    · rw [←hm,←hj,←hk,←ht]; exact hCross2
    · rw [←hm,←hj,←ht]; exact hCharge
  rcases hShapes with h0|h1|h2|h3
  · obtain ⟨hga,hgb,hgc⟩ := h0
    apply finish 0 (by decide) (by simpa [Grade25Columns.grade] using hga)
      (by simpa [Grade25Columns.grade] using hgb) (by simpa [Grade25Columns.grade] using hgc)
      <;> simp [m,j,k,S,hS,filter_insert,filter_singleton,hab,hac,hbc,hga,hgb,hgc,Grade25Columns.tens,Grade25Columns.nines,Grade25Columns.eights]
  · obtain ⟨hga,hgb,hgc⟩ := h1
    apply finish 1 (by decide) (by simpa [Grade25Columns.grade] using hga)
      (by simpa [Grade25Columns.grade] using hgb) (by simpa [Grade25Columns.grade] using hgc)
      <;> simp [m,j,k,S,hS,filter_insert,filter_singleton,hab,hac,hbc,hga,hgb,hgc,Grade25Columns.tens,Grade25Columns.nines,Grade25Columns.eights]
  · obtain ⟨hga,hgb,hgc⟩ := h2
    apply finish 2 (by decide) (by simpa [Grade25Columns.grade] using hga)
      (by simpa [Grade25Columns.grade] using hgb) (by simpa [Grade25Columns.grade] using hgc)
      <;> simp [m,j,k,S,hS,filter_insert,filter_singleton,hab,hac,hbc,hga,hgb,hgc,Grade25Columns.tens,Grade25Columns.nines,Grade25Columns.eights]
  · obtain ⟨hga,hgb,hgc⟩ := h3
    apply finish 3 (by decide) (by simpa [Grade25Columns.grade] using hga)
      (by simpa [Grade25Columns.grade] using hgb) (by simpa [Grade25Columns.grade] using hgc)
      <;> simp [m,j,k,S,hS,filter_insert,filter_singleton,hab,hac,hbc,hga,hgb,hgc,Grade25Columns.tens,Grade25Columns.nines,Grade25Columns.eights]

#print axioms eight_pivot_grade_sum_le_twenty_four
end Erdos151.Order67.RankTenJoint
