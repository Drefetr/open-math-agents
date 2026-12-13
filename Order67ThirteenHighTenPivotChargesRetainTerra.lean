import Order67ThirteenHighTenExteriorPivotChargeTerra
import Order67ThirteenHighTenExteriorActualMissTerra

/-! Both omitted-row charges for one physical pivot terminal. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_exterior_pivot_two_charges_retain {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x y : Fin 67} (ctx : ManyHigh.Context G H) (h13 : H.card=13)
    (ha : G.indepNum=10) (hxH : x∈H) (hx10 : bareDegree G x=10)
    (h8 : bareContacts G H x=8) (hy : y∈H.filter (Bare G x))
    (caseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) :
    let P := H.filter (Bare G x)
    ∃ (I : Finset (Fin 67)) (e : Endpoint G H I) (w : Fin 67),
      e.J.card=10 ∧ e.width=4 ∧ x∈e.J ∧ w∉e.J ∧
      H \ P = insert w (e.J∩H) ∧ bareDegree G y ≤ bareContacts G e.J y + 1 ∧
      let S := (e.J∩H).erase x
      let m := (S.filter fun z => bareDegree G z=10).card
      let j := (S.filter fun z => bareDegree G z=9).card
      let c := bareContacts G P w
      let t := bareContacts G (e.J∩H) w
      m+j≤3 ∧
      20+bareDegree G y+
        (∑ q ∈ P.erase y, (bareContacts G H q-2-
          (if bareContacts G H q+t≤5 then 1 else 0))) ≤ 24+2*m+j ∧
      20+bareDegree G y+((∑ q ∈ P.erase y,(bareContacts G H q-2))-c) ≤ 24+2*m+j := by
  intro P
  obtain ⟨I,e,w,h10,h4,hxJ,hwJ,hA,hRetain⟩ :=
    eight_exterior_pivot_endpoint ctx h13 ha hxH h8 hy caseY
  let S := (e.J∩H).erase x
  let m := (S.filter fun z => bareDegree G z=10).card
  let j := (S.filter fun z => bareDegree G z=9).card
  let c := bareContacts G P w
  let t := bareContacts G (e.J∩H) w
  have hInd : G.IsIndepSet (↑P : Set (Fin 67)) := by
    intro z hz v hv hne
    apply TwelveHighUpper.bare_row_independent (G:=G) x _ _ hne
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hPc : P.card=8 := h8
  have hExt : (H \ P).card=5 := by rw [card_sdiff_of_subset (filter_subset _ _),h13,hPc]
  have hK : e.J∩H ⊆ H \ P := by rw [hA]; exact subset_insert _ _
  have hCharge := eight_terminal_exterior_charge_budget ctx e ha h10 h4 hxJ hxH hx10 hy hRetain hExt hA hK hInd
  change m+j≤3 ∧ 20+bareDegree G y+
    (∑ q ∈ P.erase y,(bareContacts G H q-2-
      (if bareContacts G H q+t≤5 then 1 else 0))) ≤ 24+2*m+j at hCharge
  have hRaw := eight_terminal_actual_grade_budget ctx e ha h10 h4 hxJ hxH hx10 hy hRetain
  change m+j≤3 ∧ 20+bareDegree G y+
    (∑ q∈P.erase y,(bareContacts G e.J q-2))≤24+2*m+j at hRaw
  have hPt (q : Fin 67) (hq : q∈P.erase y) :=
    eight_exterior_row_actual_miss hInd (mem_erase.mp hq).2 inter_subset_left hA
  have hSum := sum_le_sum hPt
  simp only [sum_add_distrib] at hSum
  have hMiss : (∑ q∈P.erase y,if Bare G q w then 1 else 0) ≤ c := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro q hq
    obtain ⟨hqP,hqB⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_erase.mp hqP).2,RankTwelveCrossing.flipBare hqB⟩
  refine ⟨I,e,w,h10,h4,hxJ,hwJ,hA,hRetain,hCharge.1,hCharge.2,?_⟩
  change 20+bareDegree G y+((∑ q ∈ P.erase y,(bareContacts G H q-2))-c) ≤ 24+2*m+j
  omega

#print axioms eight_exterior_pivot_two_charges_retain
end Erdos151.Order67.RankTenJoint
