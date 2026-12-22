import Order67ThirteenHighTenExteriorPivotTwoChargesTerra
import Order67ThirteenHighTenExteriorGradeIncidenceTerra

/-! Complete actual-pivot exterior budget and crossing inequalities. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_exterior_pivot_full_ledger {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x y : Fin 67} (ctx : ManyHigh.Context G H) (h13 : H.card=13)
    (ha : G.indepNum=10) (hxH : x∈H) (hx10 : bareDegree G x=10)
    (h8 : bareContacts G H x=8) (hy : y∈H.filter (Bare G x))
    (caseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) :
    let P := H.filter (Bare G x)
    ∃ (I : Finset (Fin 67)) (e : Endpoint G H I) (w : Fin 67),
      e.J.card=10 ∧ e.width=4 ∧ x∈e.J ∧ w∉e.J ∧
      H \ P = insert w (e.J∩H) ∧
      let S := (e.J∩H).erase x
      let m := (S.filter fun z => bareDegree G z=10).card
      let j := (S.filter fun z => bareDegree G z=9).card
      let c := bareContacts G P w
      let t := bareContacts G (e.J∩H) w
      m+j≤3 ∧ t≤3 ∧ 5*m+2*j+c ≤ (∑ q∈P,bareContacts G H q)-8+t ∧
      c+4*m+j ≤ (∑ q∈P,bareContacts G H q)-8 ∧
      20+bareDegree G y+
        (∑ q ∈ P.erase y, (bareContacts G H q-2-
          (if bareContacts G H q+t≤5 then 1 else 0))) ≤ 24+2*m+j ∧
      20+bareDegree G y+((∑ q ∈ P.erase y,(bareContacts G H q-2))-c) ≤ 24+2*m+j := by
  intro P
  obtain ⟨I,e,w,h10,h4,hxJ,hwJ,hA,hCharge⟩ :=
    eight_exterior_pivot_two_charge_budgets ctx h13 ha hxH hx10 h8 hy caseY
  have hP : P=H.filter (Bare G x) := rfl
  have hPc : P.card=8 := h8
  have hInd : G.IsIndepSet (↑P : Set (Fin 67)) := by
    intro z hz v hv hne
    apply TwelveHighUpper.bare_row_independent (G:=G) x _ _ hne
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hxK : x∈e.J∩H := mem_inter.mpr ⟨hxJ,hxH⟩
  have hwK : w∉e.J∩H := fun h => hwJ (mem_inter.mp h).1
  have hwP : w∉P := by
    have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
    exact (mem_sdiff.mp hwA).2
  have hwH : w∈H := by
    have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
    exact (mem_sdiff.mp hwA).1
  have hNo : ¬ Bare G w x := by
    intro h
    exact hwP (mem_filter.mpr ⟨hwH,RankTwelveCrossing.flipBare h⟩)
  have hTsub : (e.J∩H).filter (Bare G w) ⊆ (e.J∩H).erase x := by
    intro z hz
    obtain ⟨hzK,hzB⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun hzx => hNo (hzx ▸ hzB),hzK⟩
  have hT := card_le_card hTsub
  have hEc : (e.J∩H).card=4 := h4
  rw [card_erase_of_mem hxK,hEc] at hT
  have ht : bareContacts G (e.J∩H) w≤3 := by
    change ((e.J∩H).filter (Bare G w)).card≤3
    omega
  have hc := eight_exterior_grade_incidence_budget ctx h13 ha hP hPc hInd hxK hwK hA
    inter_subset_left inter_subset_right e.independent
  refine ⟨I,e,w,h10,h4,hxJ,hwJ,hA,?_⟩
  exact ⟨hCharge.1,ht,hc.1,hc.2,hCharge.2.1,hCharge.2.2⟩

#print axioms eight_exterior_pivot_full_ledger
end Erdos151.Order67.RankTenJoint
