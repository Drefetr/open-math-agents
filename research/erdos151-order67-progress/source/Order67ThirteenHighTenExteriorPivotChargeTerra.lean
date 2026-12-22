import Order67ThirteenHighTenExteriorChargeBudgetTerra
import Order67ThirteenHighTenExteriorPivotEndpoint

/-! Actual original pivot supplies the terminal and exterior singleton. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open scoped Classical

theorem eight_exterior_pivot_charge_budget {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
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
      m+j≤3 ∧ 20+bareDegree G y+
        (∑ q ∈ P.erase y, (bareContacts G H q-2-
          (if bareContacts G H q+bareContacts G (e.J∩H) w≤5 then 1 else 0))) ≤ 24+2*m+j := by
  intro P
  obtain ⟨I,e,w,h10,h4,hxJ,hwJ,hInsert,hRetain⟩ :=
    eight_exterior_pivot_endpoint ctx h13 ha hxH h8 hy caseY
  have hPc : P.card=8 := h8
  have hExt : (H \ P).card=5 := by rw [card_sdiff_of_subset (filter_subset _ _),h13,hPc]
  have hK : e.J∩H ⊆ H \ P := by rw [hInsert]; exact subset_insert _ _
  have hInd : G.IsIndepSet (↑P : Set (Fin 67)) := by
    intro z hz v hv hne
    apply TwelveHighUpper.bare_row_independent (G:=G) x _ _ hne
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  refine ⟨I,e,w,h10,h4,hxJ,hwJ,hInsert,?_⟩
  exact eight_terminal_exterior_charge_budget ctx e ha h10 h4 hxJ hxH hx10 hy hRetain hExt hInsert hK hInd

#print axioms eight_exterior_pivot_charge_budget
end Erdos151.Order67.RankTenJoint
