import Order67ThirteenHighTenExteriorActualBudgetTerra
import Order67ThirteenHighTenExteriorRowChargeTerra

/-! Actual endpoint ledger with the omitted-high conditional row charges. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open scoped Classical

theorem eight_terminal_exterior_charge_budget {G : SimpleGraph (Fin 67)}
    {H I : Finset (Fin 67)} {x y w : Fin 67}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (ha : G.indepNum = 10) (hSize : e.J.card = 10) (hWidth : e.width = 4)
    (hxJ : x ∈ e.J) (hxH : x ∈ H) (hx10 : bareDegree G x=10)
    (hy : y ∈ H.filter (Bare G x))
    (hRetain : bareDegree G y ≤ bareContacts G e.J y + 1)
    (hExt : (H \ H.filter (Bare G x)).card=5)
    (hInsert : H \ H.filter (Bare G x) = insert w (e.J ∩ H))
    (hK : e.J ∩ H ⊆ H \ H.filter (Bare G x))
    (hInd : G.IsIndepSet (↑(H.filter (Bare G x)) : Set (Fin 67))) :
    let P := H.filter (Bare G x)
    let S := (e.J ∩ H).erase x
    let m := (S.filter fun z => bareDegree G z=10).card
    let j := (S.filter fun z => bareDegree G z=9).card
    m+j ≤ 3 ∧ 20+bareDegree G y+
      (∑ q ∈ P.erase y, (bareContacts G H q-2-
        (if bareContacts G H q + bareContacts G (e.J∩H) w ≤ 5 then 1 else 0))) ≤
          24+2*m+j := by
  intro P S m j
  have hBasic := eight_terminal_actual_grade_budget ctx e ha hSize hWidth hxJ hxH hx10 hy hRetain
  change m+j ≤ 3 ∧ 20+bareDegree G y+
    (∑ q ∈ P.erase y,(bareContacts G e.J q-2)) ≤ 24+2*m+j at hBasic
  have hCharge : ∀ q ∈ P.erase y,
      bareContacts G H q-2-(if bareContacts G H q + bareContacts G (e.J∩H) w ≤ 5 then 1 else 0)
        ≤ bareContacts G e.J q-2 := by
    intro q hq
    exact eight_exterior_row_charge (filter_subset _ _) hExt hInd (mem_erase.mp hq).2
      hK inter_subset_left hInsert
  have hSum := sum_le_sum hCharge
  exact ⟨hBasic.1,by omega⟩

#print axioms eight_terminal_exterior_charge_budget
end Erdos151.Order67.RankTenJoint
