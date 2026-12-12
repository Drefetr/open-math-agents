import Order67ThirteenHighElevenWordRowPayments
import Order67ThirteenHighElevenLowWord101

/-! Every sparse coefficient list used by the first signed certificate has distinct keys. -/
namespace Erdos151.Order67.RankElevenLowWord

theorem graph101_distinct_costs : distinctCosts graph101 := by
  have h : ∀ i : Fin 13, ((graph101.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms graph101_distinct_costs
end Erdos151.Order67.RankElevenLowWord
