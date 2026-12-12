import Order67ThirteenHighElevenWordRowPayments

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def graph43 : Certificate := {
  graph := #[0, 6144, 5120, 2560, 1280, 640, 384, 96, 80, 40, 20, 10, 6]
  nines := 8190
  base := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  credits := #[0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
  probes := #[
    [],
    [⟨8064,11,1,[(2,1),(3,1),(4,1),(5,1),(6,1)]⟩],
    [⟨8064,11,1,[(1,1),(3,1),(4,1),(5,1),(6,1)]⟩],
    [⟨8064,11,1,[(1,1),(2,1),(4,1),(5,1),(6,1)]⟩],
    [⟨8064,11,1,[(1,1),(2,1),(3,1),(5,1),(6,1)]⟩],
    [⟨8064,11,1,[(1,1),(2,1),(3,1),(4,1),(6,1)]⟩],
    [⟨8064,11,1,[(1,1),(2,1),(3,1),(4,1),(5,1)]⟩],
    [⟨126,11,1,[(8,1),(9,1),(10,1),(11,1),(12,1)]⟩],
    [⟨126,11,1,[(7,1),(9,1),(10,1),(11,1),(12,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(10,1),(11,1),(12,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(9,1),(11,1),(12,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(9,1),(10,1),(12,1)]⟩],
    [⟨126,11,1,[(7,1),(8,1),(9,1),(10,1),(11,1)]⟩]]
  cap := 1
}

theorem graph43_scores : lowerScore graph43 = 60 ∧ graph43.cap = 1 ∧
    graph43.nines < 8192 ∧ weightsOK graph43 = true := by decide +kernel

theorem graph43_distinct_costs : distinctCosts graph43 := by
  have h : ∀ i : Fin 13, ((graph43.rows i).all (fun p => decide (p.costs.map Prod.fst).Nodup)) = true := by
    decide +kernel
  intro i hi p hp
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨i,hi⟩) p hp)

#print axioms graph43_scores
#print axioms graph43_distinct_costs
end Erdos151.Order67.RankElevenLowWord
