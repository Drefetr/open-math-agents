import WitnessOrder.Bridge
import Prescription.Sixty

/-! Transport extract. The order-from-limits corollary is not used here. -/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

theorem from_four (k : Order67.Reduction.K4Free (toOrderGraph Q)) :
    Q.CliqueFree 4 := by
  intro S c
  let f := (equivFinOfCardEq c.card_eq).symm
  have adj (i j : Fin 4) (ne : i ≠ j) : Q.Adj (f i) (f j) :=
    c.isClique (f i).property (f j).property fun h => ne (f.injective (Subtype.ext h))
  exact k _ _ _ _ (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 0 3 (by decide))
    ⟨adj 1 2 (by decide),adj 2 3 (by decide),adj 3 1 (by decide)⟩

open Order67.Exterior41

private theorem counted (J : Host) : Erdos151.GeneralLower.twice (ofOrderGraph J) = Order67.Exterior41.twice J := by
  have degree (v : Fin 67) : Order67.Reduction.degree J v = graphDegree (ofOrderGraph J) v :=
    orderCount_eq_gcount (fun y => J.adj v y)
  rw [← sum_degree]
  unfold total Erdos151.GeneralLower.twice
  simp_rw [degree]
  have allVertices : (List.finRange 67).toFinset = (Finset.univ : Finset (Fin 67)) := by
    ext x
    simp
  rw [← allVertices, List.sum_toFinset _ (List.nodup_finRange 67)]

end
end Erdos151.GeneralLower.Order27
