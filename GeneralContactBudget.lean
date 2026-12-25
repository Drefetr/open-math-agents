import GeneralSafeDensity
import GeneralCap14Repair

/-!
# Obstruction to the raw contact budget

The total budget in ContactSources is stronger than the desired scalar
bound. In fact, on a K₄-free graph of literal cap 14 at order at least 85,
even the *clipped* sum exceeds this budget. This argument uses no witness,
completion, signing, terminal colouring or Ramsey-value assumption.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset SimpleGraph Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem clipped_floor (G : SimpleGraph (Fin n)) (v : Fin n) :
    graphContactFloorSum G v = (clippedTo G univ v : ℤ) := by
  have outsiders : graphCoverOutsiders G v = coverOutsiders G v := by
    ext x
    simp [graphCoverOutsiders,coverOutsiders]
  have bare (x : Fin n) : graphContactB G v x = contactB G v x := by
    unfold graphContactB contactB
    rw [neighborFinset_eq_filter,filter_filter]
    rfl
  rw [graphContactFloorSum,outsiders,clippedTo,inter_univ,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [graphContactLambda2,contactLambda2,bare]
  rfl

private theorem degree_bill {d b : ℕ} (hd : d ≤ 14) (hb : b ≤ d) :
    24*d ≤ 104 + (4*(84-d) - repairBill d b) := by
  have check : ((List.range 15).all fun i =>
      (List.range (i+1)).all fun j => decide (24*i ≤ 104 + (4*(84-i) - repairBill i j))) = true :=
    by decide +kernel
  have row := List.all_eq_true.mp check d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega)))

theorem floor_degree (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 14) (v : Fin n) :
    24 * (graphDegree G v : ℤ) ≤ 104 + graphContactFloorSum G v := by
  have price := degree_bill (b := bareDegree G v) (degree_cap k cap v) (by have := split G v; omega)
  have repaired := directional_repair k cap univ v
  rw [inter_univ,coverOutsiders_card] at repaired
  rw [degree_eq,clipped_floor]
  omega

theorem floor_total (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 14) :
    232*(n : ℤ) ≤ 14280 + ∑ v, graphContactFloorSum G v := by
  have rows := sum_le_sum (s := univ) fun v _ => floor_degree lo k cap v
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at rows
  have size := SafeDensity.degree_sum14 k cap lo
  unfold twice at size
  linarith only [rows,size]

theorem floor_over_budget (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 14) :
    (((n+1)*(n-27) : ℕ) : ℤ) + 452 + 54*((n : ℤ)-85) ≤
      ∑ v, graphContactFloorSum G v := by
  have bound := SafeDensity.size (P := univ) (c := 14) k (fun T _ => cap_finset cap T)
  rw [card_univ,Fintype.card_fin] at bound
  have nonneg := mul_nonneg (show (0:ℤ) ≤ (n:ℤ)-85 by omega)
    (show (0:ℤ) ≤ 119 - (n:ℤ) by omega)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 27 ≤ n)]
  push_cast
  linarith only [floor_total lo k cap,nonneg]

theorem raw_budget_impossible (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 14) :
    (((n+1)*(n-27) : ℕ) : ℤ) <
      ∑ v, (graphContactFloorSum G v + graphContactFuelSum G v) := by
  have h := floor_over_budget lo k cap
  have fuel : 0 ≤ ∑ v, graphContactFuelSum G v :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [sum_add_distrib]
  omega

end Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace Erdos151.GeneralLower
open Erdos151.GeneralContactEstimates

/-- This rules out the old certificate independently of the exclusion.
The strict inequality above concerns the literal cap, without needing
to know whether that cap agrees with the actual Ramsey threshold. -/
theorem no_contact_sources_cap14 {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap14 : safeSetCap n = 14) :
    IsEmpty (ContactSources n G r) := by
  refine ⟨fun data => ?_⟩
  have cap := data.cap
  rw [degreeCap,cap14] at cap
  have total := data.total_budget
  rw [contactRhs,cap14,show n-2*14+1 = n-27 by omega] at total
  exact (not_lt_of_ge total) (PaidDeletion.DirectBand.raw_budget_impossible lo k cap)

end Erdos151.GeneralLower
