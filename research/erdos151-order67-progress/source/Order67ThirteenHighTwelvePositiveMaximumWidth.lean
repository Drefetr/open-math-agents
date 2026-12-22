import Order67ThirteenHighTwelveFourMarksEleven
import Order67ThirteenHighTwelveAfterIsolationNearMarked

/-! Width and mark bounds for every maximum twelve in the positive-mark branches. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem positive_maximum_width_and_marks {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let M := H.filter (fun z => spokes G H z = 8)
    let k := (I ∩ M).card
    let w := (I ∩ H).card
    2*M.card ≤ 2+3*k ∧ 68+4*M.card ≤ 12*w+3*k ∧ 6 ≤ w ∧
      (M.card = 3 → 2 ≤ k) ∧ (2 ≤ M.card → k < M.card → 7 ≤ w) := by
  intro M k w
  let e : Endpoint G H I := ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans ha.symm),.refl I⟩
  have hIso (z : Fin 67) (hz : z ∈ H) (hc : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 z hz hc).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1)
  have hCost := e.isolated_budget_all ctx hH hIso
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,e,hn]
  change e.floor + 2*M.card + e.deficit + e.lowExcess ≤ 5*I.card+26+3*k at hCost
  rw [hFloor,hn] at hCost
  have hEff := e.floor_le ctx
  rw [hFloor] at hEff
  have hr := bareDegree_sum_eq_effective_add_excess hI
  change e.raw = ElevenHighThirteen.effective G I + _ at hr
  change 84 ≤ ElevenHighThirteen.effective G I at hEff
  have hRaw := future_probe_bound I h (marked_grade h) (ctx.raw_partition_bound I)
  have hFilter : (I ∩ H).filter (fun z => spokes G H z = 8) = I ∩ M := by
    ext z
    simp [M,and_assoc]
  rw [hFilter,hn] at hRaw
  change 3*e.raw+3*k ≤ 15*12+12*w+2*e.deficit at hRaw
  have hk : k ≤ M.card := card_le_card inter_subset_right
  omega

#print axioms positive_maximum_width_and_marks
end Erdos151.Order67.AfterIsolation
