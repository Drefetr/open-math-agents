import GeneralCap14Paths
import GeneralDirectPrices

/-!
Two directed contact inequalities for the cut between active and
inactive vertices. Neither direction assumes the existence of a signing
reduction, an assignment of retained links or a contact certificate.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

theorem CutRow.mono (x : CutRow) {s t : Nat} (h : s ≤ t) : x.inactiveReserve t ≤ x.inactiveReserve s := by
  unfold CutRow.inactiveReserve CutRow.inactiveCost
  split <;> omega

def cutRow (G : SimpleGraph (Fin n)) (v : Fin n) : CutRow :=
  ⟨graphMarkedDegree G v, bareDegree G v, bareInto G (activeSet G) v,
    degTo (markedGraph G) (activeSet G) v, decide (active G v)⟩

theorem row_degree (G : SimpleGraph (Fin n)) (v : Fin n) : (cutRow G v).d = G.degree v :=
  split G v

theorem row_h (G : SimpleGraph (Fin n)) (v : Fin n) :
    (cutRow G v).h = degTo (bare G) (activeSet G)ᶜ v := by
  have := degTo_compl (bare G) (activeSet G) v
  change degTo (bare G) univ v - degTo (bare G) (activeSet G) v = _
  omega

theorem row_r (G : SimpleGraph (Fin n)) (v : Fin n) :
    (cutRow G v).r = degTo (markedGraph G) (activeSet G)ᶜ v := by
  have hh := degTo_compl (markedGraph G) (activeSet G) v
  rw [mark_univ] at hh
  change graphMarkedDegree G v - degTo (markedGraph G) (activeSet G) v = _
  omega

theorem cutFlow (G F : SimpleGraph (Fin n)) :
    (∑ v, if active G v then (degTo F (activeSet G)ᶜ v : Int)
                         else -(degTo F (activeSet G) v : Int)) = 0 := by
  rw [sum_ite,show (univ.filter (active G)) = activeSet G by rfl,
    show (univ.filter (fun x => ¬ active G x)) = (activeSet G)ᶜ by ext; simp,
    sum_neg_distrib,← Nat.cast_sum,← Nat.cast_sum,cut_symm,add_neg_cancel]

theorem bareFlow_zero (G : SimpleGraph (Fin n)) :
    ∑ v, (cutRow G v).bareFlow = 0 := by
  simp only [CutRow.bareFlow,row_h]
  simp only [cutRow,decide_eq_true_eq]
  exact cutFlow G (bare G)

theorem markFlow_zero (G : SimpleGraph (Fin n)) :
    ∑ v, (cutRow G v).markFlow = 0 := by
  simp only [CutRow.markFlow,row_r]
  simpa only [cutRow,decide_eq_true_eq] using cutFlow G (markedGraph G)

theorem count_live (G : SimpleGraph (Fin n)) :
    ∑ v, (cutRow G v).count = (supportSize G : Int) := by
  simp only [CutRow.count,cutRow,decide_eq_true_eq,sum_boole]
  rfl

theorem excess_live (G : SimpleGraph (Fin n)) :
    ∑ v, (cutRow G v).excess = exc (J G) := by
  rw [← graphInducedExcess_active_eq]
  unfold graphInducedExcess
  apply sum_congr rfl
  intro v _
  simp only [CutRow.excess,cutRow,decide_eq_true_eq]
  congr 3
  unfold graphInducedMarkedDegree gcount graphSupport degTo activeSet
  congr 1
  ext u
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩


variable {C : Nat} {cost : Nat → Nat → Nat}

theorem row_loss_at (cost : Nat → Nat → Nat) (G : SimpleGraph (Fin n)) (v : Fin n) :
    (cutRow G v).lossAt cost = pureLossAt cost G v := by
  rw [CutRow.lossAt,row_degree]
  rfl

theorem row_loss (G : SimpleGraph (Fin n)) (v : Fin n) :
    (cutRow G v).lost = pureLoss G v := by
  rw [CutRow.lost,CutRow.bill,row_degree]
  rfl

theorem active_raw_sum (G : SimpleGraph (Fin n)) :
    (∑ v, (cutRow G v).activeRaw) = ∑ v ∈ activeSet G, ∑ x, budget G v x := by
  rw [budget_total]
  apply sum_congr rfl
  intro v _
  rw [degTo_partition,mark_univ]
  rfl

private theorem active_income_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (v : Fin n) :
    (∑ x ∈ activeSet G, (clipped G x v : Int)) +
      (if active G v then (G11Core.Excess.score (J G) v : Int) else 0) ≤
      (∑ x ∈ activeSet G, (budget G x v : Int)) - (cutRow G v).lossAt cost -
        (if (cutRow G v).live then (2*(cutRow G v).b+(cutRow G v).m : Nat)
                               else (cutRow G v).q) := by
  have h := active_incoming_of valid h4 cap v
  rw [← Nat.cast_sum,← Nat.cast_sum,row_loss_at]
  simp only [cutRow,decide_eq_true_eq]
  by_cases act : active G v <;> simp only [act, if_true, if_false] at * <;> omega

private theorem active_expense_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (v : Fin n) :
    (cutRow G v).activeCharge cost n ≤
      if active G v then (∑ x, (clipped G v x : Int)) else 0 := by
  rw [CutRow.activeCharge,row_degree,← Nat.cast_sum,sum_clipped]
  have h := directional_repair_of valid h4 cap univ v
  rw [inter_univ,coverOutsiders_card] at h
  simp only [cutRow,decide_eq_true_eq]
  split <;> omega

theorem sum_live (G : SimpleGraph (Fin n)) (f : Fin n → Int) :
    (∑ v, if active G v then f v else 0) = ∑ v ∈ activeSet G, f v := by
  rw [← sum_filter]
  rfl

/-- Sum of the active-root reserves. No witness-order floor is assumed. -/
theorem active_reserve_sum_rank (valid : Covers C cost) (h4 : G.CliqueFree 4)
    (cap : graphCap G C) {β : Int}
    (tri : 8*(supportSize G : Int) + β ≤ 2*(insideTriangles G (activeSet G)).card) :
    3*β ≤ ∑ v, (cutRow G v).activeAt cost n := by
  have inc := sum_le_sum (s := univ) fun v _ => active_income_of valid h4 cap v
  have out := sum_le_sum (s := univ) fun v _ => active_expense_of valid h4 cap v
  have rank := active_triangle_sum_of_rank tri
  rw [sum_live] at out
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_live,sum_comm] at inc
  have raw : (∑ v, ((cutRow G v).activeRaw : Int)) =
      ∑ v, ∑ x ∈ activeSet G, (budget G x v : Int) := by
    rw [← Nat.cast_sum,active_raw_sum,sum_comm]
    push_cast
    rfl
  simp only [CutRow.activeAt,sum_sub_distrib,← mul_sum,count_live,raw]
  omega

theorem active_reserve_sum_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (w : Witness G Q) :
    3*exc Q ≤ ∑ v, (cutRow G v).activeAt cost n :=
  active_reserve_sum_rank valid h4 cap (active_triangle_rank h4 w)

theorem active_reserve_sum (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) :
    3*exc Q ≤ ∑ v, (cutRow G v).activeReserve n :=
  active_reserve_sum_of covers14 h4 cap w

theorem inactive_raw_sum (G : SimpleGraph (Fin n)) :
    (∑ v, (cutRow G v).inactiveRaw) = ∑ v ∈ (activeSet G)ᶜ, ∑ x ∈ activeSet G, budget G v x := by
  rw [budget_total]
  apply sum_congr rfl
  intro v _
  rw [CutRow.inactiveRaw, row_h, row_r, degTo_partition G]
  rfl

theorem unused_columns_eq (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    unusedColumns G Y v =
      ∑ y ∈ univ.filter ((bare G).Adj v), if bareInto G Y y = 0 then 1 else 0 := by
  unfold unusedColumns
  rw [neighborFinset_eq_filter,sum_filter,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases e : Bare G v y
  · have a : (bare G).Adj v y := e
    simp [e,e.1,a]
  · have a : ¬(bare G).Adj v y := e
    simp [a,e]

theorem unused_columns_le (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (v : Fin n) :
    unusedColumns G Y v ≤ bareDegree G v := by
  rw [unused_columns_eq,← card_filter]
  exact card_le_card (filter_subset _ _)

theorem unused_sum (G : SimpleGraph (Fin n)) :
    (∑ v, (cutRow G v).unused) = ∑ v ∈ (activeSet G)ᶜ, unusedColumns G (activeSet G) v := by
  simp_rw [unused_columns_eq]
  rw [degTo_sum]
  apply sum_congr rfl
  intro v _
  rw [CutRow.unused,row_h]
  change (if bareInto G (activeSet G) v = 0 then _ else _) = _
  split <;> simp

theorem sum_inactive (G : SimpleGraph (Fin n)) (f : Fin n → Int) :
    (∑ v, if active G v then 0 else f v) = ∑ v ∈ (activeSet G)ᶜ, f v := by
  rw [sum_ite]
  simp [show univ.filter (fun x => ¬ active G x) = (activeSet G)ᶜ by ext; simp]

private theorem inactive_expense_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    (cutRow G v).inactiveCharge cost (supportSize G) + 2*unusedColumns G (activeSet G) v ≤
      ∑ x ∈ activeSet G, (budget G v x : Int) := by
  have out := inactive_outgoing G v (activeSet G)
  have limit := unused_columns_le G (activeSet G) v
  have lo := directional_repair_of valid h4 cap (activeSet G) v
  have room := contact_room G (activeSet G) v
  have nv := mem_compl.mp hv
  rw [degTo_partition,if_neg nv,add_zero] at room
  change _ + _ = supportSize G at room
  rw [CutRow.inactiveCharge,row_degree,← Nat.cast_sum]
  simp only [cutRow,decide_eq_true_eq,mt mem_activeSet.mpr nv,if_false]
  omega

/-- Inactive roots aimed at the active set. -/
theorem inactive_reserve_sum_of (valid : Covers C cost) (h4 : G.CliqueFree 4) (cap : graphCap G C) :
    0 ≤ ∑ v, (cutRow G v).inactiveAt cost (supportSize G) := by
  have est := sum_le_sum (s := (activeSet G)ᶜ) fun _ hv => inactive_expense_of valid h4 cap hv
  have ignore : (∑ v, (cutRow G v).inactiveCharge cost (supportSize G)) =
      ∑ v ∈ (activeSet G)ᶜ, (cutRow G v).inactiveCharge cost (supportSize G) := by
    symm
    rw [← sum_inactive]
    apply sum_congr rfl
    intro v _
    by_cases h : active G v <;> simp [CutRow.inactiveCharge,cutRow,h]
  simp only [CutRow.inactiveAt,sum_sub_distrib,← mul_sum,← Nat.cast_sum,
    unused_sum,inactive_raw_sum,ignore]
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum] at est
  omega

theorem inactive_reserve_sum (h4 : G.CliqueFree 4) (cap : graphCap G 14) :
    0 ≤ ∑ v, (cutRow G v).inactiveReserve (supportSize G) :=
  inactive_reserve_sum_of covers14 h4 cap

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
