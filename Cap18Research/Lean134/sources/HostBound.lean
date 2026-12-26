import GeneralCap14Hits
import GeneralWalkRank
import PriceBill

/-! The variable-cap portion of GeneralCap14Bare, GeneralCap14Scalar
and GeneralDirectWalk, with the exact cap-18 repair envelope check. -/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n C : Nat} {β : Int} {G Q : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {x : Fin n}

theorem not_one (G : SimpleGraph (Fin n)) (v : Fin n) : graphMarkedDegree G v ≠ 1 := by
  intro one
  rw [← mark_univ,degTo] at one
  obtain ⟨x,e⟩ := card_eq_one.mp one
  have hx : x ∈ univ.filter ((markedGraph G).Adj v) := e.symm ▸ mem_singleton_self _
  obtain ⟨vx,y,yv,yx⟩ := (mem_filter.mp hx).2
  have hy : y ∈ univ.filter ((markedGraph G).Adj v) := mem_filter.mpr
    ⟨mem_univ _,yv.symm,x,vx.symm,yx.symm⟩
  rw [e] at hy
  exact yx.ne (mem_singleton.mp hy)

theorem checkRowAt {C : Nat} {ok : CutRow → Bool} (checked : everyRowAt C ok = true)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin n) :
    ok (cutRow G v) = true := by
  let m := graphMarkedDegree G v
  let b := bareDegree G v
  let a := bareInto G (activeSet G) v
  let q := degTo (markedGraph G) (activeSet G) v
  have h : m+b ≤ C := (split G v).trans_le (degree_cap h4 cap v)
  have ab : a ≤ b := (Nat.le.intro (degTo_compl (bare G) (activeSet G) v))
  have qm : q ≤ m := Nat.le.intro ((degTo_compl (markedGraph G) (activeSet G) v).trans
    (mark_univ G v))
  have line := List.all_eq_true.mp checked m (List.mem_range.mpr (by omega))
  rw [beq_eq_false_iff_ne.mpr (not_one G v),Bool.false_or] at line
  have cols := List.all_eq_true.mp line b (List.mem_range.mpr (by omega))
  have tabs := List.all_eq_true.mp cols a (List.mem_range.mpr (by omega))
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tabs q (List.mem_range.mpr (by omega)))
  change ok ⟨m,b,a,q,decide (active G v)⟩ = true
  by_cases hv : active G v
  · rw [decide_eq_true hv]
    exact (Bool.or_eq_true_iff.mp pair.2).resolve_left fun z =>
      (Nat.not_lt_of_le (eight_active h4 hv)) (of_decide_eq_true z)
  · rw [decide_eq_false hv]
    exact pair.1

theorem width_sum (G : SimpleGraph (Fin n)) : ∑ v, (cutRow G v).width = graphWidth G := by
  unfold graphWidth
  simp only [CutRow.width,row_degree,degree_eq]
  rfl

theorem reserve_root (C : Nat) (G : SimpleGraph (Fin n)) :
    ∑ x, (cutRow G x).reserve C = reserve C G univ := by
  simp only [CutRow.reserve,cutRow,decide_eq_true_eq]
  rw [sum_live,reserve,root_live,sum_add_distrib,← mul_sum,mass]
  simp only [deficit,into_card]
  rfl

private theorem three_misses (h : Nat) :
    (3+h).choose 3 = (3+h)*(2+h)*(1+h)/6 := by
  rw [add_comm 3,Nat.choose_eq_asc_factorial_div_factorial]
  norm_num [Nat.ascFactorial,Nat.factorial]
  congr 1
  ring

private theorem hit_at_le {cost : Nat → Nat → Nat} (covers : Covers C cost)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    (cutRow G v).hitCharge cost C (supportSize G) ≤
      ∑ x ∈ activeSet G, (budget G v x : Int) := by
  have out := inactive_outgoing G v (activeSet G)
  have hit := first_contacts h4 (activeSet G) v
  have lo := directional_repair_of covers h4 cap (activeSet G) v
  have room := contact_room G (activeSet G) v
  have nv := mem_compl.mp hv
  rw [degTo_partition,if_neg nv,add_zero] at room
  change _ + _ = supportSize G at room
  have unh := unhit_bound_of h4 cap v
  rw [three_misses] at unh
  rw [CutRow.hitCharge,row_degree,← Nat.cast_sum]
  simp only [cutRow,decide_eq_true_eq,mt mem_activeSet.mpr nv,if_false]
  omega

theorem hit_at_sum {cost : Nat → Nat → Nat} (covers : Covers C cost)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) {s : Nat} (low : s ≤ supportSize G) :
    0 ≤ ∑ v, (cutRow G v).hitAt cost C s := by
  have est := sum_le_sum (s := (activeSet G)ᶜ) fun _ hv => hit_at_le covers h4 cap hv
  have ignore : (∑ v, (cutRow G v).hitCharge cost C (supportSize G)) =
      ∑ v ∈ (activeSet G)ᶜ, (cutRow G v).hitCharge cost C (supportSize G) := by
    symm
    rw [← sum_inactive]
    apply sum_congr rfl
    intro v _
    by_cases h : active G v <;> simp [CutRow.hitCharge,cutRow,h]
  have bound : 0 ≤ ∑ v, (cutRow G v).hitAt cost C (supportSize G) := by
    simp only [CutRow.hitAt,sum_sub_distrib,← Nat.cast_sum,inactive_raw_sum,ignore]
    simp only [← Nat.cast_sum] at est
    omega
  apply bound.trans
  apply sum_le_sum
  intro v _
  unfold CutRow.hitAt CutRow.hitCharge
  dsimp only
  split <;> omega

/-- Combining the two directed contact estimates with a local price.
Both flows cancel on the original active cut. -/
theorem WalkPrice.bound {cost : Nat → Nat → Nat} {n₀ : Nat} (p : WalkPrice)
    (covers : Covers C cost) (valid : p.valid C n₀ cost = true)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (tri : 8*(supportSize G : Int) + β ≤ 2*(insideTriangles G (activeSet G)).card)
    (low : p.lo ≤ supportSize G) :
    p.width*graphWidth G + p.reserve*DirectBand.reserve C G univ +
    p.roots*(3*β + 4*((n : Int)-n₀)*supportSize G) + p.energy*exc (J G) ≤
      n*p.ic + (p.ac-p.ic)*supportSize G := by
  obtain ⟨signs,test⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨a,b,c⟩ := of_decide_eq_true signs
  have row (v) := of_decide_eq_true (checkRowAt test h4 cap v)
  have total := sum_le_sum (s := univ) fun v _ => row v
  simp only [sum_add_distrib,← mul_sum,markFlow_zero,bareFlow_zero,count_live,width_sum,
    reserve_root,excess_live,mul_zero,add_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at total
  have reverse : 0 ≤ ∑ v, (cutRow G v).inactiveAt cost p.lo := by
    apply (inactive_reserve_sum_of covers h4 cap).trans
    apply sum_le_sum
    intro v _
    unfold CutRow.inactiveAt CutRow.inactiveCharge
    split <;> omega
  have hits := hit_at_sum covers h4 cap low
  have roots : 3*β + 4*((n : Int)-n₀)*supportSize G ≤
      ∑ v, (cutRow G v).activeAt cost n₀ := by
    have per (x : CutRow) :
        x.activeAt cost n₀ = x.activeAt cost n + 4*((n : Int)-n₀)*x.count := by
      unfold CutRow.activeAt CutRow.activeCharge CutRow.count
      split <;> ring
    simp only [per,sum_add_distrib,← mul_sum,count_live]
    exact add_le_add_left (active_reserve_sum_rank covers h4 cap tri) _
  linarith only [total,mul_nonneg b reverse,mul_nonneg c hits,mul_le_mul_of_nonneg_left roots a]

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand


namespace Erdos151.Cap18
open GeneralLower.PaidDeletion.DirectBand

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem covers18 : Covers 18 bill18 := by
  have tab : ((List.range 19).all fun d => (List.range (d+1)).all fun b =>
      decide (repairEnvelopeAt 18 d b = bill18 d b)) = true := by decide +kernel
  intro d b hd hb
  have row := List.all_eq_true.mp tab d (List.mem_range.mpr (by omega))
  exact le_of_eq (of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range.mpr (by omega))))

end Erdos151.Cap18
