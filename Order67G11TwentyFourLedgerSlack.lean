import Order67G11PureLedger
import Order67G11TwentyFourLedgerCheck

/-! With 24 high vertices there are 43 possible low targets. Each
target pays only for its unused contact allowance. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical

variable (G : SimpleGraph (Fin 67))

private noncomputable def lowMiss (x : (Fin 67)) :=
  (highSet G)ᶜ \ (((highSet G)ᶜ).filter (Bare G x))

private theorem lowMiss_card (hc : Erdos151.Order67.highCount G = 24) (x : (Fin 67)) :
    (lowMiss G x).card = 43 - (bareDegree G x - highBareContacts G x) := by
  have h : (highSet G).card = 24 := hc
  have split : ((highSet G)ᶜ).filter (Bare G x) =
      (univ.filter (Bare G x)) \ ((highSet G).filter (Bare G x)) := by
    ext v
    simp only [mem_filter,mem_compl,mem_sdiff,mem_univ,true_and]
    tauto
  rw [lowMiss,card_sdiff_of_subset (filter_subset _ _),card_compl,Fintype.card_fin,h,
    split,card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))]
  rfl

private theorem low_degree (y : (Fin 67)) :
    (((highSet G)ᶜ).filter (G.Adj y)).card ≤ G.degree y - highBareContacts G y := by
  let B := (highSet G).filter (Bare G y)
  have sub : B ⊆ G.neighborFinset y := fun x h =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
  have sub' : ((highSet G)ᶜ).filter (G.Adj y) ⊆ G.neighborFinset y \ B := by
    intro x hx
    obtain ⟨lo,yx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr yx,
      fun p => mem_compl.mp lo (mem_filter.mp p).1⟩
  have le := card_le_card sub'
  rw [card_sdiff_of_subset sub,card_neighborFinset_eq_degree] at le
  exact le

private theorem paths (x : (Fin 67)) : (∑ v ∈ lowMiss G x, contactB G v x) ≤
    ∑ y ∈ univ.filter (Bare G x), (G.degree y - highBareContacts G y) := by
  have eq (v) : contactB G v x =
      ((univ.filter (Bare G x)).filter (fun y => G.Adj y v)).card := by
    unfold contactB
    congr 1
    ext y
    simp only [mem_filter,mem_neighborFinset,mem_univ,true_and]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  simp_rw [eq,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← card_filter]
  exact (card_le_card (filter_subset_filter _ (show lowMiss G x ⊆ (highSet G)ᶜ from
    sdiff_subset))).trans (low_degree G y)

theorem all_bare {x : (Fin 67)} (deg : G.degree x = bareDegree G x) :
    ∀ y, G.Adj x y → Bare G x y := by
  have p := original_partition G x
  have empty : markedNbrs G x = ∅ := card_eq_zero.mp (by omega)
  intro y xy
  by_contra no
  have h : y ∈ markedNbrs G x := mem_filter.mpr ⟨mem_univ _,xy,no⟩
  simp [empty] at h

theorem lambda_pure {x : (Fin 67)} (deg : G.degree x = bareDegree G x) (v : (Fin 67)) :
    contactLambda2 G v x ≤ 2 * contactB G v x := by
  have empty : contactUTarget G v x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨u,z,w,yz⟩ := mem_filter.mp hy
    exact (all_bare G deg y (mem_filter.mp u).2.2).2
      ⟨z,(mem_filter.mp w).2.2.symm,yz.symm⟩
  simpa [contactU_eq_target_card,empty] using contactLambda2_le (G := G) v x

theorem pure_allowance (hc : Erdos151.Order67.highCount G = 24) (c beta : (Fin 67) → Nat)
    (pure : ∀ x, 0 < beta x → 6 ≤ bareDegree G x ∧ G.degree x = bareDegree G x)
    (cost : ∀ v x, bareDegree G v < 6 → beta x ≤ c v) :
    (∑ x, beta x * (4 * (43 - (bareDegree G x - highBareContacts G x)))) ≤
      (∑ v, c v * clipSlack G v) +
      ∑ x, ∑ y ∈ univ.filter (Bare G x), 2 * beta x * (G.degree y - highBareContacts G y) := by
  let pay (v x : (Fin 67)) := if x ∈ outsiderSet G v ∩ highSet G then
    c v * (4-contactLambda2 G v x) else 0
  have total : (∑ v, c v * clipSlack G v) = ∑ x, ∑ v, pay v x := by
    rw [sum_comm (f:=fun x v => pay v x)]
    refine sum_congr rfl fun v _ => ?_
    simp only [clipSlack,pay,mul_sum,← sum_filter]
    congr 1
    ext
    simp
  rw [total,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases pos : 0 < beta x
  · obtain ⟨hx,deg⟩ := pure x pos
    have high : x ∈ highSet G := mem_filter.mpr ⟨mem_univ _,hx⟩
    have localPay (v) (hv : v ∈ lowMiss G x) :
        beta x * 4 ≤ pay v x + (2 * beta x) * contactB G v x := by
      obtain ⟨lo,out⟩ := mem_sdiff.mp hv
      have low := mem_compl.mp lo
      have small : bareDegree G v < 6 := Nat.lt_of_not_ge (fun h =>
        low (mem_filter.mpr ⟨mem_univ _,h⟩))
      have ne : x ≠ v := fun e => low (e ▸ high)
      have miss : ¬ G.Adj v x := fun vx => out
        (mem_filter.mpr ⟨lo,all_bare G deg v vx.symm⟩)
      have yes : x ∈ outsiderSet G v ∩ highSet G :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,miss⟩,high⟩
      rw [show pay v x = _ from if_pos yes]
      have lam := lambda_pure G deg v
      have u : 4 ≤ (4-contactLambda2 G v x) + 2 * contactB G v x := by omega
      refine (Nat.mul_le_mul_left (beta x) u).trans ?_
      rw [mul_add,←mul_assoc,mul_comm (beta x) 2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (cost v x small)) _
    have p := sum_le_sum localPay
    rw [sum_const,smul_eq_mul,lowMiss_card G hc,sum_add_distrib,←mul_sum,
      mul_comm _ (beta x * 4),mul_assoc] at p
    rw [←mul_sum]
    exact p.trans (Nat.add_le_add (sum_le_sum_of_subset (subset_univ _))
      (Nat.mul_le_mul_left _ (paths G x)))
  · simp [Nat.eq_zero_of_not_pos pos]


variable (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)

theorem pure_sum (ok : checkPairs L R = true) (hd : ∀ y, G.degree y ≤ 13)
    (hc : Erdos151.Order67.highCount G = 24) :
    (∑ v, Int.ofNat (beta G A R v * (4*(43-(bareDegree G v-highBareContacts G v))))) ≤
    (∑ v, Int.ofNat ((paidRate G A L v).q.clipped * clipSlack G v)) +
    ∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*beta G A R v*(G.degree y-highBareContacts G y)) := by
  have hb (v : (Fin 67)) : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have bound (v) := caps ok (flag A v) (hd v) (hb v) (highBareContacts_le G v)
  have pure (x) (h : 0 < beta G A R x) : 6 ≤ bareDegree G x ∧ G.degree x = bareDegree G x := by
    unfold beta rebateAt refund at h
    split at h
    · next e => exact only_pure (flag A x) (hd x) (hb x) e
    · omega
  have cost (v x) (hv : bareDegree G v < 6) :
      beta G A R x ≤ (paidRate G A L v).q.clipped :=
    (bound x).2.1.trans ((bound v).2.2 hv)
  have h := Int.ofNat_le.mpr (pure_allowance G hc _ _ pure cost)
  simpa only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_sum] using h


#print axioms pure_sum
end Erdos151.Order67.G11.TwentyFour
