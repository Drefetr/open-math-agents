import Order67G11TwentyFourLedgerSlack
import Order67G11TwentyFiveLedgerCheck

/-! The pure-root rebate can be paid entirely from slack at low roots.
All high roots keep their own slack for the clipped contact bound. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical

variable {K : Nat} (G : SimpleGraph (Fin 67))

noncomputable def lowSlack (v : Fin 67) : Nat :=
  if bareDegree G v < 6 then clipSlack G v else 0

private noncomputable def lowMiss (x : (Fin 67)) :=
  (highSet G)ᶜ \ (((highSet G)ᶜ).filter (Bare G x))

private theorem lowMiss_card (hc : Erdos151.Order67.highCount G = K) (x : (Fin 67)) :
    (lowMiss G x).card = 67 - K - (bareDegree G x - highBareContacts G x) := by
  have h : (highSet G).card = K := hc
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

theorem low_allowance (hc : Erdos151.Order67.highCount G = K) (c beta : (Fin 67) → Nat)
    (pure : ∀ x, 0 < beta x → 6 ≤ bareDegree G x ∧ G.degree x = bareDegree G x)
    (cost : ∀ v x, bareDegree G v < 6 → beta x ≤ c v) :
    (∑ x, beta x * (4 * (67 - K - (bareDegree G x - highBareContacts G x)))) ≤
      (∑ v, c v * lowSlack G v) +
      ∑ x, ∑ y ∈ univ.filter (Bare G x), 2 * beta x * (G.degree y - highBareContacts G y) := by
  let pay (v x : (Fin 67)) := if bareDegree G v < 6 ∧ x ∈ outsiderSet G v ∩ highSet G then
    c v * (4-contactLambda2 G v x) else 0
  have total : (∑ v, c v * lowSlack G v) = ∑ x, ∑ v, pay v x := by
    rw [sum_comm (f:=fun x v => pay v x)]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : bareDegree G v < 6
    · simp only [lowSlack,hv,if_true,true_and,clipSlack,pay,mul_sum,← sum_filter]
      congr 1
      ext
      simp
    · simp [lowSlack,hv,pay]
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
        (mem_filter.mpr ⟨lo,TwentyFour.all_bare G deg v vx.symm⟩)
      have yes : x ∈ outsiderSet G v ∩ highSet G :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,miss⟩,high⟩
      rw [show pay v x = _ from if_pos (And.intro small yes)]
      have lam := TwentyFour.lambda_pure G deg v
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

theorem low_sum (ok : checkPairs L R = true) (hd : ∀ y, G.degree y ≤ 13)
    (hc : Erdos151.Order67.highCount G = K) :
    (∑ v, Int.ofNat (beta G A R v * (4*(67-K-(bareDegree G v-highBareContacts G v))))) ≤
    (∑ v, Int.ofNat ((paidRate G A L v).q.clipped * lowSlack G v)) +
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
  have h := Int.ofNat_le.mpr (low_allowance G hc _ _ pure cost)
  simpa only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_sum] using h


#print axioms low_sum
end Erdos151.Order67.G11.TwentyFive
