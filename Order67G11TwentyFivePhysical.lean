import Order67G11TwentyThreePhysical
import Order67G11TwentyFiveScan
import Order67G11TwentyFiveSigned
import Order67G11SurgeSmall

/-! The live set, both degree sums, and the retained links used in the
local inequalities all come from the graph to which the deletion
argument was applied. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable {T : Offer} {r : Requirement} (G : SimpleGraph (Fin 67))
  (X : ∀ v, SharedRoot G v 13)

private theorem live_marked (v : Fin 67) (hv : v ∈ live G univ) :
    8 ≤ (markedNbrs G v ∩ live G univ).card := by
  obtain ⟨J,c,sub,av⟩ := mem_live.mp hv
  exact (c.active_marked v av).trans (card_le_card (inter_subset_inter_left (c.live sub)))

noncomputable def physical (T : Offer) (r : Requirement)
    (A : Finset (Fin 67)) (v : Fin 67) : Int :=
  score T r (flag A v) (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low (received (fun x => (X x).I) v)

structure Satisfied (r : Requirement) : Prop where
  amount : TwentyThree.Satisfied G X r.row
  triangle : r.triCap ≠ 0 → Pair.total G .triangle ≤ r.triCap
  odd : r.oddCap ≠ 0 → Pair.total G .odd ≤ r.oddCap
  miss : r.noHit = true → ¬ Surge.Hit G

private theorem priced (s : Pair.Shape) (weighted : s ≠ .count) (price bound : Nat)
    (paid : bound = 0 → price = 0)
    (cap : bound ≠ 0 → Pair.total G s ≤ bound) :
    (price : Int) * (∑ v, (s.weight (bareDegree G v) : Int)) ≤ (price : Int)*bound := by
  by_cases zero : bound = 0
  · simp [paid zero]
  rw [← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg price)
  apply Int.ofNat_le.mpr
  refine le_trans ?_ (cap zero)
  refine le_of_eq (Eq.symm (sum_subset (subset_univ _) ?_))
  intro v _ hv
  have low : bareDegree G v < 6 := Nat.lt_of_not_ge
    (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
  cases s with
  | count => exact (weighted rfl).elim
  | odd => simp only [Pair.Shape.weight]; omega
  | triangle => simp only [Pair.Shape.weight]; omega
  | square => simp [Pair.Shape.weight,show bareDegree G v - 9 = 0 by omega]

variable (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25)
    (floorOK : ∀ v, floor (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ∧
      clipped (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v)
    (ne : (live G univ).Nonempty) (ok : Valid T r)

include h4 cap hc floorOK ne ok

theorem lower (req : Satisfied G X r) :
    0 ≤ Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, physical G X T r (live G univ) v) - (T.scale : Int)*r.target - 8*(T.outside : Int) +
      T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) := by
  have charge := Clip.ledger_extra G X (live G univ) T.base.L T.rebate ok.pairsOk ok.marksOk ok.steps
    h4 cap hc floorOK (live_marked G) ok.noNu T.outside ok.spareOk
  have surplusCost := Int.ofNat_le.mpr (Nat.mul_le_mul_left T.outside (surplus_live G ne))
  rw [Nat.mul_comm T.outside 8] at surplusCost
  have saved := surplusCost.trans charge
  rw [Nat.cast_mul,Nat.cast_ofNat] at saved
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  have extra : r.target ≤
      ∑ v, r.row.localCost (flag (live G univ) v) (G.degree v) (bareDegree G v) (X v).I.card := by
    rw [TwentyThree.sum_requirement]
    exact req.amount
  have amt := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr extra) (Int.natCast_nonneg T.scale)
  rw [Nat.cast_sum] at amt
  have tri := priced G .triangle (by decide) T.tri r.triCap ok.useTri req.triangle
  have odd := priced G .odd (by decide) T.odd r.oddCap ok.useOdd req.odd
  have miss (v : Fin 67) : (if flag (live G univ) v = true ∧ G.degree v = 13 ∧ bareDegree G v = 5 ∧
      highBareContacts G v = 3 then T.miss else 0) = 0 := by
    split
    · next h =>
      cases e : r.noHit
      · exact ok.useMiss e
      · exact (req.miss e ⟨v,of_decide_eq_true h.1,h.2⟩).elim
    rfl
  unfold physical score
  simp only [miss,add_zero,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_sub_distrib] at Y
  rw [Y,mul_zero]
  omega

omit h4 cap hc floorOK ne ok in
private theorem rewrite_local (C : Band.Certificate) (A : Finset (Fin 67)) (v : Fin 67) :
    Band.localBound C (flag A v) (bareDegree G v) ≤
      C.low + (if 6 ≤ bareDegree G v then C.high-C.low else 0) -
      (if v ∈ Band.heavySet G then C.theta else 0) - (if v ∈ A then C.core else 0) := by
  simp only [Band.localBound,flag,decide_eq_true_eq,Band.heavySet,mem_filter,mem_univ,true_and]
  split <;> omega

omit h4 cap floorOK ne in
private theorem sum_local (A : Finset (Fin 67)) (cnt : (21 : Int) ≤ A.card)
    (localBound : ∀ v, physical G X T r A v ≤
      T.base.low + (if 6 ≤ bareDegree G v then T.base.high-T.base.low else 0) -
      (if v ∈ Band.heavySet G then T.base.theta else 0) - (if v ∈ A then T.base.core else 0)) :
    Band.globalCost T.base.L (Band.heavySet G).card A.card +
      (∑ v, physical G X T r A v) - (T.scale : Int)*r.target - 8*(T.outside : Int) +
        T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) ≤
        population T r (Band.heavySet G).card := by
  have sum := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
  have count : (univ.filter fun v => 6 ≤ bareDegree G v).card = 25 := hc
  rw [count] at sum
  have core := mul_le_mul_of_nonneg_right cnt ok.paidCore
  unfold population Band.population Band.globalCost
  rw [ok.noNu]
  omega

theorem upper :
    Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, physical G X T r (live G univ) v) - (T.scale : Int)*r.target - 8*(T.outside : Int) +
        T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int) ≤
        population T r (Band.heavySet G).card := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X T r (live G univ) v ≤
      T.base.low + (if 6 ≤ bareDegree G v then T.base.high-T.base.low else 0) -
      (if v ∈ Band.heavySet G then T.base.theta else 0) - (if v ∈ live G univ then T.base.core else 0) := by
    have part := original_partition G v
    have cost := (floorOK v).1.trans (lambda_upper G hd v)
    have cut (hf : flag (live G univ) v = true) : 8 ≤ G.degree v-bareDegree G v ∧
        4 ≤ G.degree v-bareDegree G v-(X v).I.card ∧
        (G.degree v-bareDegree G v = 8 → bareDegree G v = 5 → 3 ≤ highBareContacts G v) := by
      have hv : v ∈ live G univ := of_decide_eq_true hf
      have three := live_eight_three h4 cap X v hv
      obtain ⟨J,crit,_,hv⟩ := mem_live.mp hv
      exact ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v),three⟩
    have up := ok.score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      ⟨(retained_anchor_limits h4 cap (X v)).1,
        anchor_twelve_limit h4 cap (X v)⟩
      (X v).lookup cost _ cut
    exact up.trans (rewrite_local G _ _ _)
  exact sum_local G X hc ok _ (Int.ofNat_le.mpr (live_minimum_eight ne).1) localBound

theorem exclude (req : Satisfied G X r)
    (neg : population T r (Band.heavySet G).card < 0) : False := by
  have lo := lower G X h4 cap hc floorOK ne ok req
  have hi := upper G X h4 cap hc floorOK ne ok
  omega

#print axioms lower
#print axioms upper
#print axioms exclude
end Erdos151.Order67.G11.TwentyFive
