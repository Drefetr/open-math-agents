import Order67G11TwentyTwoScan
import Order67G11TwentyTwoTables
import Order67G11TwentyOneTables
import Order67G11ActiveFourContacts
import Order67G11AnchorRoot
import Order67G11TwentyTwoColour
import Order67G11BandPhysical
import Order67G11PoolPath
import Order67G11Star

/-! Each finite offer contradicts its own weighted lower bound. Both sums
use the whole live set, including the dense population term, and
one fixed retention family for the deletion and the star constraints. -/
namespace Erdos151.Order67.G11.TwentyTwo
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

theorem priced : Priced childTable 22 13 13 33 := by
  intro b t
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | u⟩⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨rfl,22,by omega,table22_sound⟩
  · exact ⟨rfl,21,by omega,TwentyOne.table21_sound⟩
  · exact ⟨rfl,20,by omega,TwentyOne.table20_sound⟩
  · exact ⟨rfl,19,by omega,TwentyOne.table19_sound⟩
  · exact ⟨rfl,18,by omega,TwentyOne.table18_sound⟩
  · exact ⟨rfl,17,by omega,TwentyOne.table17_sound⟩
  · exact ⟨rfl,16,by omega,TwentyOne.table16_sound⟩
  · exact ⟨rfl,15,by omega,TwentyOne.table15_sound⟩
  · exact ⟨rfl,14,by omega,TwentyOne.table14_sound⟩
  · exact ⟨rfl,13,by omega,TwentyOne.table13_sound⟩

variable {T : Offer} {r : Requirement} (G : SimpleGraph (Fin 67))
  (X : ∀ v, SharedRoot G v 13)

def Satisfied (X : ∀ v, SharedRoot G v 13) (r : Requirement) : Prop :=
  r.target ≤ r.evaluate (afterStars X) (poolEnergy G) (poolExcess G)
    (densePool G univ).card (poolShortfall G)

theorem dense_sum :
    (densePool G univ).card =
      ∑ v ∈ live G univ, if 9 ≤ G.degree v-bareDegree G v then 1 else 0 := by
  rw [← card_filter]
  refine congrArg Finset.card (Finset.ext ?_)
  intro v
  rw [mem_dense,mem_filter]

theorem afterStars_sum :
    afterStars X = ∑ v, (G.degree v + bareDegree G v -
      starBonus (G.degree v) (bareDegree G v) (X v).I.card) := by
  have split := sum_congr (s₁ := (univ : Finset (Fin 67))) rfl
    (fun v _ => Nat.sub_add_cancel (show starBonus (G.degree v) (bareDegree G v) (X v).I.card ≤
      G.degree v + bareDegree G v by unfold starBonus; split <;> omega))
  rw [sum_add_distrib] at split
  unfold afterStars
  rw [residualW_univ]
  omega

theorem sum_requirement (r : Requirement) :
    (∑ v, r.localCost (flag (live G univ) v) (G.degree v) (bareDegree G v) (X v).I.card) =
      r.evaluate (afterStars X) (poolEnergy G) (poolExcess G)
        (densePool G univ).card (poolShortfall G) := by
  rw [afterStars_sum,dense_sum]
  simp only [Requirement.localCost, Requirement.evaluate, poolEnergy, poolExcess,
    poolShortfall, flag, decide_eq_true_eq, sum_add_distrib, ← mul_sum,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem live_marked (v : Fin 67) (hv : v ∈ live G univ) :
    8 ≤ (markedNbrs G v ∩ live G univ).card := by
  obtain ⟨J,c,sub,av⟩ := mem_live.mp hv
  exact (c.active_marked v av).trans (card_le_card (inter_subset_inter_left (c.live sub)))

private theorem live_large (ne : (live G univ).Nonempty) :
    ∃ v ∈ live G univ, 9 ≤ (markedNbrs G v ∩ live G univ).card := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨J,c,sub,_⟩ := mem_live.mp hx
  obtain ⟨v,hv,deg⟩ := Band.marked_large G c
  exact ⟨v,c.live sub hv,deg.trans (card_le_card (inter_subset_inter_left (c.live sub)))⟩

noncomputable def physical (T : Offer) (r : Requirement)
    (A : Finset (Fin 67)) (v : Fin 67) : Int :=
  score T r (flag A v) (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low (received (fun x => (X x).I) v)

variable (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 22) (ne : (live G univ).Nonempty) (ok : Valid T r)

include h4 cap hc ne ok

theorem lower (req : Satisfied G X r) :
    (T.scale : Int)*r.target ≤ Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      ∑ v, physical G X T r (live G univ) v := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have := original_partition G v
    have := hd v
    omega
  have del := selected_deletion G X (by decide : 33 ≤ 100) priced h4 hc.le hb
  have charge := Band.ledger G X (live G univ) T.base.L ok.pairsOk ok.marksOk ok.steps
    h4 cap le_rfl hc.le (live_marked G) (live_large G ne)
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  have star := star_balance_nonneg G X hd (fun v => strongContactFloor (G.degree v) (bareDegree G v))
    (fun v => strongContactFloor_le_lambdaSum G v h4 cap)
  have pay := mul_nonneg (Int.natCast_nonneg T.star) star
  have extra : r.target ≤
      ∑ v, r.localCost (flag (live G univ) v) (G.degree v) (bareDegree G v) (X v).I.card := by
    rw [sum_requirement]
    exact req
  have amt := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr extra) (Int.natCast_nonneg T.scale)
  rw [Nat.cast_sum] at amt
  unfold physical score Band.score
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,Y,mul_zero,add_zero]
  rw [show (67 : Nat)-1 = 66 from rfl] at del
  have lowerDel := mul_nonneg (Int.natCast_nonneg T.base.deletion) del
  omega

omit h4 cap hc ne ok in
private theorem rewrite_local (C : Band.Certificate) (A : Finset (Fin 67)) (v : Fin 67) :
    Band.localBound C (flag A v) (bareDegree G v) ≤
      C.low + (if 6 ≤ bareDegree G v then C.high-C.low else 0) -
      (if v ∈ Band.heavySet G then C.theta else 0) - (if v ∈ A then C.core else 0) := by
  simp only [Band.localBound,flag,decide_eq_true_eq,Band.heavySet,mem_filter,mem_univ,true_and]
  split <;> omega

omit h4 cap ne in
private theorem sum_local (A : Finset (Fin 67)) (cnt : (21 : Int) ≤ A.card)
    (localBound : ∀ v, physical G X T r A v ≤
      T.base.low + (if 6 ≤ bareDegree G v then T.base.high-T.base.low else 0) -
      (if v ∈ Band.heavySet G then T.base.theta else 0) - (if v ∈ A then T.base.core else 0)) :
    Band.globalCost T.base.L (Band.heavySet G).card A.card +
      (∑ v, physical G X T r A v) - (T.scale : Int)*r.target ≤
        population T r (Band.heavySet G).card := by
  have sum := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
  have count : (univ.filter fun v => 6 ≤ bareDegree G v).card = 22 := hc
  rw [count] at sum
  have core := mul_le_mul_of_nonneg_right cnt ok.paidCore
  unfold population Band.population Band.globalCost
  rw [ok.noNu]
  omega

theorem upper :
    Band.globalCost T.base.L (Band.heavySet G).card (live G univ).card +
      (∑ v, physical G X T r (live G univ) v) - (T.scale : Int)*r.target ≤
        population T r (Band.heavySet G).card := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X T r (live G univ) v ≤
      T.base.low + (if 6 ≤ bareDegree G v then T.base.high-T.base.low else 0) -
      (if v ∈ Band.heavySet G then T.base.theta else 0) - (if v ∈ live G univ then T.base.core else 0) := by
    have part := original_partition G v
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have cut (hf : flag (live G univ) v = true) : 8 ≤ G.degree v-bareDegree G v ∧
        4 ≤ G.degree v-bareDegree G v-(X v).I.card ∧
        (G.degree v-bareDegree G v = 8 → bareDegree G v = 5 → 3 ≤ highBareContacts G v) := by
      have hv : v ∈ live G univ := of_decide_eq_true hf
      have three := live_eight_three h4 cap X v hv
      obtain ⟨J,crit,_,hv⟩ := mem_live.mp hv
      exact ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v),three⟩
    have up := ok.score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (small_child G X h4 cap hc.le v) (retained_anchor_limits h4 cap (X v))
      (X v).lookup cost _ cut
    exact up.trans (rewrite_local G _ _ _)
  exact sum_local G X hc ok _ (Int.ofNat_le.mpr (pool_min (fun _ c => c.twenty_one) ne)) localBound

theorem exclude (req : Satisfied G X r)
    (neg : population T r (Band.heavySet G).card < 0) : False := by
  have lo := lower G X h4 cap hc ne ok req
  have hi := upper G X h4 cap hc ne ok
  omega

#print axioms priced
#print axioms sum_requirement
#print axioms lower
#print axioms upper
#print axioms exclude
end Erdos151.Order67.G11.TwentyTwo
