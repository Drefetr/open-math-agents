import Order67G11TwentyScan
import Order67G11TwentyTables
import Order67G11TwentyColour
import Order67G11BandPhysical
import Order67G11RemovalCaps
import Order67G11Star

/-! Each finite offer contradicts its own weighted lower bound. Both sums
use the chosen critical graph, including the marked incidence term, and
one fixed retention family for the deletion and the star constraints. -/
namespace Erdos151.Order67.G11.Twenty
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

theorem priced : Priced childTable 20 13 13 33 := by
  intro b t
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | u⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨rfl,20,by omega,table20_sound⟩
  · exact ⟨rfl,19,by omega,table19_sound⟩
  · exact ⟨rfl,18,by omega,table18_sound⟩
  · exact ⟨rfl,17,by omega,table17_sound⟩
  · exact ⟨rfl,16,by omega,table16_sound⟩
  · exact ⟨rfl,15,by omega,table15_sound⟩
  · exact ⟨rfl,14,by omega,table14_sound⟩
  · exact ⟨rfl,13,by omega,table13_sound⟩
  · exact ⟨rfl,12,by omega,table12_sound⟩

variable {T : Offer} {r : Requirement} (G : SimpleGraph (Fin 67))
  (X : ∀ v, SharedRoot G v 13) {J : SimpleGraph (Fin 67)}

def Satisfied (G J : SimpleGraph (Fin 67)) (r : Requirement) : Prop :=
  r.target ≤ r.evaluate (residualW G univ) (initialEnergy G) (initialExcess G)
    (markedMass G J) (bareShortfall G)

theorem sum_requirement (J : SimpleGraph (Fin 67)) (r : Requirement) :
    (∑ v, r.localCost (flag (active J) v) (G.degree v) (bareDegree G v)) =
      r.evaluate (residualW G univ) (initialEnergy G) (initialExcess G)
        (markedMass G J) (bareShortfall G) := by
  rw [residualW_univ]
  simp only [Requirement.localCost, Requirement.evaluate, initialEnergy, initialExcess,
    bareShortfall, markedMass, flag, decide_eq_true_eq, sum_add_distrib, ← mul_sum,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

noncomputable def physical (T : Offer) (r : Requirement)
    (A : Finset (Fin 67)) (v : Fin 67) : Int :=
  score T r (flag A v) (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low (received (fun x => (X x).I) v)

variable (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 20) (crit : Critical G J) (ok : Valid T r)

include h4 cap hc crit ok

theorem lower (req : Satisfied G J r) :
    (T.scale : Int)*r.target ≤ Band.globalCost T.base.L (Band.heavySet G).card (active J).card +
      ∑ v, physical G X T r (active J) v := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have := original_partition G v
    have := hd v
    omega
  have del := selected_deletion G X (by decide : 33 ≤ 100) priced h4 hc.le hb
  have charge := Band.ledger G X (active J) T.base.L ok.pairsOk ok.marksOk ok.steps
    h4 cap le_rfl hc.le crit.active_marked (Band.marked_large G crit)
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  have star := star_balance_nonneg G X hd (fun v => strongContactFloor (G.degree v) (bareDegree G v))
    (fun v => strongContactFloor_le_lambdaSum G v h4 cap)
  have pay := mul_nonneg (Int.natCast_nonneg T.star) star
  have extra : r.target ≤
      ∑ v, r.localCost (flag (active J) v) (G.degree v) (bareDegree G v) := by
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

theorem upper :
    Band.globalCost T.base.L (Band.heavySet G).card (active J).card +
      (∑ v, physical G X T r (active J) v) - (T.scale : Int)*r.target ≤
        population T r (Band.heavySet G).card := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X T r (active J) v ≤
      T.base.low + (if 6 ≤ bareDegree G v then T.base.high-T.base.low else 0) -
      (if v ∈ Band.heavySet G then T.base.theta else 0) - (if v ∈ active J then T.base.core else 0) := by
    have part := original_partition G v
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have cut (hf : flag (active J) v = true) : 8 ≤ G.degree v-bareDegree G v ∧
        4 ≤ G.degree v-bareDegree G v-(X v).I.card := by
      have hv : v ∈ active J := of_decide_eq_true hf
      exact ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v)⟩
    have up := ok.score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (small_child G X h4 cap hc.le v) (X v).lookup cost _ cut
    refine up.trans ?_
    simp only [Band.localBound,flag,decide_eq_true_eq,Band.heavySet,mem_filter,mem_univ,true_and]
    split <;> omega
  have sum := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
  have count : (univ.filter fun v => 6 ≤ bareDegree G v).card = 20 := hc
  rw [count] at sum
  have cnt : (20 : Int) ≤ (active J).card := Int.ofNat_le.mpr crit.twenty
  have core := mul_le_mul_of_nonneg_right cnt ok.paidCore
  unfold population Band.population Band.globalCost
  rw [ok.noNu]
  omega

include X in
theorem exclude (req : Satisfied G J r)
    (neg : population T r (Band.heavySet G).card < 0) : False := by
  have lo := lower G X h4 cap hc crit ok req
  have hi := upper G X h4 cap hc crit ok
  omega

#print axioms priced
#print axioms sum_requirement
#print axioms lower
#print axioms upper
#print axioms exclude
end Erdos151.Order67.G11.Twenty
