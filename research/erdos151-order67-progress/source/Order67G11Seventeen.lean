import Order67G11SeventeenScans
import Order67G11SeventeenTables
import Order67G11SeventeenNoColour
import Order67G11CoreBalance
import Order67G11MixedLedger

/-! The order-67 cutoff through seventeen high vertices. All contributions,
including the core correction, use the same family of retained sets. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical
namespace G11.Seventeen
open Generalisation12.Luna G12 G11Core

theorem priced : Priced childTable 17 13 13 33 := by
  intro b t
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | ⟨_ | u⟩⟩
  · exact ⟨rfl,17,by omega,table17_sound⟩
  · exact ⟨rfl,16,by omega,table16_sound⟩
  · exact ⟨rfl,15,by omega,table15_sound⟩
  · exact ⟨rfl,14,by omega,table14_sound⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G ≤ 17)

noncomputable def physicalRoot (v : Fin 67) : Int :=
  rootScore (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (X v).low (received (fun x => (X x).I) v)

noncomputable def physicalBonus (v : Fin 67) : Int :=
  coreScore (G.degree v-bareDegree G v) (X v).I.card (received (fun x => (X x).I) v)

include h4 cap hc

theorem total_lower : 0 ≤ ∑ v, physicalRoot G X v := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have := original_partition G v
    have := hd v
    omega
  have del := selected_deletion G X (by decide : 33 ≤ 100) priced h4 hc hb
  have charge := mixed_ledger_nonneg G X R P paidPairs paidMarks convexSteps h4 cap le_rfl hc
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  unfold physicalRoot rootScore
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Y,
    mul_zero,add_zero,add_assoc]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg deletion) del) charge

theorem total_upper {J : SimpleGraph (Fin 67)} (crit : Critical G J) :
    (∑ v, physicalRoot G X v) + (∑ v ∈ active J, physicalBonus G X v) + 22868 ≤
      (15 : Int)*core+core9 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have small := small_child G X h4 cap hc Sixteen.closed12_sound rfl rfl
  have localBound (v : Fin 67) :
      physicalRoot G X v + (if v ∈ active J then physicalBonus G X v else 0) ≤
      low + if 6 ≤ bareDegree G v then high-low else 0 := by
    have part := original_partition G v
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have cut (hv : v ∈ active J) : 8 ≤ G.degree v-bareDegree G v ∧
        4 ≤ G.degree v-bareDegree G v-(X v).I.card :=
      ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v)⟩
    have upper := rootScore_le (hd v) (by omega : bareDegree G v ≤ G.degree v) (retention_le G X v)
      (highBareContacts_le G v) (count_le G X v) (small v) (X v).lookup cost _ cut
    exact upper.trans (by split <;> omega)
  have h := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  exact (add_le_add_left h 22868).trans (population_lt (show (highSet G).card ≤ 17 from hc))

theorem exclude67 : False := by
  obtain ⟨J,crit⟩ := exists_critical G h4 (marked_noncolourable G h4 cap hc)
  let A : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have d := total_lower G A h4 cap hc
  have b : (15 : Int)*core+core9 ≤ ∑ v ∈ active J, physicalBonus G A v :=
    crit.bonus A core core9 coreY
  have u := total_upper G A h4 cap hc crit
  omega

#print axioms priced
#print axioms total_lower
#print axioms total_upper
#print axioms exclude67
end G11.Seventeen

theorem safe_fourteen_of_at_most_seventeen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 17) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  exact G11.Seventeen.exclude67 G h4 cap hc

theorem transversal_of_at_most_seventeen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 17) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_seventeen_high h4 hc)

#check safe_fourteen_of_at_most_seventeen_high
#check transversal_of_at_most_seventeen_high
#print axioms safe_fourteen_of_at_most_seventeen_high
#print axioms transversal_of_at_most_seventeen_high
end Erdos151.Order67
