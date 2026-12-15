import Order67G11EighteenScans
import Order67G11EighteenTables
import Order67G11EighteenColour
import Order67G11SeventeenTables
import Order67G11CoreBalance
import Order67G11FlagLedger

/-! The order-67 cutoff through eighteen high vertices. The active set
of one minimal noncolourable graph determines both sides of each local
comparison. It contributes at least fifteen active vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical
namespace G11.Eighteen
open Generalisation12.Luna G12 G11Core

theorem priced : Priced childTable 18 13 13 33 := by
  intro b t
  unfold childTable
  generalize hu : t + (if 6 ≤ b then 1 else 0) = u
  rcases u with _ | ⟨_ | u⟩
  · exact ⟨rfl,18,by omega,table18_sound⟩
  · exact ⟨rfl,17,by omega,Seventeen.table17_sound⟩
  · exact ⟨rfl,16,by omega,Seventeen.table16_sound⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G ≤ 18)

noncomputable def physicalRoot (A : Finset (Fin 67)) (v : Fin 67) : Int :=
  rootScore (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (X v).low (received (fun x => (X x).I) v) (flag A v)

include h4 cap hc

theorem total_lower {J : SimpleGraph (Fin 67)} (crit : Critical G J) :
    0 ≤ ∑ v, physicalRoot G X (active J) v := by
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have := original_partition G v
    omega
  have del := selected_deletion G X (by decide : 33 ≤ 100) priced h4 hc hb
  have charge := flag_ledger_nonneg G X (active J) R I P paidPairs paidMarks convexSteps
    h4 cap le_rfl hc crit.active_marked
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  unfold physicalRoot rootScore
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Y,
    mul_zero,add_zero,add_assoc]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg deletion) del) charge

theorem total_upper {J : SimpleGraph (Fin 67)} (crit : Critical G J) :
    (∑ v, physicalRoot G X (active J) v) ≤ -13035 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physicalRoot G X (active J) v +
      (if v ∈ active J then (core : Int) else 0) ≤
      low + if 6 ≤ bareDegree G v then high-low else 0 := by
    have part := original_partition G v
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have cut (hf : flag (active J) v = true) : 8 ≤ G.degree v-bareDegree G v ∧
        4 ≤ G.degree v-bareDegree G v-(X v).I.card := by
      have hv : v ∈ active J := of_decide_eq_true hf
      exact ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v)⟩
    have upper := rootScore_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (small_child G X h4 cap hc v) (X v).lookup cost _ cut
    simp only [show flag (active J) v = true ↔ v ∈ active J by simp [flag]] at upper
    exact upper.trans (by split <;> omega)
  have h := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_add_distrib,← sum_filter,sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at h
  have b := population_lt (show (highSet G).card ≤ 18 from hc)
  unfold highSet at b
  have c : (15 : Int)*core ≤ (active J).card*(core : Int) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr crit.order) (Int.natCast_nonneg core)
  omega

theorem exclude67 : False := by
  obtain ⟨J,crit⟩ := exists_critical G h4 (marked_noncolourable G h4 cap hc)
  let A : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have h := (total_lower G A h4 cap hc crit).trans (total_upper G A h4 cap hc crit)
  omega

#print axioms priced
#print axioms total_lower
#print axioms total_upper
#print axioms exclude67
end G11.Eighteen

theorem safe_fourteen_of_at_most_eighteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 18) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  exact G11.Eighteen.exclude67 G h4 cap hc

theorem transversal_of_at_most_eighteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 18) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_eighteen_high h4 hc)

#check safe_fourteen_of_at_most_eighteen_high
#check transversal_of_at_most_eighteen_high
#print axioms safe_fourteen_of_at_most_eighteen_high
#print axioms transversal_of_at_most_eighteen_high
end Erdos151.Order67
