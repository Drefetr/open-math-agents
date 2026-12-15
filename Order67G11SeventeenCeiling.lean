import Order67G11SeventeenCeilingScan
import Order67G11SeventeenTables
import Order67G11MixedLedger

/-! A cap-eleven predecessor loses one unit of high budget whenever
the deleted root or one of its bare neighbours is high. -/
namespace Erdos151.Order67.G11.Seventeen
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

namespace Ceiling

theorem priced : Priced column 17 13 12 40 := by
  intro b t
  unfold column
  split
  · exact ⟨rfl,16,by split <;> omega,table16_11_sound⟩
  · exact ⟨rfl,17,by omega,table17_11_sound⟩

variable (G : SimpleGraph (Fin 60)) (X : ∀ v, SharedRoot G v 12)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
  (hc : Erdos151.Order67.highCount G ≤ 17)

noncomputable def physical (v : Fin 60) : Int :=
  score (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (X v).low (received (fun x => (X x).I) v)

include h4 cap hc

theorem total_lower : 0 ≤ ∑ v, physical G X v := by
  have hb (v : Fin 60) : bareDegree G v ≤ 13 := by
    have hd : G.degree v ≤ 12 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have := original_partition G v
    omega
  have del := selected_deletion G X (by decide : 40 ≤ 100) priced h4 hc hb
  have charge := mixed_ledger_nonneg G X R P paidPairs paidMarks convexSteps
    h4 cap (by decide : 12 ≤ 13) hc
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  unfold physical score
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Y,
    mul_zero,add_zero,add_assoc]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg deletion) del) charge

theorem total_upper : (∑ v, physical G X v) ≤ -10860 := by
  have hd (v : Fin 60) : G.degree v ≤ 12 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 60) : bareDegree G v ≤ G.degree v := by
    have := original_partition G v
    omega
  have localBound (v : Fin 60) : physical G X v ≤ -181 := by
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap (by decide : 12 ≤ 13)).trans
      (lambda_upper G hd v)
    have price := selected_price G X priced h4 hc
      (fun x => (hb x).trans ((hd x).trans (by decide))) v
    exact score_le (hd v) (hb v) (retention_le G X v) (highBareContacts_le G v)
      (count_le G X v) price.1 (X v).lookup cost
  have h := sum_le_sum (s := (univ : Finset (Fin 60))) (fun v _ => localBound v)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans (by decide)

end Ceiling

theorem exclude60 (G : SimpleGraph (Fin 60)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
    (hc : Erdos151.Order67.highCount G ≤ 17) : False := by
  let X : ∀ v, SharedRoot G v 12 := fun v => Classical.choice (shared_root_exists G v 12 h4 cap)
  have h := (Ceiling.total_lower G X h4 cap hc).trans (Ceiling.total_upper G X h4 cap hc)
  omega

theorem closed12_sound : closed12.Sound 17 13 12 := by
  intro V _ _ L _ _ h4 cap hc hb
  have hlt : Fintype.card V < 60 := labelled_card_lt_of_original_exclusion
    (fun G hG hcap hH _ => exclude60 G hG hcap hH) L h4 cap hc hb
  refine ⟨?_,?_⟩
  · change (!true || decide (Fintype.card V < closed12.stop)) = true
    rw [show closed12.stop = 60 by decide,decide_eq_true hlt]
    rfl
  · have eq : closed12.price (Fintype.card V) = table17.price (Fintype.card V) := by
      have h : (List.range 60).all (fun n => decide (closed12.price n = table17.price n)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hlt))
    rw [eq]
    exact (table17_sound L h4 cap hc hb).2

#print axioms Ceiling.total_lower
#print axioms Ceiling.total_upper
#print axioms exclude60
#print axioms closed12_sound
end Erdos151.Order67.G11.Seventeen
