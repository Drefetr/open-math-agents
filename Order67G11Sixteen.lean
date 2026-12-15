import Order67G11Fifteen
import Order67G11SixteenScans
import Order67G11OfferPrice
import Order67G11OfferHigh
import Order67G11OfferAll
import Order67G11LowSum

/-! At most sixteen high vertices. The same independent retention at each
root controls the child column, the two local link estimates, the deletion
sum, and the excess on marked incidences at low vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical
namespace G11.Sixteen
open Generalisation12.Luna G12

theorem table8_sound : table8.Sound 16 13 8 :=
  checked_table_sound empty_table_sound checked8

theorem table9_sound : table9.Sound 16 13 9 :=
  checked_table_sound table8_sound checked9

theorem table10_sound : table10.Sound 16 13 10 :=
  checked_table_sound table9_sound checked10

theorem table11_sound : table11.Sound 16 13 11 :=
  checked_table_sound table10_sound checked11

theorem table12_sound : table12.Sound 16 13 12 :=
  checked_table_sound table11_sound checked12

theorem priced : Priced childTable 16 13 13 32 := by
  intro b t
  unfold childTable
  split
  · exact ⟨rfl,15,by split <;> omega,Fifteen.closed12_sound⟩
  · exact ⟨rfl,16,by omega,table12_sound⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G ≤ 16)

noncomputable def physicalRoot (v : Fin 67) : Int :=
  rootScore (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (markedHighContacts G v) (X v).low (received (fun x => (X x).I) v)

include h4 cap hc

theorem total_lower : 0 ≤ ∑ v, physicalRoot G X v := by
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have := original_partition G v
    omega
  have del := selected_deletion G X (by decide : 32 ≤ 100) priced h4 hc hb
  have A := full_all_nonneg G X h4 cap le_rfl hc
  have O := offers_nonneg G Q checkedPairs h4 cap (by decide) le_rfl hc
  have B := low_contact_nonneg G X h4 cap
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  unfold physicalRoot rootScore
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,Y,mul_zero,add_zero]
  exact add_nonneg (add_nonneg (add_nonneg del
    (mul_nonneg (Int.natCast_nonneg charge) A)) O)
    (mul_nonneg (Int.natCast_nonneg lowWeight) B)

theorem total_upper : (∑ v, physicalRoot G X v) ≤ -1696 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 67) : bareDegree G v ≤ G.degree v := by
    have := original_partition G v
    omega
  have localBound (v : Fin 67) : physicalRoot G X v ≤
      low + if 6 ≤ bareDegree G v then high-low else 0 := by
    have point := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have upper := rootScore_le scan_valid (hd v) (hb v) (retention_le G X v)
      (highBareContacts_le G v) (markedHighContacts_le G v) (count_le G X v)
      (selected_price G X priced h4 hc (fun x => (hb x).trans (hd x)) v).1 (X v).lookup point
    exact upper.trans (by split <;> omega)
  have h := sum_le_sum (s := (univ : Finset (Fin 67))) (fun v _ => localBound v)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  exact h.trans (population_neg (show (highSet G).card ≤ 16 from hc))

theorem exclude67 : False := by
  let R : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have h := (total_lower G R h4 cap hc).trans (total_upper G R h4 cap hc)
  omega

#print axioms priced
#print axioms total_lower
#print axioms total_upper
#print axioms exclude67
end G11.Sixteen

theorem safe_fourteen_of_at_most_sixteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 16) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  exact G11.Sixteen.exclude67 G h4 cap hc

theorem transversal_of_at_most_sixteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 16) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_sixteen_high h4 hc)

#check safe_fourteen_of_at_most_sixteen_high
#check transversal_of_at_most_sixteen_high
#print axioms safe_fourteen_of_at_most_sixteen_high
#print axioms transversal_of_at_most_sixteen_high
end Erdos151.Order67
