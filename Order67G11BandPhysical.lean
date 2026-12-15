import Order67G11BandLedger
import Order67G11OfferPrice
import Order67G11Clipped

/-! A graph-level contradiction from one verified certificate selected
by the size of the critical graph and the number of large bare degrees. -/
namespace Erdos151.Order67.G11.Band
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable {K : Nat} {p : Nat → Nat → Table} {T : Certificate}
  (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
  (hc : Erdos151.Order67.highCount G = K)
  {J : SimpleGraph (Fin 67)} (crit : Critical G J) (ok : Valid T K p)

noncomputable def physical (T : Certificate) (K : Nat) (p : Nat → Nat → Table)
    (A : Finset (Fin 67)) (v : Fin 67) : Int :=
  score T K p (flag A v) (G.degree v) (bareDegree G v) (X v).I.card
    (highBareContacts G v) (X v).low (received (fun x => (X x).I) v)

include h4 cap hc crit ok

theorem lower (price : Priced p K 13 13 33) :
    0 ≤ globalCost T.L (heavySet G).card (active J).card +
      ∑ v, physical G X T K p (active J) v := by
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have := original_partition G v
    omega
  have del := selected_deletion G X (by decide : 33 ≤ 100) price h4 hc.le hb
  have charge := ledger G X (active J) T.L ok.pairsOk ok.marksOk ok.steps h4 cap le_rfl hc.le
    crit.active_marked (marked_large G crit)
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib,sum_received (fun v => (X v).I),sub_self]
  unfold physical score
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Y,mul_zero,add_zero]
  rw [show (67 : Nat)-1 = 66 from rfl] at del
  have lowerDel := mul_nonneg (Int.natCast_nonneg T.deletion) del
  omega

theorem upper
    (small : ∀ v, K-17 ≤ highBareContacts G v + (if 6 ≤ bareDegree G v then 1 else 0) →
      66-G.degree v+(X v).I.card ≤ 59) :
    globalCost T.L (heavySet G).card (active J).card +
      (∑ v, physical G X T K p (active J) v) ≤ population T K (heavySet G).card (active J).card := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X T K p (active J) v ≤
      T.low + (if 6 ≤ bareDegree G v then T.high-T.low else 0) -
      (if v ∈ heavySet G then T.theta else 0) - (if v ∈ active J then T.core else 0) := by
    have part := original_partition G v
    have cost := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have cut (hf : flag (active J) v = true) : 8 ≤ G.degree v-bareDegree G v ∧
        4 ≤ G.degree v-bareDegree G v-(X v).I.card := by
      have hv : v ∈ active J := of_decide_eq_true hf
      exact ⟨(crit.positive v hv).trans (crit.degree_le v),crit.cover_ge_four hv (X v)⟩
    have up := ok.score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (small v) (X v).lookup cost _ cut
    refine up.trans ?_
    simp only [Band.localBound,flag,decide_eq_true_eq,heavySet,mem_filter,mem_univ,true_and]
    split <;> omega
  have sum := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
  have count : (univ.filter fun v => 6 ≤ bareDegree G v).card = K := hc
  rw [count] at sum
  unfold population
  omega

theorem exclude (price : Priced p K 13 13 33)
    (small : ∀ v, K-17 ≤ highBareContacts G v + (if 6 ≤ bareDegree G v then 1 else 0) →
      66-G.degree v+(X v).I.card ≤ 59)
    (neg : population T K (heavySet G).card (active J).card < 0) : False :=
  not_lt_of_ge ((lower G X h4 cap hc crit ok price).trans (upper G X h4 cap hc crit ok small)) neg

#print axioms lower
#print axioms upper
#print axioms exclude
end Erdos151.Order67.G11.Band
