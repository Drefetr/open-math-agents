import Order67G11TopCheck
import Order67G11Clipped
import Order67G11Pointwise
import Order67G11RootSums

/-! The clipped recurrence at order 67, with no independence-rank split.
The incidence and deletion terms use the same family as the two contact sums. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

theorem Table.Sound.restrict {T : Table} {s H D h d : Nat}
    (prev : T.Sound H D s) (hh : h ≤ H) (hd : d ≤ D) : T.Sound h d s := by
  intro V _ _ L _ _ h4 cap hi deg
  exact prev L h4 cap (hi.trans hh) (fun v => (deg v).trans hd)

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (p : Table) (a : Top)

noncomputable def rootScore (v : Fin 67) : Int :=
  topScore p a (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (X v).low (received (fun x => (X x).I) v)

theorem score_sum_lower {K : Nat} (hu : p.j ≤ 100) (prev : p.Sound K 13 12)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ K) (hb : ∀ v, bareDegree G v ≤ 13) :
    -(4 * (contactPairBudget G : Int)) * ((a.charge : Int) + a.high) ≤
      ∑ v, rootScore G X p a v := by
  obtain ⟨c,h⟩ := clipped_lower G X h4 cap
  have del := physical_deletion G X hu prev h4 hc hb
  have E : (∑ v, ((highBareContacts G v : Int) -
      Int.ofNat (if 6 ≤ bareDegree G v then bareDegree G v else 0))) = 0 :=
    sum_highIncidence_eq_zero
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib, sum_received (fun v => (X v).I), sub_self]
  unfold rootScore topScore
  simp only [sum_add_distrib,← mul_sum]
  rw [E,Y,mul_zero,mul_zero,add_zero,add_zero]
  have hC := mul_le_mul_of_nonneg_left c (Int.natCast_nonneg a.charge)
  have hH := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a.high)
  have hD := mul_nonneg (Int.natCast_nonneg a.deletion) del
  linarith only [hC,hH,hD]

theorem score_sum_upper {K : Nat} (scan : scanTop p a = true) (prev : p.Sound K 13 12)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ K) (hd : ∀ v, G.degree v ≤ 13)
    (hb : ∀ v, bareDegree G v ≤ 13) :
    (∑ v, rootScore G X p a v) ≤
      67 * a.lo + (highSet G).card * (a.hi-a.lo) := by
  have localBound (v : Fin 67) : rootScore G X p a v ≤
      a.lo + if 6 ≤ bareDegree G v then a.hi-a.lo else 0 := by
    have part := original_partition G v
    have point := (strongContactFloor_le_lambdaSum G v h4 cap).trans (lambda_upper G hd v)
    have upper := top_local scan (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (child_price G X prev h4 hc hb v).1 (X v).lookup point
    exact upper.trans (by split <;> omega)
  have h := sum_le_sum (s := (univ : Finset (Fin 67))) (fun v _ => localBound v)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

theorem top_exclusion {K : Nat} (ok : topValid p a K = true) (prev : p.Sound K 13 12)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ K) : False := by
  obtain ⟨hu,scan⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin 67) : bareDegree G v ≤ 13 := by
    have := original_partition G v
    have := hd v
    omega
  obtain ⟨X⟩ := (show Nonempty (∀ v, SharedRoot G v 13) from
    ⟨fun v => Classical.choice (shared_root_exists G v 13 h4 cap)⟩)
  have bound := (score_sum_lower G X p a (of_decide_eq_true hu) prev h4 cap hc hb).trans
    (score_sum_upper G X p a scan prev h4 cap hc hd hb)
  have neg := top_global ok (show (highSet G).card ≤ K from hc)
  unfold topTotal at neg
  unfold contactPairBudget at bound
  rw [neg_mul] at bound
  exact (not_lt.mpr (neg_le_iff_add_nonneg.mp bound)) neg

#print axioms Table.Sound.restrict
#print axioms score_sum_lower
#print axioms score_sum_upper
#print axioms top_exclusion
end Erdos151.Order67.G11
