import Order67G11SharpScan
import Order67G11SharpClipped
import Order67G11Pointwise
import Order67G11RootSums

/-! Two applications of the clipped recurrence. The excess from the ordered
high-high marked incidences is nonnegative under the same coefficient check
at both stages. There is no outstanding local score or graph premise. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

variable {n s c K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
  (p : Table) (a : Top)

noncomputable def stageRoot (c : Nat) (v : Fin n) : Int :=
  stageScore n s c p a (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v)
    (X v).low (received (fun x => (X x).I) v)

def PairBounds (c : Nat) : Prop :=
  ∃ r : Nat,
    -(4 * (contactPairBudget G : Int)) + 4*r ≤
      ∑ v, allContactAt n s (G.degree v) (bareDegree G v) (highBareContacts G v)
        (sharpLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) ∧
    -(4 * (contactPairBudget G : Int)) - 2*r ≤
      ∑ v, highContactAt n s c (G.degree v) (bareDegree G v) (highBareContacts G v)

theorem stage_sum_lower (hu : p.j ≤ 100) (prev : p.Sound K 13 (s-1))
    (coef : 2 * a.high ≤ 4 * a.charge) (pairs : PairBounds G X c)
    (h4 : G.CliqueFree 4) (hc : Erdos151.Order67.highCount G ≤ K)
    (hb : ∀ v, bareDegree G v ≤ 13) :
    -(4 * (contactPairBudget G : Int)) * ((a.charge : Int) + a.high) ≤
      ∑ v, stageRoot G X p a c v := by
  obtain ⟨r,all,high⟩ := pairs
  have del := physical_deletion G X hu prev h4 hc hb
  have E : (∑ v, ((highBareContacts G v : Int) -
      Int.ofNat (if 6 ≤ bareDegree G v then bareDegree G v else 0))) = 0 :=
    sum_highIncidence_eq_zero
  have Y : (∑ v, (((X v).I.card : Int) - received (fun x => (X x).I) v)) = 0 := by
    rw [sum_sub_distrib, sum_received (fun v => (X v).I), sub_self]
  unfold stageRoot stageScore
  simp only [sum_add_distrib,← mul_sum]
  rw [E,Y,mul_zero,mul_zero,add_zero,add_zero]
  have ca := mul_le_mul_of_nonneg_left all (Int.natCast_nonneg a.charge)
  have ch := mul_le_mul_of_nonneg_left high (Int.natCast_nonneg a.high)
  have de := mul_nonneg (Int.natCast_nonneg a.deletion) del
  have cr := mul_le_mul_of_nonneg_right
    (show 2 * (a.high : Int) ≤ 4 * (a.charge : Int) by omega) (Int.natCast_nonneg r)
  linarith only [ca,ch,de,cr]

theorem stage_sum_upper (scan : stageScan n s c p a = true) (prev : p.Sound K 13 (s-1))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hc : Erdos151.Order67.highCount G ≤ K) (hs : s ≤ 13)
    (hd : ∀ v, G.degree v ≤ s) (hb : ∀ v, bareDegree G v ≤ 13) :
    (∑ v, stageRoot G X p a c v) ≤
      n * a.lo + (highSet G).card * (a.hi-a.lo) := by
  have localBound (v : Fin n) : stageRoot G X p a c v ≤
      a.lo + if 6 ≤ bareDegree G v then a.hi-a.lo else 0 := by
    have part := original_partition G v
    have point := (strongContactFloorAt_le_lambdaSum G v h4 cap hs).trans (lambda_upper G hd v)
    have upper := stage_local scan (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v) (count_le G X v)
      (child_price G X prev h4 hc hb v).1 (X v).lookup point
    exact upper.trans (by split <;> omega)
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => localBound v)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

theorem stage_exclusion (ok : stageValid n s c p a K = true) (prev : p.Sound K 13 (s-1))
    (price : c = 2*(s-2) ∨ (n = 67 ∧ s = 13 ∧ c = 16))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hc : Erdos151.Order67.highCount G ≤ K) : False := by
  obtain ⟨limits,scan⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨hu,hs,coef⟩ := of_decide_eq_true limits
  have hd (v : Fin n) : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have hb (v : Fin n) : bareDegree G v ≤ 13 := by
    have := original_partition G v
    have := hd v
    omega
  obtain ⟨X⟩ := (show Nonempty (∀ v, SharedRoot G v s) from
    ⟨fun v => Classical.choice (shared_root_exists G v s h4 cap)⟩)
  have pairs : PairBounds G X c := by
    rcases price with rfl|⟨rfl,rfl,rfl⟩
    · refine ⟨0,?_⟩
      simpa only [Nat.cast_zero,mul_zero,add_zero,sub_zero] using clipped_lower_at G X h4 cap hs
    · exact sharp_clipped_lower G X h4 cap
  have bound := (stage_sum_lower G X p a hu prev coef pairs h4 hc hb).trans
    (stage_sum_upper G X p a scan prev h4 cap hc hs hd hb)
  have neg := stage_global ok (show (highSet G).card ≤ K from hc)
  unfold stageTotal at neg
  unfold contactPairBudget at bound
  rw [neg_mul] at bound
  exact (not_lt.mpr (neg_le_iff_add_nonneg.mp bound)) neg

#print axioms stage_sum_lower
#print axioms stage_sum_upper
#print axioms stage_exclusion
end Erdos151.Order67.G11
