import GeneralCap14Bare
import GeneralCap14Hits

/-!
The scalar contact inequality on large active sets. We use only the
ambient degree partition, the two directed cuts and a single witness.
In particular the estimate is independent of any terminal comparison,
completion, signing reduction, retained assignment or payment walk.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

theorem positive_witness (pos : 0 < supportSize G) : ∃ Q, Witness G Q := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (activeSet G).card from pos)
  obtain ⟨Q,w,_⟩ := mem_activeSet.mp hv
  exact ⟨Q,w⟩

theorem energy_witness (h4 : G.CliqueFree 4) (w : Witness G Q) :
    exc Q ≤ exc (J G) := by
  rw [← energy_root]
  exact energy_contains h4 w (fun _ _ => mem_univ _)

/-- Literal-cap versions, independent of the ambient Ramsey number. -/
def X14 (G : SimpleGraph (Fin n)) : Int :=
  ∑ v, if active G v then 0 else max 0 ((G.degree v : Int)-10)
def D14 (G : SimpleGraph (Fin n)) : Int := 6*(supportSize G : Int)-B G

theorem high_sum (G : SimpleGraph (Fin n)) : ∑ v, (cutRow G v).high = X14 G := by
  simp only [CutRow.high,row_degree]
  simp only [cutRow,decide_eq_true_eq,X14]

theorem debt_sum (G : SimpleGraph (Fin n)) : ∑ v, (cutRow G v).debt = D14 G := by
  simp only [CutRow.debt,cutRow,decide_eq_true_eq]
  rw [sum_live,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change (supportSize G : Int) * 6 - B G = _
  rw [D14,mul_comm]

theorem width_sum (G : SimpleGraph (Fin n)) : ∑ v, (cutRow G v).width = graphWidth G := by
  unfold graphWidth
  simp only [CutRow.width,row_degree,degree_eq]
  rfl

theorem X14_eq (cap14 : safeSetCap n = 14) (G : SimpleGraph (Fin n)) :
    X14 G = ∑ v, graphPureExcess G (active G) v := by
  simp only [X14,graphPureExcess,degree_eq,cap14]
  norm_num

theorem D14_eq (cap14 : safeSetCap n = 14) (G : SimpleGraph (Fin n)) :
    D14 G = graphDebt G (active G) := (debt_eq_B cap14 G).symm

theorem inactive_nonneg (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    {s : Nat} (low : s ≤ supportSize G) :
    0 ≤ ∑ v, (cutRow G v).inactiveReserve s :=
  (inactive_reserve_sum h4 cap).trans (sum_le_sum fun v _ => (cutRow G v).mono low)

/-- All signs and graph hypotheses behind the price inequality are
checked here. The monetary coefficients of the two cut balances can
have either sign, since the balances vanish exactly. -/
theorem CutPrice.bound (p : CutPrice) (valid : p.valid = true)
    (h4 : G.CliqueFree 4) (cap : graphCap G 14) (w : Witness G Q) (low : p.lo ≤ supportSize G) :
    p.width*graphWidth G + p.debt*D14 G + p.high*X14 G +
    p.roots*(3*exc Q + 4*((n : Int)-85)*supportSize G) + p.energy*exc (J G) ≤
      n*p.ic + (p.ac-p.ic)*supportSize G := by
  obtain ⟨signs,test⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_,a,b,c⟩ := of_decide_eq_true signs
  have row (v) := of_decide_eq_true (checkRow test h4 cap v)
  have total := sum_le_sum (s := univ) fun v _ => row v
  simp only [sum_add_distrib,← mul_sum,markFlow_zero,bareFlow_zero,count_live,width_sum,
    debt_sum,high_sum,excess_live,mul_zero,add_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at total
  have first := mul_nonneg c (hit_nonneg h4 cap low)
  have reverse := mul_nonneg b (inactive_nonneg h4 cap low)
  have roots := mul_le_mul_of_nonneg_left (active_reserve_85 h4 cap w) a
  linarith only [total,first,reverse,roots]

/-- An active set of size at least 33 forces a stronger scalar inequality.
The right side decreases with the ambient order. -/
theorem scalar_large (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (size : 33 ≤ supportSize G) :
    28*X14 G + 18*D14 G + 100*((n : Int)-85) ≤ 4980 := by
  obtain ⟨Q,w⟩ := positive_witness (show 0 < supportSize G by omega)
  have q := (intrinsic_floors h4 w).2
  have e := energy_witness h4 w
  have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr size)
    (show (0:Int) ≤ 4*(n-85) by omega)
  rw [mul_comm _ ((33 : Nat) : Int)] at h
  have sn : supportSize G ≤ n := by
    change (activeSet G).card ≤ n
    simpa using card_le_univ (activeSet G)
  by_cases large : 36 ≤ supportSize G
  · have test := scalar36.bound scalar36_checked h4 cap w large
    dsimp only [scalar36] at test
    omega
  by_cases medium : 34 ≤ supportSize G
  · have test := scalar34.bound scalar34_checked h4 cap w medium
    dsimp only [scalar34] at test
    omega
  have test := scalar33.bound scalar33_checked h4 cap w size
  dsimp only [scalar33] at test
  omega

theorem contact_target (lo : 85 ≤ n) :
    (4980 : Int) ≤ (((n+1)*(n-27) : Nat) : Int) := by
  exact Int.ofNat_le.mpr ((show 4980 ≤ 86*58 by decide).trans
    (Nat.mul_le_mul (by omega) (by omega)))

/-- The active bare-incidence version of the requested scalar bound. -/
theorem bare_target_large (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (size : 33 ≤ supportSize G) :
    108*(supportSize G : Int) + 28*X14 G - (((n+1)*(n-27) : Nat) : Int) ≤ 18*B G := by
  have scalar := scalar_large lo h4 cap size
  unfold D14 at scalar
  have := contact_target lo
  omega

theorem scalar_contact_large (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap14 : safeSetCap n = 14) (cap : graphCap G (safeSetCap n))
    (size : 33 ≤ supportSize G) :
    28*(∑ v, graphPureExcess G (active G) v)+18*graphDebt G (active G) ≤
      (((n+1)*(n-27) : Nat) : Int) := by
  rw [← X14_eq cap14,← D14_eq cap14]
  rw [cap14] at cap
  have := scalar_large lo h4 cap size
  have := contact_target lo
  omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
