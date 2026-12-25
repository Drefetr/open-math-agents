import GeneralCap14Scalar

/-!
Select a live vertex with the most remaining bare neighbours, breaking
ties arbitrarily. For this walk the debt update alone suffices to
lower-bound payment. No excess floor beyond eight is needed.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n : Nat} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n}

def debtAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Int :=
  6 - into (bare G) P x

def debtOn (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Int :=
  ∑ x ∈ liveSet G P, debtAt G P x

theorem root_live (G : SimpleGraph (Fin n)) : liveSet G univ = activeSet G := by
  ext v
  simp only [liveSet_univ,mem_activeSet]

theorem debt_root (G : SimpleGraph (Fin n)) : debtOn G univ = D14 G := by
  simp only [debtOn,debtAt,root_live,into_card,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change (supportSize G : Int) * 6 - B G = _
  rw [D14,mul_comm]

theorem debt_dominates (h4 : G.CliqueFree 4) (cap : graphCap G 14) (x : Fin n) :
    into (markedGraph G) (liveSet G P) x - 8 ≤ debtAt G P x := by
  have b := into_mono (bare G) (subset_univ P) x
  have m := into_mono (markedGraph G) (subset_univ (liveSet G P)) x
  rw [into_card (bare G) univ] at b
  rw [into_card (markedGraph G) univ] at m
  have d := degree_partition G x
  have capD := graphDegree_le_of_cap h4 cap x
  change into (bare G) P x ≤ (graphDegree (bare G) x : Int) at b
  change into (markedGraph G) (liveSet G P) x ≤
    (graphDegree (markedGraph G) x : Int) at m
  unfold debtAt
  omega

theorem debt_energy (h4 : G.CliqueFree 4) (cap : graphCap G 14) :
    energy G P ≤ debtOn G P := by
  rw [energy_sum]
  exact sum_le_sum (fun v _ => debt_dominates h4 cap v)

/-- Only bare neighbours still live after the deletion contribute to
the increase. Discarded old debts are nonnegative. -/
theorem debt_erase (h4 : G.CliqueFree 4) (cap : graphCap G 14) (hx : Live G P x) :
    debtOn G (P.erase x) ≤ debtOn G P + 6 - 2*debtAt G P x := by
  let U := liveSet G P
  let S := liveSet G (P.erase x)
  have liveX : x ∈ U := mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : S ⊆ U.erase x := fun v hv => mem_erase.mpr
    ⟨(mem_erase.mp (mem_filter.mp hv).1).1, liveSet_subset (erase_subset x P) hv⟩
  have old : (∑ v ∈ S, debtAt G P v) ≤ ∑ v ∈ U.erase x, debtAt G P v :=
    sum_le_sum_of_subset_of_nonneg sub fun v hv _ =>
      (live_weight_nonneg h4 (mem_of_mem_erase hv)).trans (debt_dominates h4 cap v)
  have inc : (∑ v ∈ S, incidence (bare G) x v) ≤ into (bare G) P x :=
    sum_le_sum_of_subset_of_nonneg (fun v hv => mem_of_mem_erase
      (mem_filter.mp hv).1) (fun v _ _ => by unfold incidence; split <;> omega)
  have row (v : Fin n) : debtAt G (P.erase x) v =
      debtAt G P v + incidence (bare G) x v := by
    have cut : into (bare G) (P.erase x) v + incidence (bare G) v x =
        into (bare G) P v := sum_erase_add P _ hx.mem
    have sym : incidence (bare G) v x = incidence (bare G) x v := by
      simp only [incidence, (bare G).adj_comm v x]
    rw [sym] at cut
    unfold debtAt
    omega
  have decomp := sum_erase_add U (debtAt G P) liveX
  have here : debtAt G P x = 6 - into (bare G) P x := rfl
  change (∑ v ∈ S, debtAt G (P.erase x) v) ≤ (∑ v ∈ U, debtAt G P v) + _ - _
  simp only [row,sum_add_distrib]
  omega


/-- A monotone minorant of the gap update. The neighbouring quotient
accounts for the single-unit dip just before a multiple of the divisor. -/
def advance (j x : Nat) : Nat :=
  x + 6 - (x/(21+j) + (x+1)/(21+j))

theorem advance_mono (j : Nat) : Monotone (advance j) := by
  apply monotone_nat_of_le_succ
  intro x
  have h := Nat.div_le_div_right (c := 21+j) (show x+1+1 ≤ x+(21+j) by omega)
  rw [Nat.add_div_right x (by omega : 0 < 21+j)] at h
  unfold advance
  omega

def finalDebt : Nat → Nat → Nat
  | 0, x => advance 0 x
  | k+1, x => finalDebt k (advance (k+1) x)

private theorem advance_le {g : Int} {x : Nat} (hx : (x : Int) ≤ g) (k : Nat) :
    (advance k x : Int) ≤ g + 6 - 2*(g/(21+k)) := by
  have h0 : 0 ≤ g := by omega
  have sub : g/(21+k) ≤ g/2 := by
    have le : (2 : Int) ≤ 21+k := by omega
    apply (Int.le_ediv_iff_mul_le (by decide : (0:Int) < 2)).mpr
    have pos : 0 < (21 : Int)+k := by omega
    exact (Int.mul_le_mul_of_nonneg_left le (Int.ediv_nonneg h0 pos.le)).trans
      (Int.ediv_mul_le g (by omega))
  have up := advance_mono k (show x ≤ g.toNat by omega)
  have inc := Nat.div_le_div_right (c := 21+k) (show g.toNat ≤ g.toNat+1 by omega)
  have eq : ((g.toNat/(21+k) : Nat) : Int) = g/(21+k) := by
    rw [Int.natCast_ediv, Int.toNat_of_nonneg h0]
    push_cast
    rfl
  unfold advance at up ⊢
  omega

/-- The payment bound holds for any accounting ceiling g above the
actual current debt. At a step the ceiling increases by exactly 6-2r,
even when extra vertices cease to be live and the actual debt falls
further. The argument y tracks a lower bound on the ceiling. -/
theorem paid_suffix (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    {P : Finset (Fin n)} {i : Nat} {p a : Int} (w : Walk G i P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v, Walk G (i+(k+1)) S (p+u) (a+v) ∧
      GraphColourable (restrict (markedGraph G) S) ∧ 21+k ≤ (liveSet G P).card ∧
      ∀ (g : Int) (y : Nat), debtOn G P ≤ g → (y : Int) ≤ g →
        28*((k : Int)+1) + 2*finalDebt k y ≤ u + 2*g := by
  obtain ⟨x,mem,least⟩ := exists_min_image _ (debtAt G P) (liveSet_nonempty_of_bad bad)
  have hx : Live G P x := (mem_filter.mp mem).2
  let r := debtAt G P x
  have extra := live_weight_nonneg h4 mem
  have r0 : 0 ≤ r := extra.trans (debt_dominates h4 cap x)
  have pay : 40 - 4*r ≤ payAt G P x := by
    unfold payAt
    dsimp [r,debtAt]
    omega
  have avg : ((liveSet G P).card : Int)*r ≤ debtOn G P := by
    have est : (∑ _ ∈ liveSet G P, r) ≤ ∑ v ∈ liveSet G P, debtAt G P v :=
      sum_le_sum fun v hv => least v hv
    simpa only [sum_const,nsmul_eq_mul,debtOn] using est
  have pick (k : Nat) (size : 21+k ≤ (liveSet G P).card)
      (g : Int) (y : Nat) (ceil : debtOn G P ≤ g) (floor : (y : Int) ≤ g) :
      (advance k y : Int) ≤ g + 6 - 2*r := by
    have upper : r ≤ g/(21+k) := by
      apply (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 21+k)).mpr
      rw [Int.mul_comm]
      apply le_trans _ (avg.trans ceil)
      exact mul_le_mul_of_nonneg_right (by omega) r0
    have := advance_le floor k
    omega
  by_cases good : GraphColourable (restrict (markedGraph G) (P.erase x))
  · have size : 21 ≤ (liveSet G P).card := by
      obtain ⟨Q,q,inside,_⟩ := hx
      apply (intrinsic_floors h4 q).1.trans
      unfold order gcount graphSupport
      apply card_le_card
      intro y hy
      simp only [mem_filter,mem_univ,true_and] at hy
      have inQ : y ∈ Q.support := hy
      exact mem_filter.mpr ⟨inside y inQ,Q,q,inside,inQ⟩
    refine ⟨0,_,payAt G P x,creditAt G P x,w.step hx,good,size,?_⟩
    intro g y ceil floor
    have := pick 0 size g y ceil floor
    rw [finalDebt]
    omega
  · obtain ⟨k,S,u,v,tail,last,sz,lower⟩ := paid_suffix h4 cap (w.step hx) good
    have shrink := liveSet_card_step hx
    have size : 21+(k+1) ≤ (liveSet G P).card := by omega
    refine ⟨k+1,S,payAt G P x+u,creditAt G P x+v,?_,last,size,?_⟩
    · rw [add_assoc p,add_assoc a,show i+1+(k+1) = i+(k+1+1) by omega] at tail
      exact tail
    intro g y ceil floor
    have cut : debtOn G (P.erase x) ≤ g+6-2*r :=
      (debt_erase h4 cap hx).trans (by dsimp only [r]; omega)
    have tailPay := lower _ _ cut (pick (k+1) size g y ceil floor)
    rw [finalDebt]
    omega
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega


def fee (k : Nat) : Int := 28*((k : Int)+1) + 2*finalDebt k (8*(k+1))

theorem paid_walk (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      21+k ≤ supportSize G ∧ 8*((k : Int)+1) ≤ exc (J G) ∧
      fee k ≤ p + 2*D14 G := by
  have start : ¬ GraphColourable (restrict (markedGraph G) univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,mem_univ _,mem_univ _⟩ ⟨yz,mem_univ _,mem_univ _⟩ ⟨zx,mem_univ _,mem_univ _⟩⟩
  obtain ⟨k,S,p,a,w,good,size,low⟩ := paid_suffix h4 cap (Walk.root (G := G)) start
  rw [root_live] at size
  simp only [Nat.zero_add,Int.zero_add] at w
  have depth := depth_bound h4 (fun _ q => (intrinsic_floors h4 q).2) w
  have bill := debt_energy (P := univ) h4 cap
  rw [energy_root] at bill
  refine ⟨k,S,p,a,w,good,size,by omega,?_⟩
  rw [← debt_root]
  exact low _ _ le_rfl (by omega)

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
