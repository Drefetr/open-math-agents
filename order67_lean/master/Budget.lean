import order67_lean.master.Choice
import order67_lean.master.Allowance

/-! A deletion strategy for the unweighted comparison. The witness floor
is used on each noncolourable remainder. Both the payment and the credit
are for the actual vertex chosen at that step. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host}

/-- Choose the least slack, where slack is 13 minus live marked degree
minus remaining bare degree. Bound the payment backwards from the first
colourable set. There are n+1 deletions. The auxiliary variable b
charges 18 for the last witness, and 8 plus the deleted vertex's internal
excess at each previous step. -/
theorem paid_suffix (k : K4Free G) (cap : Cap G) (small : supportSize G ≤ 43)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {P : Set67} {j : Nat} {p a : Int} (w : Walk G j P p a)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (n : Nat) (S : Set67) (u v b : Int), Walk G (j+(n+1)) S u v ∧ Colourable (inherited G S) ∧
      27+n ≤ count (live G P) ∧ 18 + 8*(n : Int) ≤ b ∧ b ≤ energy G P ∧
      b ≤ liveDebt G P ∧
      p + 36*((n : Int)+1) - 2*(b - (18+8*(n : Int))) -
        2*allowance n (liveDebt G P - b) ≤ u := by
  obtain ⟨x,hx,q,z,top,avg⟩ := choose_live k cap bad
  have pay : payAt G P x = 36 - 4 * slackAt G P x - 2 * extra G P x := by
    unfold payAt slackAt extra
    omega
  have le := Int.mul_nonneg (Int.natCast_nonneg (count (live G P))) z
  have pick (m : Int) (pos : 0 < m) (size : m ≤ (count (live G P) : Int))
      (b : Int) (low : b ≤ energy G P) : slackAt G P x ≤ (liveDebt G P - b) / m := by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.mul_comm]
    have := Int.mul_le_mul_of_nonneg_right size z
    omega
  by_cases good : Colourable (inherited G (erase P x))
  · obtain ⟨Q,h,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    have sz : 27 ≤ count (live G P) :=
      Nat.le_trans (fl Q h) (count_mono (WitnessCore.supported_live h s))
    have e := Int.le_trans (ex Q h) (energy_contains k h s)
    have := pick 27 (by decide) (by omega) 18 e
    refine ⟨0,_,_,_,18,w.step hx,good,by omega,by omega,e,by omega,?_⟩
    rw [allowance]
    omega
  obtain ⟨n,S,u,v,b,t,c,sz,base,hi,_,paid⟩ :=
    paid_suffix k cap small fl ex (w.step hx) good
  let B := b + 8 + extra G P x
  have new : B ≤ energy G P := by
    have h := energy_pay k fl small hx good
    unfold B extra
    omega
  have := shrink hx
  have bound := pick (28+(n : Int)) (by omega) (by omega) B new
  have debt : liveDebt G (erase P x) - b ≤ liveDebt G P - B + 13 - 2*slackAt G P x := by
    have h := debt_step k cap hx
    unfold B slackAt
    omega
  have slope := Int.le_trans
    (Int.add_le_add_left (allowance_mono (n := n) debt) (2 * slackAt G P x))
    (allowance_step bound)
  rw [show j+1+(n+1) = j+(n+1+1) by omega] at t
  refine ⟨n+1,S,u,v,B,t,c,by omega,?_,new,by omega,?_⟩ <;> unfold B at * <;> omega
termination_by count (live G P)
decreasing_by exact shrink hx

noncomputable def allowanceLoss (G : Host) (cutoff : Int) : Int :=
  (3 * (supportSize G : Int) + 9 * exc (J G) + 7 * debt G - cutoff) / 7

open ComparisonFloors in
/-- The only price inputs to this arithmetic are the comparison floors.
The number of deletions is derived from the energy budget. -/
theorem paid_walk (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (small : supportSize G ≤ 43) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (hi : exc (J G) ≤ 102)
    {cutoff : Int} (rate : cutoff ≤ 57 ∨ (exc (J G) ≤ 97 ∧ cutoff ≤ 107)) :
    ∃ j P p a, Walk G j P p a ∧ Colourable (inherited G P) ∧ 1 ≤ j ∧ j ≤ 11 ∧
      1336 ≤ 4 * (val strong13 (67-j) : Int) + p + allowanceLoss G cutoff := by
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  obtain ⟨n,S,u,v,b,w,c,t,base,energyHi,lim,paid⟩ :=
    paid_suffix k cap small fl ex .root start
  rw [energy,WitnessCore.live_all] at energyHi
  change b ≤ exc (J G) at energyHi
  rw [WitnessCore.live_all] at t
  change 27+n ≤ supportSize G at t
  rw [debt_root] at lim paid
  have := debt_upper G
  have cert := allowance_bound (n := n) (g := debt G - b) (by omega) (by omega) (by omega)
  rw [Nat.zero_add] at w
  refine ⟨_,_,_,_,w,c,by omega,by omega,?_⟩
  unfold allowanceLoss
  split at cert <;> omega

end Erdos151.Order67.Master
