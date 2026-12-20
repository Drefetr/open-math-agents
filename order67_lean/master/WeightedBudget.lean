import order67_lean.master.FeeStep
import order67_lean.master.LastChoice
import order67_lean.master.WeightedTerminal
import order67_lean.master.Signing

/-! The weighted potential in StrongerDeletion. We sum the actual live
deletion payments backwards from the first colourable remainder. -/

namespace Erdos151.Order67.Master

def wAllowance : Nat → Int → Int
  | 0, g => (792 + 102 * g) / 27
  | n+1, g =>
    let u := g / (28 + (n : Int))
    102 * u + wAllowance n (g + 13 - 2 * u)

/-- A change of at most two in the available debt can increase the
allowance by at most 102. At a quotient jump the recursive inputs occur
in the opposite order. -/
private theorem wAllowance_pair {n : Nat} {g h : Int} (le : g ≤ h) (hi : h ≤ g + 2) :
    wAllowance n g ≤ wAllowance n h ∧ wAllowance n h ≤ wAllowance n g + 102 := by
  induction n generalizing g h with
  | zero =>
    simp only [wAllowance]
    omega
  | succ n ih =>
    let d : Int := 28 + n
    have pos : 0 < d := by unfold d; omega
    have mono := Int.ediv_le_ediv pos le
    have top := Int.ediv_le_ediv pos (show h ≤ g + 1 * d by unfold d; omega)
    rw [Int.add_mul_ediv_right g 1 (by omega)] at top
    change 102 * (g / d) + wAllowance n (g + 13 - 2 * (g / d)) ≤
        102 * (h / d) + wAllowance n (h + 13 - 2 * (h / d)) ∧
      102 * (h / d) + wAllowance n (h + 13 - 2 * (h / d)) ≤
        102 * (g / d) + wAllowance n (g + 13 - 2 * (g / d)) + 102
    by_cases e : g / d = h / d
    · have := ih (g := g + 13 - 2 * (g / d)) (h := h + 13 - 2 * (h / d))
        (by omega) (by omega)
      omega
    · have := ih (g := h + 13 - 2 * (h / d)) (h := g + 13 - 2 * (g / d))
        (by omega) (by omega)
      omega

theorem wAllowance_mono {n : Nat} {g h : Int} (le : g ≤ h) :
    wAllowance n g ≤ wAllowance n h := by
  by_cases e : g = h
  · rw [e]
    exact Int.le_refl _
  exact Int.le_trans (wAllowance_pair (n := n) (g := g) (h := g+1)
      (by omega) (by omega)).1 (wAllowance_mono (by omega))
termination_by (h-g).toNat
decreasing_by omega

theorem wAllowance_step {n : Nat} {g l : Int} (lt : l ≤ g / (28 + (n : Int))) :
    102 * l + wAllowance n (g + 13 - 2 * l) ≤ wAllowance (n+1) g := by
  by_cases e : l = g / (28 + (n : Int))
  · rw [e,wAllowance]
    exact Int.le_refl _
  have hi := wAllowance_step (n := n) (g := g) (l := l+1) (by omega)
  have bound := (wAllowance_pair (n := n) (g := g + 13 - 2 * (l+1))
    (h := g + 13 - 2 * l) (by omega) (by omega)).2
  omega
termination_by (g / (28 + (n : Int)) - l).toNat
decreasing_by omega

open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

noncomputable def potential (G : Host) (P : Set67) : Int :=
  29 * residual G P - fees G P

theorem weighted_step (k : K4Free G) (cap : Cap G) {x : V} (hx : live G P x) :
    potential G (erase P x) + 974 - 102 * slackAt G P x - 44 * extra G P x ≤
      potential G P := by
  have := pay_step k hx
  have := fee_step k cap hx
  unfold potential slackAt extra
  unfold payAt at *
  omega

theorem weighted_suffix {P : Set67} (k : K4Free G) (cap : Cap G) (small : supportSize G ≤ 43)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (n : Nat) (S : Set67) (b : Int), Colourable (inherited G S) ∧
      count S + (n+1) = count P ∧ 27+n ≤ count (live G P) ∧
      18 + 8*(n : Int) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      potential G S + 974*((n : Int)+1) - 44*(b - (18+8*(n : Int))) -
        wAllowance n (liveDebt G P - b) ≤ potential G P := by
  obtain ⟨Q,h,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz : 27 ≤ count (live G P) :=
    Nat.le_trans (fl Q h) (count_mono (WitnessCore.supported_live h s))
  have e := Int.le_trans (ex Q h) (energy_contains k h s)
  obtain ⟨x,hx,q,z,top,avg⟩ := choose_live k cap bad
  have le := Int.mul_nonneg (Int.natCast_nonneg (count (live G P))) z
  have pick (m : Int) (pos : 0 < m) (size : m ≤ (count (live G P) : Int))
      (b : Int) (low : b ≤ energy G P) : slackAt G P x ≤ (liveDebt G P - b) / m := by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.mul_comm]
    have := Int.mul_le_mul_of_nonneg_right size z
    omega
  by_cases low : energy G P < 26
  · obtain ⟨y,hy,good,bound⟩ := weighted_last k cap small fl ex bad low
    have := weighted_step k cap hy
    refine ⟨0,_,18,good,size_step (WitnessCore.live_subset hy),by omega,by omega,e,by omega,?_⟩
    rw [wAllowance]
    omega
  have pay := weighted_step k cap hx
  have size := size_step (WitnessCore.live_subset hx)
  by_cases good : Colourable (inherited G (erase P x))
  · have := pick 27 (by decide) (by omega) 26 (by omega)
    refine ⟨0,_,26,good,size,by omega,by omega,by omega,by omega,?_⟩
    rw [wAllowance]
    omega
  obtain ⟨n,S,b,c,card,sz',base,hi,_,paid⟩ := weighted_suffix k cap small fl ex good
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
    (Int.add_le_add_left (wAllowance_mono (n := n) debt) (102 * slackAt G P x))
    (wAllowance_step bound)
  refine ⟨n+1,S,B,c,by omega,by omega,?_,new,by omega,?_⟩ <;> unfold B at * <;> omega
termination_by count (live G P)
decreasing_by exact shrink hx

open ComparisonFloors in
def weightedLoss (n : Nat) (b g : Int) : Int :=
  29 * 1336 - (val weightedBounds (n+1) : Int) - 974*((n : Int)+1) +
    44*(b - (18+8*(n : Int))) + wAllowance n g

theorem weighted_payment (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (small : supportSize G ≤ 43)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (hi : exc (J G) ≤ 88) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {r : V → Nat} (ret : ∀ x, Retains G x (r x)) :
    ∃ (n : Nat) (b : Int), 27+n ≤ supportSize G ∧ 18 + 8*(n : Int) ≤ b ∧
      b ≤ exc (J G) ∧ b ≤ debt G ∧
      87 * 1336 ≤ wScore G r (weightedLoss n b (debt G - b)) := by
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  obtain ⟨n,S,b,c,card,t,base,energyHi,lim,paid⟩ := weighted_suffix k cap small fl ex start
  rw [energy,WitnessCore.live_all] at energyHi
  change b ≤ exc (J G) at energyHi
  rw [WitnessCore.live_all] at t
  rw [count_all] at card
  rw [debt_root] at lim paid
  have term := weighted_terminal k cap nine ten card (by omega) c
  have zero := saving_zero stop ret
  unfold Trim.saving at zero
  have fullEq : residual G (fun _ => True) = 2 * twice (Trim.bare G) + twice (marked G) := by
    rw [residual,mass_univ,mass_univ]
  unfold potential at paid
  rw [fees_root,fullEq] at paid
  refine ⟨n,b,t,base,energyHi,lim,?_⟩
  unfold wScore weightedLoss
  omega

end Erdos151.Order67.Master
