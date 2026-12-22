import order67_lean.master.WeightedBase

/-! With at most 28 active vertices the witness floor allows at most two
deletions. The debt bound gives a payment of at least 24 at both steps. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host}

private theorem pay24 (k : K4Free G) (cap : Cap G)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {P : Set67} (bad : ¬ Colourable (inherited G P)) (debtHi : liveDebt G P ≤ 57) :
    ∃ x, live G P x ∧ residual G (erase P x) + 24 ≤ residual G P ∧
      liveDebt G (erase P x) ≤ liveDebt G P + 5 := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz : 27 ≤ (count (live G P) : Int) :=
    Int.ofNat_le.mpr (Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s)))
  have lo := Int.le_trans (ex Q w) (energy_contains k w s)
  obtain ⟨x,hx,q,l,t,avg⟩ := choose_live k cap bad
  have bound := Int.mul_le_mul_of_nonneg_right sz l
  have one : slackAt G P x ≤ 1 := by omega
  have pay : payAt G P x = 36 - 4 * slackAt G P x - 2 * extra G P x := by
    unfold payAt slackAt extra
    omega
  obtain ⟨_,credit,paid⟩ := pay_step k hx
  refine ⟨x,hx,by omega,?_⟩
  have := debt_step k cap hx
  unfold slackAt at l
  omega

theorem short29 (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (t : supportSize G ≤ 28) (d : debt G ≤ 52) :
    ∃ (j : Nat) (S : Set67), Colourable (inherited G S) ∧ count S + j = 67 ∧
      1 ≤ j ∧ j ≤ 2 ∧ residual G S + 36 * (j : Int) - 24 ≤ residual G (fun _ => True) := by
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  rw [← debt_root] at d
  obtain ⟨x,hx,px,dx⟩ := pay24 k cap fl ex start (by omega)
  have nx := size_step (WitnessCore.live_subset hx)
  rw [count_all] at nx
  by_cases done : Colourable (inherited G (erase (fun _ => True) x))
  · exact ⟨1,_,done,nx,by decide,by decide,by omega⟩
  obtain ⟨y,hy,py,_⟩ := pay24 k cap fl ex done (by omega)
  have ny := size_step (WitnessCore.live_subset hy)
  refine ⟨2,erase (erase (fun _ => True) x) y,?_,by omega,by decide,by decide,by omega⟩
  apply Classical.byContradiction
  intro more
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp more
  have lo := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have sx := shrink hx
  rw [WitnessCore.live_all] at sx
  have := shrink hy
  unfold supportSize at t
  omega

end Erdos151.Order67.Master
