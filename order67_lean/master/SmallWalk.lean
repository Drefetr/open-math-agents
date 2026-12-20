import order67_lean.master.SmallBase
import order67_lean.master.Ratio

/-! Weighted payments for the two exceptional low-debt cases at 29 highs.
Use the same vertex for the payment, debt and energy estimates. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host}

private theorem small_step (k : K4Free G) (cap : Cap G)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    {P : Set67} (bad : ¬ Colourable (inherited G P)) (lim : liveDebt G P ≤ 39) :
    ∃ x, live G P x ∧ liveDebt G (erase P x) ≤ liveDebt G P + 5 ∧
      smallPotential G (erase P x) + 1600 ≤ smallPotential G P ∧
      (liveDebt G P ≤ 35 → smallPotential G (erase P x) + 1704 ≤ smallPotential G P) := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz := Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have lo := Int.le_trans (ex Q w) (energy_contains k w s)
  obtain ⟨x,hx,avg⟩ := ordinary_choice k cap bad sz
  obtain ⟨q,l,_⟩ := slack_bounds k cap hx
  have drop : smallPotential G (erase P x) + 1792 -
      192 * slackAt G P x - 88 * extra G P x ≤ smallPotential G P := by
    obtain ⟨_,credit,paid⟩ := pay_step k hx
    have fee := fee_step29 k cap hx
    unfold payAt at paid
    unfold smallPotential slackAt extra
    omega
  refine ⟨x,hx,?_,by omega,fun h => by omega⟩
  have := debt_step k cap hx
  unfold slackAt at l
  omega

theorem small_walk (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (t : supportSize G ≤ 38) (e : exc (J G) = 18 ∨ exc (J G) = 28) (d : debt G ≤ 34) :
    ∃ (j : Nat) (S : Set67), Colourable (inherited G S) ∧ count S + j = 67 ∧
      1 ≤ j ∧ j ≤ 2 ∧ (exc (J G) = 18 → j = 1) ∧
      smallPotential G S + 1704 + (if j = 1 then 0 else if debt G ≤ 28 then 1704 else 1600) ≤
        smallPotential G (fun _ => True) := by
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ m => ⟨m,trivial,trivial⟩))
  have step {P : Set67} {x : V} (hx : live G P x)
      (more : ¬ Colourable (inherited G (erase P x))) :
      18 ≤ energy G (erase P x) ∧ energy G (erase P x) + 8 ≤ energy G P := by
    obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp more
    refine ⟨Int.le_trans (ex Q w) (energy_contains k w s),?_⟩
    have := energy_pay k fl (by omega) hx more
    have q := (slack_bounds k cap hx).1
    unfold extra at q
    omega
  have root := debt_root G
  obtain ⟨x,hx,dx,_,first⟩ := small_step k cap fl ex start (by omega)
  have px := first (by omega)
  have nx := size_step (WitnessCore.live_subset hx)
  rw [count_all] at nx
  by_cases done : Colourable (inherited G (erase (fun _ => True) x))
  · exact ⟨1,_,done,nx,by decide,by decide,fun _ => rfl,by simpa using px⟩
  have initial : energy G (fun _ => True) = exc (J G) := by
    rw [energy,WitnessCore.live_all]
    rfl
  obtain ⟨lo,hi⟩ := step hx done
  obtain ⟨y,hy,_,py,second⟩ := small_step k cap fl ex done (by omega)
  have ny := size_step (WitnessCore.live_subset hy)
  refine ⟨2,erase (erase (fun _ => True) x) y,?_,by omega,by decide,by decide,
    by omega,?_⟩
  · apply Classical.byContradiction
    intro more
    obtain ⟨_,_⟩ := step hy more
    omega
  rw [if_neg (by decide : (2 : Nat) ≠ 1)]
  split
  · have := second (by omega)
    omega
  omega

end Erdos151.Order67.Master
