import order67_lean.master.Common35
import order67_lean.master.AdaptiveBill35

/-! The three-hit threshold saves all but one further deletion. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
variable {G : Host} {hit : Nat}

theorem adaptive_root (l : Lower) (f : Facts G) (p : Exterior G)
    (fl : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 52)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x))) :
    Adaptive.RootAt G hit 5 := by
  have span (Q : Host) (w : Witness G Q) : supportSize G + 1 ≤ order Q + 5 := by
    have : 28 ≤ order Q := fl Q w
    rw [p.size]
    omega
  intro x hx
  unfold Adaptive.feeAt
  by_cases big : 3 ≤ Selection.r G x
  swap
  · rw [if_neg big]
    exact rootAt l f p can span (by decide) x hx
  rw [if_pos big]
  have off : ¬ active G x := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hx
  have pure := p.pure x off
  have sz := high_exterior_size G x
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have mass := high_width G x
  have link := high_link L x
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  simp [highLink,z] at link
  rw [pure_neighbours pure]
  have fees := Selection32.validReduced12 l.nine l.ten
  by_cases good : Colourable (inherited G (highExterior G x))
  · have term := high_terminal (x := x) f.cap (fun _ a => a) good (fees _)
    rw [show count (highExterior G x) = 66 - degree G x by omega] at term
    unfold Sloped.feeAt
    dsimp only
    split <;> omega
  obtain ⟨v,hv,c⟩ := common_hit f p fl hi big good
  obtain ⟨pay,credit,eq⟩ := pay_step f.free hv
  have step := size_step (WitnessCore.live_subset hv)
  have term := high_terminal (x := x) f.cap (fun _ a => a.1) c (fees _)
  rw [show count (erase (highExterior G x) v) = 66 - degree G x - 1 by omega] at term
  unfold Sloped.feeAt
  dsimp only
  rw [if_neg (fun h => good (can x hx h))]
  omega

end Erdos151.Order67.Master.Spend35
