import order67_lean.master.SlopeBill36
import order67_lean.master.Common36

/-! Deleting live vertices after removing a high root terminates as soon
as the surviving active set is too small for any witness. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {hit miss : Nat}

private theorem finish {P : Set67} (f : Facts G)
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → P v) ∧
      count S + z = count P ∧ z + supportSize G ≤ count (live G P) + miss ∧
      residual G S + 18*(z : Int) ≤ residual G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have lo : order Q ≤ count (live G P) := count_mono (WitnessCore.supported_live w s)
  have := span Q w
  obtain ⟨v,hv,nine⟩ : ∃ v, live G P v ∧ 9 ≤ into (marked G) (live G P) v := by
    apply Classical.byContradiction
    intro no
    have pos := Int.le_trans (f.individual Q w) (energy_contains f.free w s)
    have nonpos : energy G P ≤ 0 := by
      rw [energy_live f.free,← show Exterior41.total (fun _ => 0) = 0 from by decide +kernel]
      apply Exterior41.total_le
      intro v
      by_cases h : live G P v
      · have small : ¬ 9 ≤ into (marked G) (live G P) v := fun t => no ⟨v,h,t⟩
        rw [keep,if_pos h]
        omega
      rw [keep,if_neg h]
    omega
  obtain ⟨pay,credit,eq⟩ := pay_step f.free hv
  have charge : 18 ≤ payAt G P v := by unfold payAt; omega
  have step := size_step (WitnessCore.live_subset hv)
  by_cases done : Colourable (inherited G (erase P v))
  · exact ⟨1,_,done,fun _ h => h.1,step,by omega,by omega⟩
  have dec := shrink hv
  obtain ⟨z,S,good,sub,card,len,paid⟩ := finish f span done
  exact ⟨z+1,S,good,fun i hi => (sub i hi).1,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hv

private def minimum (d j : Nat) : Int :=
  4*(ComparisonFloors.val Selection32.reduced12 (66-d-j) : Int) + 18*(j:Int)

private theorem mono {d j : Nat} (mid : 6 ≤ d) (top : d ≤ 13) (sm : j ≤ miss) (lim : miss ≤ 6) :
    minimum d miss ≤ minimum d j := by
  have scan : (List.range 8).all (fun i => (List.range 7).all fun m =>
    (List.range (m+1)).all fun b => decide (minimum (i+6) m ≤ minimum (i+6) b)) = true :=
    by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp scan (d-6) (List.mem_range.mpr (by omega))) miss
      (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
  rwa [Nat.sub_add_cancel mid] at t

theorem rootAt (l : Lower) (f : Facts G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)))
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + min miss 4)
    (fl : WitnessCore.OrderFloor G 28)
    (special : miss = 5 → exc (J G) ≤ 44) : Sloped.RootAt G hit miss := by
  intro x hx
  have off : ¬ active G x := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hx
  have pure := p.pure x off
  have sz := high_exterior_size G x
  have mid : 6 ≤ degree G x := by rw [pure]; exact hx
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
  by_cases bonus : miss = 5 ∧ Selection.r G x = 2
  · obtain ⟨v,hv,c⟩ := common_hit f p fl (special bonus.1) (show 2 ≤ Selection.r G x by omega) good
    obtain ⟨pay,credit,eq⟩ := pay_step f.free hv
    have step := size_step (WitnessCore.live_subset hv)
    have term := high_terminal (x := x) f.cap (fun _ a => a.1) c (fees _)
    rw [show count (erase (highExterior G x) v) = 66 - degree G x - 1 by omega] at term
    unfold Sloped.feeAt
    simp only [if_pos bonus,if_neg (show ¬ hit ≤ Selection.r G x from fun h => good (can x hx h))]
    omega
  obtain ⟨j,S,done,sub,size,len,paid⟩ := finish f span good
  have bound : count (live G (highExterior G x)) + Selection.r G x ≤ supportSize G := by
    refine count_disjoint_le (fun _ ⟨_,w,_,s⟩ => WitnessCore.support_sub_active w s)
      (fun _ h => h.1) ?_
    intro v livev b
    exact (WitnessCore.live_subset livev).2.2 b.2.1
  have term := high_terminal f.cap sub done (fees _)
  rw [show count S = 66 - degree G x - j by omega] at term
  have comp := mono mid (degree_le f.free f.cap x) (show j ≤ min miss 4 - Selection.r G x by omega) (by omega)
  unfold minimum at comp
  unfold Sloped.feeAt
  dsimp only
  rw [if_neg (fun h => good (can x hx h)),if_neg bonus,if_neg bonus]
  omega

end Erdos151.Order67.Master.Spend36
