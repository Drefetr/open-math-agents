import order67_lean.master.SlopeBill35
import order67_lean.master.RootZero35

/-! Deleting live vertices after removing a high root terminates as soon
as the surviving active set is too small for any witness. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {hit miss : Nat}

private theorem finish {P : Set67} (f : Facts G)
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss)
    (bad : ¬ Colourable (inherited G P)) :
    ∃ (z : Nat) (S : Set67), Colourable (inherited G S) ∧ (∀ v, S v → P v) ∧
      count S + z = count P ∧ z + supportSize G ≤ count (live G P) + miss ∧
      residual G S + 16*(z : Int) ≤ residual G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have lo : order Q ≤ count (live G P) := count_mono (WitnessCore.supported_live w s)
  have := span Q w
  obtain ⟨v,t⟩ := WitnessCore.support_nonempty w.2
  have hv := WitnessCore.supported_live w s v t
  obtain ⟨pay,credit,eq⟩ := pay_step f.free hv
  have step := size_step (WitnessCore.live_subset hv)
  by_cases done : Colourable (inherited G (erase P v))
  · exact ⟨1,_,done,fun _ h => h.1,step,by omega,by omega⟩
  have dec := shrink hv
  obtain ⟨z,S,good,sub,card,len,paid⟩ := finish f span done
  exact ⟨z+1,S,good,fun i hi => (sub i hi).1,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hv

private theorem mono {d j : Nat} (mid : 6 ≤ d) (top : d ≤ 13) (sm : j ≤ miss) (lim : miss ≤ 6) :
    minimum12 d miss ≤ minimum12 d j := by
  have scan : (List.range 8).all (fun i => (List.range 7).all fun m =>
    (List.range (m+1)).all fun b => decide (minimum12 (i+6) m ≤ minimum12 (i+6) b)) = true :=
    by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp scan (d-6) (List.mem_range.mpr (by omega))) miss
      (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
  rwa [Nat.sub_add_cancel mid] at t

theorem rootAt (l : Lower) (f : Facts G) (p : Exterior G)
    (can : ∀ x, high G x → hit ≤ Selection.r G x → Colourable (inherited G (highExterior G x)))
    (span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + miss)
    (lim : miss ≤ 6) : Sloped.RootAt G hit miss := by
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
  obtain ⟨j,S,done,sub,size,len,paid⟩ := finish f span good
  have bound : count (live G (highExterior G x)) ≤ supportSize G := by
    exact count_mono fun _ ⟨_,w,_,s⟩ => WitnessCore.support_sub_active w s
  have term := high_terminal f.cap sub done (fees _)
  rw [show count S = 66 - degree G x - j by omega] at term
  have comp := mono mid (degree_le f.free f.cap x) (show j ≤ miss by omega) lim
  unfold minimum12 at comp
  unfold Sloped.feeAt
  dsimp only
  rw [if_neg (fun h => good (can x hx h))]
  omega

end Erdos151.Order67.Master.Spend35
