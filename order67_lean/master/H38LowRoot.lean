import order67_lean.master.Range36
import order67_lean.master.H38LowMass

/-! With just 28 active vertices every witness uses all of them. -/
namespace Erdos151.Order67.Master.H38Low
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open Small35 (low debit lows Pure stay)
variable {G : Host} {x : V}

private theorem live (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 28)
    {P : Set67} (bad : ¬ Colourable (inherited G P)) (a : active G x) :
    WitnessCore.live G P x := by
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  refine ⟨Q,w,h,?_⟩
  apply Classical.byContradiction
  intro no
  have := count_lt (S := support Q) (T := active G)
    (fun _ t => WitnessCore.support_sub_active w t) a no
  change order Q < supportSize G at this
  have : 28 ≤ order Q := fl Q w
  omega

theorem admissible (f : Facts G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 38) (sz : supportSize G = 28)
    (hit : 2 ≤ low G x) :
    Colourable (inherited G (highExterior G x)) := by
  apply Classical.byContradiction
  intro no
  have miss : Selection.r G x = 0 :=
    count_empty fun _ a => (WitnessCore.live_subset
      (live fl sz no a.1)).2.2 a.2.1
  have := Across.inactive_count f.free f.cap
  have := Across.bare_inactive f.free f.cap x
  have q : into (Selection.bareNet G) (Selection.inactive G) x ≤ count (Selection.inactive G) :=
    count_mono fun _ u => u.1
  unfold low at hit
  omega

theorem root_le (f : Facts G) (l : Lower) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 38) (sz : supportSize G = 28)
    (p : Pure G) (hx : high G x) :
    Small35.floor 2 (degree G x) (low G x) + 2 * neighbours (Selection.bareNet G) (Small35.weight G) x ≤
      Selection.width G := by
  unfold Small35.weight
  rw [pure_neighbours (p x hx)]
  obtain ⟨r,L,_,_⟩ := completedLinks f.free
  have hl := high_link L x
  have width := high_width G x
  have z : degree (marked G) x = 0 := by have := p x hx; have := degree_split G x; omega
  simp [highLink,z] at hl
  have fees := Selection32.validReduced12 l.nine l.ten
  have size := high_exterior_size G x
  by_cases proper : Colourable (inherited G (highExterior G x))
  · have t := high_terminal (x := x) f.cap (fun _ h => h) proper (fees _)
    rw [show count (highExterior G x) = 66-degree G x-0 by omega] at t
    have val : minimum12 (degree G x) 0 ≤ residual G (highExterior G x) := by
      unfold minimum12
      omega
    unfold Small35.floor
    split <;> try split
    all_goals omega
  have miss : low G x < 2 := Nat.lt_of_not_ge fun q => proper (admissible f fl h sz q)
  obtain ⟨y,hy⟩ := Weighted27.Ramsey.member (P := active G)
    (show 0 < supportSize G by omega)
  have ly := live fl sz proper hy
  have after : Colourable (inherited G (erase (highExterior G x) y)) := by
    apply Classical.byContradiction
    intro no
    exact (WitnessCore.live_subset (live fl sz no hy)).2 rfl
  have t := high_terminal (x := x) f.cap (fun _ e => e.1) after (fees _)
  have := size_step (WitnessCore.live_subset ly)
  obtain ⟨pay,cost,rem⟩ := pay_step f.free ly
  rw [show count (erase (highExterior G x) y) = 66-degree G x-1 by omega] at t
  have val : minimum12 (degree G x) 1 ≤ residual G (highExterior G x) := by
    unfold minimum12
    omega
  rw [Small35.floor,if_pos miss]
  split <;> omega

end Erdos151.Order67.Master.H38Low
