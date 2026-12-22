import order67_lean.master.Range36
import order67_lean.master.H37LowMass

/-! A proper witness omits at least one active vertex, losing eight
units of excess. At excess at most 28 the order-28 floor rules this out. -/
namespace Erdos151.Order67.Master.H37Low
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open Small35 (low debit lows Pure stay)
variable {G : Host} {x : V}

private theorem spans (f : Facts G) (A : Local) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 29) (ex : exc (J G) ≤ 28) {Q : Host} (w : Witness G Q) :
    order Q = supportSize G := by
  have sub := inside w
  have omitted := PathRank.omitted_size sub
  rw [orderJ f.free] at omitted
  have incl : Sub Q (cut (J G) (support Q)) :=
    fun i j a => ⟨sub a,⟨j,a⟩,⟨i,Q.symm a⟩⟩
  have eq : order (cut (J G) (support Q)) = order Q := by
    unfold order
    rw [PathRank.induced_support sub]
  have le : exc Q ≤ exc (J G) - PathRank.loss (J G) Q := by
    rw [PathRank.loss_exact sub]
    unfold exc
    rw [eq]
    have := twice_mono incl
    omega
  have lo : 28 ≤ order Q := fl Q w
  have free : K4Free (J G) := f.free.mono ((cut_sub ..).trans (marked_sub G))
  have eight : MinEight (J G) := fun _ ⟨_,e⟩ => minJ f.free _ e.2.1
  have lim := high_loss free eight (high_diamond f.free A.paths) (H := Q) (by omega) (Nat.le_refl _)
  have := individual22 A f w lo (by omega)
  unfold highDrop at lim
  repeat' split at lim
  all_goals omega

private theorem live (f : Facts G) (A : Local) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 29) (ex : exc (J G) ≤ 28)
    {P : Set67} (bad : ¬ Colourable (inherited G P)) (a : active G x) :
    WitnessCore.live G P x := by
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  refine ⟨Q,w,h,?_⟩
  apply Classical.byContradiction
  intro no
  have := count_lt (S := support Q) (T := active G)
    (fun _ t => WitnessCore.support_sub_active w t) a no
  exact Nat.ne_of_lt this (spans f A fl sz ex w)

theorem admissible (f : Facts G) (A : Local) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 37) (sz : supportSize G = 29)
    (ex : exc (J G) ≤ 28) (hit : 2 ≤ low G x) :
    Colourable (inherited G (highExterior G x)) := by
  apply Classical.byContradiction
  intro no
  have miss : Selection.r G x = 0 :=
    count_empty fun _ a => (WitnessCore.live_subset
      (live f A fl sz ex no a.1)).2.2 a.2.1
  have := Across.inactive_count f.free f.cap
  have := Across.bare_inactive f.free f.cap x
  have q : into (Selection.bareNet G) (Selection.inactive G) x ≤ count (Selection.inactive G) :=
    count_mono fun _ u => u.1
  unfold low at hit
  omega

theorem root_le (f : Facts G) (l : Lower) (A : Local) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 37) (sz : supportSize G = 29)
    (ex : exc (J G) ≤ 28) (p : Pure G) (hx : high G x) :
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
  have miss : low G x < 2 := Nat.lt_of_not_ge fun q => proper (admissible f A fl h sz ex q)
  obtain ⟨y,hy⟩ := Weighted27.Ramsey.member (P := active G)
    (show 0 < supportSize G by omega)
  have ly := live f A fl sz ex proper hy
  have after : Colourable (inherited G (erase (highExterior G x) y)) := by
    apply Classical.byContradiction
    intro no
    exact (WitnessCore.live_subset (live f A fl sz ex no hy)).2 rfl
  have t := high_terminal (x := x) f.cap (fun _ e => e.1) after (fees _)
  have := size_step (WitnessCore.live_subset ly)
  obtain ⟨pay,cost,rem⟩ := pay_step f.free ly
  rw [show count (erase (highExterior G x) y) = 66-degree G x-1 by omega] at t
  have val : minimum12 (degree G x) 1 ≤ residual G (highExterior G x) := by
    unfold minimum12
    omega
  rw [Small35.floor,if_pos miss]
  split <;> omega

end Erdos151.Order67.Master.H37Low
