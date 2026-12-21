import order67_lean.master.Wide37Geometry

/-! With two inactive lows, a root which has two low bare
neighbours and whose exterior still contains a witness meets both
inactive lows by bare edges. Either one has at most five such edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem fewWeak37 (f : Facts G) (a : Local) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 28) (hi : Reduction.highCount G = 37)
    (top : exc (J G) ≤ 28) :
    count (fun x => 2 ≤ Small35.low G x ∧ ¬ Colourable (inherited G (highExterior G x))) ≤ 5 := by
  have cnt : count (Selection.inactive G) = 2 := by
    have := Across.inactive_count f.free f.cap
    omega
  have ex : ∃ i, Selection.inactive G i := by
    apply Classical.byContradiction
    intro no
    have z : count (Selection.inactive G) = 0 := count_empty fun v h => no ⟨v,h⟩
    omega
  obtain ⟨i,off⟩ := ex
  have cap : Reduction.bareDegree G i ≤ 5 := Nat.le_of_not_gt off.2
  refine Nat.le_trans (count_mono ?_) cap
  intro x root
  obtain ⟨hit,bad⟩ := root
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have miss : Selection.r G x = 0 := by
    apply count_empty
    intro j u
    have out : ¬ support Q j := fun t => (h j t).2.2 u.2.1
    have lt : order Q < supportSize G :=
      count_lt (fun _ t => WitnessCore.support_sub_active w t) u.1 out
    exact Nat.ne_of_lt lt (Wide37.spans a f fl (by omega) top w)
  apply (Selection.bareNet G).symm
  apply Classical.byContradiction
  intro no
  have lt : into (Selection.bareNet G) (Selection.inactive G) x < count (Selection.inactive G) :=
    count_lt (fun _ u => u.1) off (fun u => no u.2)
  have := Across.bare_inactive f.free f.cap x
  unfold Small35.low at hit
  omega

end Erdos151.Order67.Master
