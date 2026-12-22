import order67_lean.comparisonfloors.Bridge

/-! Transfer the small-excess gate to deletion states. Graph assumptions
are on the original host and individual witnesses alone. -/
namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Lower33
open scoped Classical

variable {G Q : Host} {P : Set67}

abbrev survivors (G : Host) (P : Set67) := WitnessCore.live G P
abbrev state (G : Host) (P : Set67) := inherited G (survivors G P)

theorem survives (w : Witness G Q) (s : WitnessCore.Supported Q P) : Sub Q (state G P) :=
  WitnessCore.sub_inherited_iff.mpr ⟨w.1,WitnessCore.supported_live w s⟩

/-- Minimality rules out a split into two nonempty components. -/
theorem connected (m : Minimal Q) (S : Set67)
    (left : ∃ x, support Q x ∧ S x) (right : ∃ x, support Q x ∧ ¬ S x) :
    ∃ x y, S x ∧ ¬ S y ∧ Q.adj x y := by
  apply Classical.byContradiction
  intro none
  have closed {x y} (a : S x) (e : Q.adj x y) : S y :=
    Classical.byContradiction fun h => none ⟨x,y,a,h,e⟩
  obtain ⟨u,⟨v,e⟩,hu⟩ := left
  obtain ⟨i,⟨j,f⟩,hi⟩ := right
  obtain ⟨c,g⟩ := m.2 (cut Q S) (cut_sub _ _) (fun h => hi (h f).2.1)
  obtain ⟨d,k⟩ := m.2 (cut Q (complement S)) (cut_sub _ _) (fun h => (h e).2.1 hu)
  apply m.1
  refine ⟨fun x y => if S x ∧ S y then c x y else d x y,?_,?_⟩
  · intro x y
    by_cases a : S x <;> by_cases b : S y <;> simp [a,b,g.1 x y,k.1 x y]
  · intro x y z a b r
    by_cases xS : S x
    · have yS := closed xS a
      have zS := closed yS b
      simp only [xS,yS,zS,and_self,if_true]
      exact g.2 x y z ⟨a,xS,yS⟩ ⟨b,yS,zS⟩ ⟨r,zS,xS⟩
    · have zS : ¬ S z := fun h => xS (closed h r)
      have yS : ¬ S y := fun h => zS (closed h b)
      simp only [xS,yS,zS,and_self,if_false]
      exact k.2 x y z ⟨a,xS,yS⟩ ⟨b,yS,zS⟩ ⟨r,zS,xS⟩

theorem stateWeight (k : K4Free G) (w : Witness G Q) (s : WitnessCore.Supported Q P) (v : V) :
    0 ≤ weight (state G P) v - weight Q v := by
  have le := degree_mono (survives w s) v
  by_cases a : support (state G P) v
  · obtain ⟨R,t,b,h⟩ : survivors G P v := by obtain ⟨_,e⟩ := a; exact e.2.1
    have d := Nat.le_trans (minimum k t v h) (degree_mono (survives t b) v)
    by_cases u : support Q v
    · simp [weight,keep,a,u]; omega
    · simp [weight,keep,a,u,isolated u]; omega
  · have t : ¬ support Q v := fun ⟨_,e⟩ => a ⟨_,survives w s e⟩
    simp [weight,keep,a,t,isolated t,isolated a]

/-- Equality of excess forces spanning here. One crossing edge is enough. -/
theorem span_eq (k : K4Free G) (floor27 : WitnessCore.OrderFloor G 27)
    (w : Witness G Q) (s : WitnessCore.Supported Q P)
    (small : count (survivors G P) ≤ 36) (eq : exc (state G P) = exc Q) :
    count (survivors G P) = order Q := by
  have sub := WitnessCore.supported_live w s
  refine Nat.le_antisymm (count_mono ?_) (count_mono sub)
  intro x h
  apply Classical.byContradiction
  intro no
  obtain ⟨R,t,b,hx⟩ := h
  have common : ∃ y, support R y ∧ support Q y := by
    apply Classical.byContradiction
    intro dis
    have sum : order R + order Q ≤ count (survivors G P) :=
      count_disjoint_le (WitnessCore.supported_live t b) sub (fun y c d => dis ⟨y,c,d⟩)
    have l : 27 ≤ order R := floor27 R t
    have r : 27 ≤ order Q := floor27 Q w
    omega
  obtain ⟨u,v,a,d,e⟩ := connected t.2 (support Q) common ⟨x,hx,no⟩
  have new := survives t b e
  have fresh : ¬ Q.adj u v := fun f => d ⟨u,Q.symm f⟩
  have lt : degree Q u < degree (state G P) u :=
    count_lt (fun _ f => survives w s f) new fresh
  have z := Weighted27.Ramsey.pointwise_zero (stateWeight k w s)
    (by rw [total_sub,sum_weight,sum_weight]; exact Int.sub_eq_zero.mpr eq) u
  have y : support (state G P) u := ⟨v,new⟩
  simp [weight,keep,y,a] at z
  omega

def WitnessDensity (G : Host) :=
  ∀ R, Witness G R → (order R : Int) < 2 * exc R

/-- Only a size bound on the union is required from the deletion history. -/
theorem liveGate (k : K4Free G) (floor27 : WitnessCore.OrderFloor G 27)
    (rank : RankBound G) (density : WitnessDensity G)
    (bad : ¬ Colourable (inherited G P)) (small : count (survivors G P) ≤ 36) :
    27 ≤ count (survivors G P) ∧ 18 ≤ exc (state G P) ∧
      (count (survivors G P) : Int) < 2 * exc (state G P) := by
  obtain ⟨R,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have low : 27 ≤ order R := floor27 R w
  have up : order R ≤ count (survivors G P) := count_mono (WitnessCore.supported_live w s)
  have den := density R w
  have even : exc R = 2 * edges R - 8 * (order R : Int) := by unfold exc; rw [twice_edges]
  have lo : 18 ≤ exc R := by
    apply Classical.byContradiction
    intro no
    have := rank R w (by omega) (by omega) (by omega)
    omega
  have le : exc R ≤ exc (state G P) := by
    unfold exc
    rw [← sum_weight, ← sum_weight]
    exact total_le (fun v => Int.le_of_sub_nonneg (stateWeight k w s v))
  refine ⟨by omega,by omega,?_⟩
  by_cases h : exc (state G P) = exc R
  · rw [span_eq k floor27 w s small h,h]
    exact den
  · omega

end Erdos151.Order67.ComparisonFloors
