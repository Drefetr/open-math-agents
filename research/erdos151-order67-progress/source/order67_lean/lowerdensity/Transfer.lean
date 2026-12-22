import order67_lean.lowerdensity.Cut

/-! Crossing transfer for the original active support and arbitrary inherited
restrictions. Q and R are individual witnesses. The induced graph may have
additional edges even inside the support of Q. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Lower33
open scoped Classical

variable {G Q R : Host} {S Y : Set67}

def Individual14 (G : Host) : Prop := ∀ Q, Witness G Q → 14 ≤ exc Q
def Strict (G : Host) : Prop := ∀ Q, Witness G Q → (order Q : Int) < 2 * exc Q

/-- Count each crossing edge on the Q side only. On the other side
the degree floor pays for the additional supported vertices. -/
theorem crossingCharge {H : Host} (floor : MinEight H) (q : Sub Q H) (r : Sub R H) :
    mass R (support Q) (complement (support Q)) ≤ exc H - exc Q := by
  unfold exc
  rw [← sum_weight,← sum_weight,← total_sub]
  apply Exterior41.total_le
  intro v
  by_cases h : support Q v
  · have s : support H v := by obtain ⟨u,e⟩ := h; exact ⟨u,q e⟩
    have capacity : degree Q v + into R (complement (support Q)) v ≤ degree H v :=
      count_disjoint_le (fun _ e => q e) (fun _ e => r e.2)
        (fun y e f => f.1 ⟨v,Q.symm e⟩)
    simp [weight,keep,h,s]
    omega
  · by_cases s : support H v
    · have := floor v s
      simp [weight,keep,h,s,isolated h]
      omega
    · simp [weight,keep,h,s,isolated h,isolated s]

/-- The union-size hypothesis forces a common vertex. The cut applies
to R even when some vertices of Q do not belong to R. -/
theorem crossingGain (k : K4Free G) (wr : Witness G R)
    (q : Sub Q (inherited G S)) (r : Sub R (inherited G S))
    (floor : ∀ v, S v → 8 ≤ degree (inherited G S) v)
    (room : count S < order Q + order R)
    (off : ∃ x, support R x ∧ ¬ support Q x) :
    exc Q + 8 ≤ exc (inherited G S) := by
  have meet : ∃ v, support R v ∧ support Q v := by
    apply Classical.byContradiction
    intro disjoint
    apply Nat.not_le_of_gt room
    exact count_disjoint_le (WitnessCore.sub_inherited_iff.mp q).2
      (WitnessCore.sub_inherited_iff.mp r).2 (fun v h i => disjoint ⟨v,i,h⟩)
  have bound := cutEight k wr (support Q) meet off
  have charge := crossingCharge (fun v ⟨_,e⟩ => floor v e.2.1) q r
  omega

theorem omittedGain (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (small : supportSize G ≤ 37) (w : Witness G Q)
    (omits : ∃ x, active G x ∧ ¬ support Q x) : exc Q + 8 ≤ exc (J G) := by
  obtain ⟨x,h,om⟩ := omits
  obtain ⟨R,wr,xr⟩ := WitnessCore.active_iff.mp h
  have nq : 27 ≤ order Q := fl Q w
  have nr : 27 ≤ order R := fl R wr
  exact crossingGain k wr (inside w) (inside wr) (minJ k)
    (show supportSize G < order Q + order R by omega) ⟨x,xr,om⟩

theorem support_eq (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (small : supportSize G ≤ 37) (low : Individual14 G) (e : exc (J G) ≤ 20)
    (w : Witness G Q) : support Q = active G := by
  funext x
  apply propext
  refine ⟨fun h => WitnessCore.support_sub_active w h,fun h => ?_⟩
  apply Classical.byContradiction
  intro miss
  have := omittedGain k fl small w ⟨x,h,miss⟩
  have := low Q w
  omega

theorem span (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (small : supportSize G ≤ 37) (low : Individual14 G) (e : exc (J G) ≤ 20) :
    ∀ Q, Witness G Q → order Q = supportSize G :=
  fun _ w => congrArg count (support_eq k fl small low e w)

theorem deleteActive (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (small : supportSize G ≤ 37) (low : Individual14 G) (e : exc (J G) ≤ 20)
    (x : V) (h : active G x) : Colourable (inherited G (fun y => y ≠ x)) := by
  apply (WitnessCore.colourable_compl_iff_hit (D := fun y => y = x)).mpr
  intro Q w
  exact ⟨x,show support Q x by rw [support_eq k fl small low e w]; exact h,rfl⟩

theorem transfer (k : K4Free G) (bad : ¬ Colourable (marked G))
    (fl : WitnessCore.OrderFloor G 27) (small : supportSize G ≤ 37)
    (den : Strict G) : (supportSize G : Int) < 2 * exc (J G) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have := den Q w
  by_cases miss : ∃ x, active G x ∧ ¬ support Q x
  · have lo : 27 ≤ order Q := fl Q w
    have := omittedGain k fl small w miss
    omega
  · have le : supportSize G ≤ order Q := count_mono fun x h =>
      Classical.byContradiction fun n => miss ⟨x,h,n⟩
    have := exc_le k w
    omega

/-! Deletions keep the labels of G throughout. The order and density
premises below are imposed on the original witnesses, never on a new
host obtained by marking a restriction. -/

def liveJ (G : Host) (Y : Set67) := inherited G (WitnessCore.live G Y)

theorem liveInside (w : Witness G Q) (s : WitnessCore.Supported Q Y) : Sub Q (liveJ G Y) :=
  WitnessCore.sub_inherited_iff.mpr ⟨w.1,WitnessCore.supported_live w s⟩

theorem liveOrder (k : K4Free G) (Y : Set67) :
    order (liveJ G Y) = count (WitnessCore.live G Y) := by
  apply congrArg count
  funext v
  apply propext
  refine ⟨fun ⟨_,e⟩ => e.2.1,fun h => WitnessCore.support_iff_degree_pos.mpr ?_⟩
  exact Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k h)

theorem liveGain (k : K4Free G) (fl : WitnessCore.OrderFloor G 24)
    (small : count (WitnessCore.live G Y) ≤ 37)
    (w : Witness G Q) (s : WitnessCore.Supported Q Y)
    (omits : ∃ x, WitnessCore.live G Y x ∧ ¬ support Q x) :
    exc Q + 8 ≤ exc (liveJ G Y) := by
  obtain ⟨x,⟨R,wr,sr,xr⟩,om⟩ := omits
  have nq : 24 ≤ order Q := fl Q w
  have nr : 24 ≤ order R := fl R wr
  exact crossingGain k wr (liveInside w s) (liveInside wr sr)
    (fun _ hv => WitnessCore.live_degree k hv) (by omega) ⟨x,xr,om⟩

theorem liveSpan (k : K4Free G) (fl : WitnessCore.OrderFloor G 24)
    (small : count (WitnessCore.live G Y) ≤ 37)
    (low : Individual14 G) (e : exc (liveJ G Y) ≤ 20)
    (w : Witness G Q) (s : WitnessCore.Supported Q Y) :
    support Q = WitnessCore.live G Y := by
  funext x
  apply propext
  refine ⟨WitnessCore.supported_live w s x,fun h => ?_⟩
  apply Classical.byContradiction
  intro miss
  have := liveGain k fl small w s ⟨x,h,miss⟩
  have := low Q w
  omega

theorem deleteLive (k : K4Free G) (fl : WitnessCore.OrderFloor G 24)
    (small : count (WitnessCore.live G Y) ≤ 37)
    (low : Individual14 G) (e : exc (liveJ G Y) ≤ 20)
    (x : V) (h : WitnessCore.live G Y x) :
    Colourable (inherited G (fun v => Y v ∧ v ≠ x)) := by
  apply (WitnessCore.terminal_iff_hit (D := fun y => y = x)).mpr
  intro Q w s
  exact ⟨x,show support Q x by rw [liveSpan k fl small low e w s]; exact h,rfl⟩

/-- The two alternatives also transfer the weak numerical inequality
to every nonterminal child with at most 37 live vertices. -/
theorem liveAlternatives (k : K4Free G) (fl : WitnessCore.OrderFloor G 24)
    (small : count (WitnessCore.live G Y) ≤ 37)
    (w : Witness G Q) (s : WitnessCore.Supported Q Y) :
    (count (WitnessCore.live G Y) ≤ order Q ∧ exc Q ≤ exc (liveJ G Y)) ∨
    (24 ≤ order Q ∧ exc Q + 8 ≤ exc (liveJ G Y)) := by
  by_cases h : ∃ x, WitnessCore.live G Y x ∧ ¬ support Q x
  · exact .inr ⟨fl Q w,liveGain k fl small w s h⟩
  have le : count (WitnessCore.live G Y) ≤ order Q := count_mono fun x hx =>
    Classical.byContradiction fun n => h ⟨x,hx,n⟩
  have edge := twice_mono (liveInside w s)
  left
  refine ⟨le,?_⟩
  unfold exc
  rw [liveOrder k]
  omega

theorem liveTransfer (k : K4Free G) (bad : ¬ Colourable (inherited G Y))
    (fl : WitnessCore.OrderFloor G 24) (small : count (WitnessCore.live G Y) ≤ 37)
    (den : Strict G) : (count (WitnessCore.live G Y) : Int) < 2 * exc (liveJ G Y) := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have := den Q w
  rcases liveAlternatives k fl small w s with ⟨u,v⟩|⟨u,v⟩ <;> omega

theorem liveWeak (k : K4Free G) (bad : ¬ Colourable (inherited G Y))
    (fl : WitnessCore.OrderFloor G 24) (small : count (WitnessCore.live G Y) ≤ 37)
    (den : ∀ Q, Witness G Q → 760 * (order Q : Int) ≤ 1524 * exc Q) :
    760 * (count (WitnessCore.live G Y) : Int) ≤ 1524 * exc (liveJ G Y) := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have := den Q w
  rcases liveAlternatives k fl small w s with ⟨u,v⟩|⟨u,v⟩ <;> omega

end Erdos151.Order67.LowerDensity
