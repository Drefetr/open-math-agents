import order67_lean.livedeletion.LiveDeletion
import order67_lean.lowerdensity.Density

/-! An eight-unit decrease at every live deletion, for every high count.
A witness meeting the remaining live set pays by its cut. A witness lost
entirely pays by its own excess. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
variable {G Q R : Host} {P S : Set67}

/-- The small-order strict inequality excludes the even excess six at
order twelve. The weak price suffices beyond the strict table. -/
theorem witness_eight (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    (w : Witness G Q) : 8 ≤ exc Q := by
  by_cases small : order Q ≤ 37
  · have := twelve_of_witness k w
    have := LowerDensity.individual k cap w (tests Q w) small
    have := LowerDensity.even_exc Q
    omega
  have := LowerDensity.weakPrice k cap w (tests Q w)
  omega

/-- The excess of a discarded subgraph is covered by the weights of
the discarded vertices. Isolated vertices carry weight zero. -/
theorem lost_subgraph (eight : MinEight R) (sub : Sub Q R)
    (off : ∀ v, support Q v → ¬ S v) : exc Q ≤ lost R S := by
  unfold exc
  rw [← sum_weight]
  apply Exterior41.total_le
  intro v
  by_cases h : support Q v
  · have t : support R v := by obtain ⟨y,e⟩ := h; exact ⟨y,sub e⟩
    have := degree_mono sub v
    simp only [weight,keep,if_pos h,if_pos t,if_pos (off v h)]
    omega
  by_cases t : support R v
  · have := eight v t
    by_cases s : S v <;> simp [keep,weight,h,t,s,isolated h] <;> omega
  simp [keep,weight,h,t,isolated h,isolated t]

theorem energy_contains (k : K4Free G) (w : Witness G Q) (s : WitnessCore.Supported Q P) :
    exc Q ≤ energy G P := by
  have edge : Sub Q (inherited G (WitnessCore.live G P)) :=
    WitnessCore.sub_inherited_iff.mpr ⟨w.1,WitnessCore.supported_live w s⟩
  have bill := lost_subgraph (S := fun _ => False)
    (fun _ h => WitnessCore.live_degree k (by obtain ⟨_,e⟩ := h; exact e.2.1))
    edge (fun _ _ => id)
  simpa [energy,lost,keep,sum_weight,exc] using bill

theorem energy_min (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    (bad : ¬ Colourable (inherited G P)) : 8 ≤ energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  exact Int.le_trans (witness_eight k cap tests w) (energy_contains k w s)

/-- This works even at the final deletion, where the successor can
already be colourable. -/
theorem energy_erase (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    {x : V} (hx : WitnessCore.live G P x) : energy G (erase P x) + 8 ≤ energy G P := by
  let U := WitnessCore.live G P
  let S := WitnessCore.live G (erase P x)
  let R := inherited G U
  have inc : ∀ v, S v → U v := fun _ h => WitnessCore.live_mono (fun _ e => e.1) h
  have eq : cut R S = inherited G S :=
    Graph.ext (fun _ _ e => ⟨e.1.1,e.2⟩)
      (fun u v e => ⟨⟨e.1,inc u e.2.1,inc v e.2.2⟩,e.2⟩)
  have stay : ∀ v, S v → support R v → support (cut R S) v := by
    rw [eq]
    intro v h _
    exact WitnessCore.support_iff_degree_pos.mpr
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k h))
  have d := exact_drop R S stay
  rw [eq] at d
  have eight : MinEight R :=
    fun _ h => WitnessCore.live_degree k (by obtain ⟨_,e⟩ := h; exact e.2.1)
  change exc (inherited G S) + 8 ≤ exc R
  obtain ⟨Q,w,s,sx⟩ := hx
  have out : ¬ S x := fun h => (WitnessCore.live_subset h).2 rfl
  have edge : Sub Q R :=
    WitnessCore.sub_inherited_iff.mpr ⟨w.1,WitnessCore.supported_live w s⟩
  by_cases meet : ∃ v, support Q v ∧ S v
  · have bound : 8 ≤ mass R S (complement S) := by
      refine Int.le_trans (cut_eight (k.mono (w.1.trans (marked_sub G))) w.2 S
        meet ⟨x,sx,out⟩) ?_
      apply Exterior41.total_le
      intro v
      by_cases sv : S v
      · simp only [keep,if_pos sv]
        exact Int.ofNat_le.mpr (count_mono fun _ e => ⟨e.1,edge e.2⟩)
      simp [keep,sv]
    have := lost_nonneg eight S
    omega
  have bound : 8 ≤ lost R S := Int.le_trans (witness_eight k cap tests w)
    (lost_subgraph eight edge (fun v h t => meet ⟨v,h,t⟩))
  have nonneg : 0 ≤ mass R S (complement S) := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    unfold keep
    split <;> omega
  omega

/-- Deleting one omitted active vertex preserves the smaller witness.
The two witnesses need not intersect. -/
theorem proper_gain (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    (w : Witness G Q) (proper : order Q < supportSize G) : exc Q + 8 ≤ exc (J G) := by
  have ex : ∃ v, active G v ∧ ¬ support Q v := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_lt_of_ge (count_mono fun i h =>
      Classical.byContradiction fun u => no ⟨i,h,u⟩) proper
  obtain ⟨v,hv,off⟩ := ex
  have sub : WitnessCore.Supported Q (erase (fun _ => True) v) :=
    fun i h => ⟨trivial,fun eq => off (eq ▸ h)⟩
  have live : WitnessCore.live G (fun _ => True) v := by rw [WitnessCore.live_all]; exact hv
  have gain := energy_erase k cap tests live
  have := energy_contains k w sub
  have eq : energy G (fun _ => True) = exc (J G) := by rw [energy,WitnessCore.live_all]; rfl
  omega

end Erdos151.Order67.Master
