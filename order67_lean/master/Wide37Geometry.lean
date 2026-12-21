import order67_lean.master.Range36

/-! Split all thirty lows, including inactive ones, from the mixed
and pure highs. A lower bound on debt applies to the full set of
lows and simultaneously subtracts from its total width. -/
namespace Erdos151.Order67.Master.Wide37
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open Small35 (low lows)
open Wide36 (core mixed mark positive support_core)
local notation "sumV" => Exterior41.total
variable {G : Host} {ia m : Nat} {z : Int}

theorem spans (a : Local) (f : Facts G) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G ≤ 30) (ex : exc (J G) ≤ 28) {Q : Host} (w : Witness G Q) :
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
  have upper := WitnessCore.order_le_supportSize w
  have free : K4Free (J G) := f.free.mono ((cut_sub ..).trans (marked_sub G))
  have eight : MinEight (J G) := fun _ ⟨_,e⟩ => minJ f.free _ e.2.1
  have lim := high_loss free eight (high_diamond f.free a.paths) (H := Q) (by omega) (Nat.le_refl _)
  have := individual22 a f w lo (by omega)
  unfold highDrop at lim
  repeat' split at lim
  all_goals omega

structure Data (G : Host) (ia m : Nat) (z : Int) : Prop where
  hi : Reduction.highCount G = 37
  span : ∀ Q, Witness G Q → order Q = supportSize G
  inactive : count (Selection.inactive G) ≤ ia
  countM : count (mixed G) = m
  countC : count (core G) = 30+m
  paid : z ≤ sumV (fun v => keep (lows G v) (5-(Reduction.bareDegree G v:Int)))
  light : sumV (fun v => keep (core G v) (Small35.weight G v)) ≤ 540-z+21*(m:Int)
  bottom : 0 ≤ Selection.width G
  top : Selection.width G ≤ 1502-z

theorem geometry (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (hi : Reduction.highCount G = 37) (sz : supportSize G + ia = 30)
    (cnt : count (exposed G) = ia+m)
    (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (debit : z ≤ debt G) : Data G ia m z := by
  have k := f.free
  have cap := f.cap
  have gap := crossing_identity k
  have fullBound := full_le_debt k cap
  have act (v) (a : active G v) : ¬ high G v :=
    Nat.not_lt_of_ge (WitnessCore.active_low k cap a)
  have iaCount : count (Selection.inactive G) = ia := by
    have := Across.inactive_count k cap
    omega
  have exp (v) : exposed G v ↔ Selection.inactive G v ∨ mixed G v := by
    rw [exposed,← support_core]
    by_cases h : high G v
    · have off : ¬ active G v := fun a => act v a h
      simp [Selection.inactive,mixed,h,off]
    simp [Selection.inactive,mixed,h,positive k cap done v h]
  have mx : count (mixed G) = m := by
    have add : count (exposed G) = count (Selection.inactive G) + count (mixed G) :=
      Nat.le_antisymm (count_cover_le fun x => (exp x).mp)
        (count_disjoint_le (fun x h => (exp x).mpr (.inl h)) (fun x h => (exp x).mpr (.inr h))
          (fun _ p q => p.2 q.1))
    omega
  have coreCount : count (core G) = 30+m := by
    have size : count (lows G) + count (high G) = 67 := by
      refine Eq.trans ?_ (count_all 67)
      refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ a h => a h)) (count_cover_le fun x _ => (Classical.em (high G x)).symm)
    have split : count (core G) = count (lows G) + count (mixed G) := by
      refine Nat.le_antisymm (count_cover_le ?_) (count_disjoint_le (positive k cap done)
        (fun _ h => h.2) (fun _ a h => a h.1))
      intro x h
      by_cases u : high G x
      · exact .inr ⟨u,h⟩
      exact .inl u
    change count (high G) = 37 at hi
    omega
  have paid : z ≤ sumV (fun v => keep (lows G v) (5-(Reduction.bareDegree G v:Int))) := by
    rw [debt_eq] at debit
    apply Int.le_trans debit
    apply Exterior41.total_le
    intro v
    by_cases h : active G v
    · simp [keep,lows,h,act v h]
    by_cases hv : high G v
    · simp [keep,lows,h,hv]
    change ¬ 6 ≤ Reduction.bareDegree G v at hv
    simp [keep,lows,h,high,hv]
    omega
  have lc : count (lows G) = 30 := by
    have size : count (lows G) + count (high G) = 67 := by
      refine Eq.trans ?_ (count_all 67)
      refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
        (fun _ a h => a h)) (count_cover_le fun x _ => (Classical.em (high G x)).symm)
    change count (high G) = 37 at hi
    omega
  have light : sumV (fun v => keep (core G v) (Small35.weight G v)) ≤ 540-z+21*(m:Int) := by
    have le : sumV (fun v => keep (core G v) (Small35.weight G v)) +
          sumV (fun v => keep (lows G v) (5-(Reduction.bareDegree G v:Int))) ≤
        (count (lows G):Int)*18 + (count (mixed G):Int)*21 := by
      rw [← total_keep,← total_keep,← total_add,← total_add]
      apply Exterior41.total_le
      intro v
      have := degree_split G v
      have := degree_le k cap v
      unfold Small35.weight
      by_cases h : high G v
      · by_cases p : core G v
        · have := mark k stop v p
          simp [keep,h,p,lows,mixed]
          omega
        simp [keep,mixed,h,p,lows]
      simp [keep,mixed,h,lows,positive k cap done v h]
      omega
    omega
  refine ⟨hi,span,by omega,mx,coreCount,paid,light,?_,?_⟩
  · rw [← total_zero]
    apply Exterior41.total_le
    intro v
    omega
  have le : Selection.width G ≤ sumV (fun v => keep (core G v) (Small35.weight G v)) +
      (count (high G):Int)*26 - (count (mixed G):Int)*26 := by
    rw [← total_keep,← total_keep,← total_add,← total_sub]
    apply Exterior41.total_le
    intro v
    have := degree_le k cap v
    have := degree_split G v
    by_cases b : high G v
    · by_cases h : core G v <;> simp [keep,mixed,Small35.weight,h,b]
      omega
    simp [keep,mixed,Small35.weight,b,positive k cap done v b]
  change count (high G) = 37 at hi
  omega

end Erdos151.Order67.Master.Wide37
