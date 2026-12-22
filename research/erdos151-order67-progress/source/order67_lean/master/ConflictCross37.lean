import order67_lean.master.ConflictRect37

/-! Delete both anchors, keep one entire group and retain all members
of the other group that have no conflicts with it. This counts a
conflict for each ordered triple-group / double-or-larger group pair. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound from order67_lean.lowerprices.Pure
local notation "sumV" => Exterior41.total
variable {G : Host} {x y z : V}

private theorem shortage (G : Host) (x : V) (S T : Set67) :
    (count S : Int) ≤ (count (fun i => S i ∧ ∀ j, T j → ¬ pair G x i j) : Int) +
      pairs G x S T := by
  unfold pairs
  rw [← indicator,← indicator,← total_add]
  apply total_le
  intro i
  by_cases a : S i
  case neg => simp [keep,a]
  by_cases h : ∀ j, T j → ¬ pair G x i j
  · simp only [keep,if_pos a,if_pos (And.intro a h)]
    omega
  have hit : ∃ j, T j ∧ pair G x i j :=
    Classical.byContradiction (fun no => h fun j b e => no ⟨j,b,e⟩)
  obtain ⟨j,b,e⟩ := hit
  have one : count (fun u => u = j) ≤ count (fun u => T u ∧ pair G x i u) :=
    count_mono (fun _ eq => eq.symm ▸ And.intro b e)
  rw [count_singleton] at one
  simp only [keep,a,true_and,if_neg h,if_true]
  omega

theorem cross (cap : Cap G) (d : Reduction.bareDegree G x = 11) (yz : y ≠ z) :
    (count (Pure.single G x y) : Int) + count (Pure.single G x z) - 4 ≤
      pairs G x (Pure.single G x y) (Pure.single G x z) := by
  let A := fun i => Reduction.Bare G x i ∧ i ≠ y ∧ i ≠ z
  let S := Pure.single G x y
  let T := Pure.single G x z
  let U := fun i => S i ∧ ∀ j, T j → ¬ pair G x i j
  have a : Reduction.bareDegree G x ≤ count A + count (fun i => i = y ∨ i = z) := by
    refine count_cover_le fun i q => ?_
    by_cases e : i = y ∨ i = z
    · exact .inr e
    exact .inl ⟨q,fun h => e (.inl h),fun h => e (.inr h)⟩
  have b : count (fun i => i = y ∨ i = z) ≤ count (fun i => i = y) + count (fun i => i = z) :=
    count_cover_le fun _ q => q
  rw [count_singleton,count_singleton] at b
  have r := exchange cap (x := x) (A := A) (U := T) (Z := U) (fun _ h => h.1)
    (single_ind (G := G) (x := x) (y := z) (fun _ h => h))
    (single_ind (G := G) (x := x) (y := y) (fun _ h => h.1))
    (fun _ h => h.1.1.2) (fun _ h => h.1.1.1.2)
    (fun _ p q => yz (single_only q p.1.2.2.1 p.1.2.2.2))
    (fun _ q _ i e => i.2.2 (single_only q i.1.1 e))
    (fun _ q _ i e => i.2.1 (single_only q.1 i.1.1 e))
    (fun _ p => p.2)
  have l : (count S:Int) ≤ count U + pairs G x S T := shortage G x S T
  change (count S:Int) + count T - 4 ≤ pairs G x S T
  omega

private def block (G : Host) (x : V) (n : Nat) : Set67 :=
  fun y => Reduction.Bare G x y ∧ n ≤ count (Pure.single G x y)

private noncomputable def wedge (G : Host) (x y z : V) : Int :=
  keep (block G x 3 y ∧ block G x 2 z ∧ z ≠ y) 1

private theorem wedge_pair (cap : Cap G) (d : Reduction.bareDegree G x = 11) (y z : V) :
    wedge G x y z + wedge G x z y ≤ keep (Reduction.Bare G x y)
      (keep (Reduction.Bare G x z) (pairs G x (Pure.single G x y) (Pure.single G x z))) := by
  have nn := pairs_nn G x (Pure.single G x y) (Pure.single G x z)
  by_cases a : Reduction.Bare G x y
  case neg => simp [keep,wedge,block,a]
  by_cases b : Reduction.Bare G x z
  case neg => simp [keep,wedge,block,b]
  by_cases yz : y = z
  · subst z
    simpa [keep,wedge,a] using nn
  have cr := cross cap d yz
  simp only [wedge,block,a,b,keep,if_true,true_and,yz,Ne.symm yz,ne_eq,not_false_eq_true,and_true]
  split <;> split <;> omega

private theorem wedges (G : Host) (x : V) :
    (count (block G x 3) : Int) * ((count (block G x 2) - 1 : Nat) : Int) ≤
      sumV (fun y => sumV (wedge G x y)) := by
  rw [← total_keep]
  apply total_le
  intro y
  unfold wedge
  rw [indicator]
  by_cases h : block G x 3 y
  · have e : count (block G x 2) ≤
        count (fun z => block G x 3 y ∧ block G x 2 z ∧ z ≠ y) + count (fun z => z = y) := by
      refine count_cover_le fun z q => ?_
      by_cases yz : z = y
      · exact .inr yz
      exact .inl ⟨h,q,yz⟩
    rw [count_singleton] at e
    rw [keep,if_pos h]
    exact Int.ofNat_le.mpr (Nat.sub_le_iff_le_add.mpr e)
  simp [keep,h]

private theorem all_wedges (cap : Cap G) (d : Reduction.bareDegree G x = 11) :
    2 * ((count (block G x 3) : Int) * ((count (block G x 2) - 1 : Nat) : Int)) ≤
      pairs G x (singles G x) (singles G x) := by
  have r := total_le (fun y => total_le (wedge_pair cap d y))
  simp only [total_add] at r
  rw [← transpose (wedge G x)] at r
  have e : sumV (fun y => sumV (fun z => keep (Reduction.Bare G x y)
      (keep (Reduction.Bare G x z) (pairs G x (Pure.single G x y) (Pure.single G x z))))) ≤
      pairs G x (singles G x) (singles G x) := by
    apply Int.le_trans _ (rows G x _)
    apply total_le
    intro y
    by_cases a : Reduction.Bare G x y
    · simp only [keep,if_pos a]
      exact columns G x _
    simp [keep,a]
  have l := wedges G x
  omega

private theorem n_double (cap : Cap G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 11) :
    (surplus G x 1 : Int) ≤ (count (block G x 2) : Int) * 2 := by
  apply Int.le_trans (surplus_le pure 1)
  rw [← total_keep]
  apply total_le
  intro y
  by_cases a : Reduction.Bare G x y
  case neg => simp [keep,block,a]
  have h := (Pure.single_bound cap a).1
  simp only [block,keep,a,true_and,if_true]
  split <;> omega

private theorem n_triple (cap : Cap G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 11) :
    (surplus G x 2 : Int) ≤ count (block G x 3) := by
  apply Int.le_trans (surplus_le pure 2)
  rw [← indicator]
  apply total_le
  intro y
  by_cases a : Reduction.Bare G x y
  case neg => simp [keep,block,a]
  have h := (Pure.single_bound cap a).1
  simp only [block,keep,a,true_and,if_true]
  split <;> omega

theorem across (cap : Cap G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 11) {k m : Nat}
    (ks : k ≤ surplus G x 1) (ms : m ≤ surplus G x 2) :
    2 * ((m*((k+1)/2-1) : Nat):Int) ≤ pairs G x (singles G x) (singles G x) := by
  have e := n_double cap pure d
  have t := n_triple cap pure d
  apply Int.le_trans _ (all_wedges cap d)
  rw [← Int.natCast_mul]
  apply Int.mul_le_mul_of_nonneg_left _ (by decide)
  exact Int.ofNat_le.mpr (Nat.mul_le_mul (by omega) (by omega))

end Erdos151.Order67.Master.Conflict37
