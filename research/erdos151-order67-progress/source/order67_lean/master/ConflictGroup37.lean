import order67_lean.master.Conflict37
import order67_lean.master.ConflictSwap37

/-! A double group can leave at most three zeros untouched. For a
triple, every zero needs a hit, and the zeros hit by just one fixed user
form a clique in that user's neighbourhood, of size at most two. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound Pure.bounded Pure.tfOne Pure.fourOne
  from order67_lean.lowerprices.Pure
variable {G : Host} {x y : V} {U : Set67}

private def missing (G : Host) (x : V) (U : Set67) : Set67 :=
  fun z => Pure.zeros G x z ∧ ∀ u, U u → ¬ pair G x z u

private theorem unseen (cap : Cap G) (d : Reduction.bareDegree G x = 11)
    (xy : Reduction.Bare G x y) (sub : ∀ u, U u → Pure.single G x y u)
    (two : 2 ≤ count U) : Pure.bounded G (missing G x U) 1 := by
  intro S inc ind
  have := one_exchange cap d xy sub (fun z h => (inc z h).1) ind
    (fun z hz u hu => (inc z hz).2 u hu)
  omega

private theorem double (f : Facts G) (d : Reduction.bareDegree G x = 11)
    (xy : Reduction.Bare G x y) (two : count (Pure.single G x y) = 2) :
    (noContact G x : Int) - 3 ≤ pairs G x (Pure.zeros G x) (Pure.single G x y) := by
  let S := Pure.single G x y
  have b : count (missing G x S) ≤ 3 :=
    Pure.fourOne f.free (unseen f.cap d xy (fun _ h => h) (Nat.le_of_eq two.symm))
  have t : (noContact G x:Int) ≤ (count (missing G x S):Int) +
      pairs G x (Pure.zeros G x) S := by
    change (count (Pure.zeros G x):Int) ≤ _
    unfold pairs
    rw [← indicator,← indicator,← total_add]
    apply Exterior41.total_le
    intro z
    by_cases a : Pure.zeros G x z
    case neg =>
      have bad : ¬ missing G x S z := fun e => a e.1
      simp [keep,a,bad]
    by_cases h : missing G x S z
    · simp [keep,a,h]
    have hit : ∃ i, S i ∧ pair G x z i := by
      apply Classical.byContradiction
      exact fun no => h ⟨a,fun i b e => no ⟨i,b,e⟩⟩
    obtain ⟨i,si,e⟩ := hit
    have one : count (fun j => j = i) ≤ count (fun j => S j ∧ pair G x z j) :=
      count_mono (fun _ eq => eq.symm ▸ And.intro si e)
    rw [count_singleton] at one
    simp only [keep,if_pos a,if_neg h]
    omega
  change _ ≤ pairs G x (Pure.zeros G x) S
  omega

private theorem triple (f : Facts G) (d : Reduction.bareDegree G x = 11)
    (xy : Reduction.Bare G x y) (three : count (Pure.single G x y) = 3) :
    2 * ((noContact G x : Int) - 3) ≤ pairs G x (Pure.zeros G x) (Pure.single G x y) := by
  let S := Pure.single G x y
  change count S = 3 at three
  have one {z : V} (a : Pure.zeros G x z) : ∃ i, S i ∧ pair G x z i := by
    apply Classical.byContradiction
    intro no
    have h := one_exchange f.cap d xy (U := S) (Z := fun i => i = z)
      (fun _ h => h) (fun i e => e.symm ▸ a)
      (fun i j u v e => G.loopless _ ((show i = j from u.trans v.symm) ▸ e))
      (fun i e j h p => no ⟨j,h,e ▸ p⟩)
    rw [count_singleton] at h
    omega
  let sole := fun i => missing G x (fun j => S j ∧ j ≠ i)
  have atmost (i : V) (_si : S i) : count (sole i) ≤ 2 := by
    let T := fun j => S j ∧ j ≠ i
    have lower : count S ≤ count T + count (fun j => j = i) := by
      refine count_cover_le fun j h => ?_
      by_cases ji : j = i
      · exact .inr ji
      exact .inl ⟨h,ji⟩
    rw [count_singleton] at lower
    have near (z) (a : sole i z) : G.adj i z := by
      obtain ⟨j,sj,hj⟩ := one a.1
      have e : j = i := Classical.byContradiction (fun ne => a.2 j ⟨sj,ne⟩ hj)
      exact G.symm (e ▸ hj.1)
    apply Pure.tfOne (unseen f.cap d xy (U := T) (fun _ h => h.1) (by omega))
    exact fun u v w hu hv hw => f.free i u v w (near u hu) (near v hv) (near w hw)
  have hi : Exterior41.total (fun i => keep (S i) (count (sole i))) ≤ (count S:Int)*2 := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro i
    by_cases si : S i
    · simp only [keep,if_pos si]; exact Int.ofNat_le.mpr (atmost i si)
    simp [keep,si]
  have all : (noContact G x : Int)*2 ≤ pairs G x (Pure.zeros G x) S +
      Exterior41.total (fun i => keep (S i) (count (sole i))) := by
    change (count (Pure.zeros G x) : Int)*2 ≤ _
    unfold pairs
    rw [← total_keep]
    have eq : (fun i => keep (S i) (count (sole i))) =
        (fun i => Exterior41.total fun z => keep (S i ∧ sole i z) 1) := by
      funext i
      by_cases si : S i
      · simp only [si,true_and,indicator];simp [keep]
      simp [keep,si]
    rw [eq,transpose,← total_add]
    apply Exterior41.total_le
    intro z
    rw [indicator]
    by_cases hz : Pure.zeros G x z
    case neg => simp [keep,hz]
    obtain ⟨i,si,hit⟩ := one hz
    have low : count (fun j => j = i) ≤ count (fun j => S j ∧ pair G x z j) :=
      count_mono (fun _ e => e.symm ▸ And.intro si hit)
    rw [count_singleton] at low
    simp only [keep,if_pos hz]
    by_cases many : 2 ≤ count (fun j => S j ∧ pair G x z j)
    · omega
    have a : sole i z := by
      refine ⟨hz,fun j h e => h.2 ?_⟩
      exact Exterior41.one (A := fun j => S j ∧ pair G x z j) (Nat.le_of_not_lt many) ⟨h.1,e⟩ ⟨si,hit⟩
    have extra : count (fun j => j = i) ≤ count (fun j => S j ∧ sole j z) :=
      count_mono (fun _ e => e.symm ▸ And.intro si a)
    rw [count_singleton] at extra
    exact Int.add_le_add (Int.ofNat_le.mpr low) (Int.ofNat_le.mpr extra)
  change _ ≤ pairs G x (Pure.zeros G x) S
  omega

theorem pairs_nn (G : Host) (x : V) (U Z : Set67) : 0 ≤ pairs G x U Z := by
  unfold pairs
  rw [← Exterior41.total_zero]
  apply Exterior41.total_le
  intro i
  unfold keep
  split <;> omega

theorem zero_group (f : Facts G) (d : Reduction.bareDegree G x = 11)
    (xy : Reduction.Bare G x y) :
    ((noContact G x - 3 : Nat):Int) * ((count (Pure.single G x y)-1:Nat):Int) ≤
      pairs G x (Pure.zeros G x) (Pure.single G x y) := by
  have nn := pairs_nn G x (Pure.zeros G x) (Pure.single G x y)
  have hi := (Pure.single_bound f.cap xy).1
  rw [d] at hi
  by_cases two : count (Pure.single G x y) = 2
  · have h := double f d xy two
    rw [two]
    change _ * 1 ≤ _
    omega
  by_cases three : count (Pure.single G x y) = 3
  · have h := triple f d xy three
    rw [three]
    change _ * 2 ≤ _
    omega
  have small : count (Pure.single G x y) - 1 = 0 := by omega
  rw [small,Int.ofNat_zero,Int.mul_zero]
  exact nn

end Erdos151.Order67.Master.Conflict37
