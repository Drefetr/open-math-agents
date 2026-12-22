import order67_lean.master.ConflictGroup37
import order67_lean.master.ExcessBound37

/-! Count inter-group conflicts by disjoint rows and columns. Each
one-contact outsider occurs in at most one group. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.bare_rev from order67_lean.lowerprices.Pure
local notation "sumV" => Exterior41.total
variable {G : Host} {x : V}

private theorem charge (G : Host) (x : V) (w : V → Int) (nn : ∀ u, 0 ≤ w u) :
    sumV (fun y => keep (Reduction.Bare G x y)
      (sumV fun u => keep (Pure.single G x y u) (w u))) ≤
    sumV (fun u => keep (singles G x u) (w u)) := by
  simp only [take_out]
  rw [transpose]
  apply total_le
  intro u
  have p := nn u
  by_cases h : ∃ y, Pure.single G x y u
  · obtain ⟨y,s⟩ := h
    have a : singles G x u := ⟨s.1,s.2.1⟩
    have b : sumV (fun i => keep (i = y) (w u)) = keep (singles G x u) (w u) := by
      rw [total_keep,count_singleton]
      simp [keep,a]
    rw [← b]
    apply total_le
    intro i
    by_cases t : Pure.single G x i u
    · have e := single_only s t.2.2.1 t.2.2.2
      simp only [keep,if_pos e,if_pos t]
      split <;> omega
    simp only [keep,if_neg t]
    split <;> split <;> omega
  have no (y) : ¬ Pure.single G x y u := fun s => h ⟨y,s⟩
  simp only [keep,if_neg (no _),ite_self,total_zero]
  split <;> omega

theorem rows (G : Host) (x : V) (T : Set67) :
    sumV (fun y => keep (Reduction.Bare G x y) (pairs G x (Pure.single G x y) T)) ≤
      pairs G x (singles G x) T :=
  charge G x (fun u => count fun v => T v ∧ pair G x u v) (by intro u; omega)

private theorem flip {u v : V} (a : pair G x u v) : pair G x v u := by
  refine ⟨G.symm a.1,?_⟩
  rcases a.2 with b|⟨i,⟨e,r⟩,s⟩
  · exact .inl (Pure.bare_rev b)
  exact .inr ⟨i,⟨e,s⟩,r⟩

theorem rect_symm (G : Host) (x : V) (S T : Set67) :
    pairs G x S T = pairs G x T S := by
  unfold pairs
  simp only [← indicator,take_out]
  rw [transpose]
  apply total_congr
  intro v
  apply total_congr
  intro u
  have p : pair G x v u ↔ pair G x u v := ⟨flip,flip⟩
  by_cases s : S u <;> by_cases t : T v <;> simp [keep,s,t,p]

theorem columns (G : Host) (x : V) (S : Set67) :
    sumV (fun y => keep (Reduction.Bare G x y) (pairs G x S (Pure.single G x y))) ≤
      pairs G x S (singles G x) := by
  simp only [rect_symm G x S]
  exact rows G x S

noncomputable def surplus (G : Host) (x : V) (n : Nat) : Nat :=
  (count (singles G x) - j G x - n*highBare G x) + (j G x - n*(Reduction.bareDegree G x - highBare G x))

theorem surplus_le (pure : degree G x = Reduction.bareDegree G x) (n : Nat) :
    (surplus G x n : Int) ≤
    sumV (fun y => keep (Reduction.Bare G x y) ((count (Pure.single G x y) - n : Nat) : Int)) := by
  apply Int.le_trans _ (excessBound pure n)
  unfold surplus
  have h := highBare_le G x
  rw [Int.natCast_add,← Int.ofNat_sub h,← Int.natCast_mul,← Int.natCast_mul]
  omega

theorem zero_column (f : Facts G) (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 11) {k : Nat} (ks : k ≤ surplus G x 1) :
    (((noContact G x - 3)*k : Nat):Int) ≤ pairs G x (Pure.zeros G x) (singles G x) := by
  apply Int.le_trans _ (columns G x (Pure.zeros G x))
  rw [Int.natCast_mul]
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (Int.ofNat_le.mpr ks) (surplus_le pure 1)) (by omega)) ?_
  rw [← total_mul]
  apply total_le
  intro y
  by_cases xy : Reduction.Bare G x y
  · simp only [keep,if_pos xy]
    exact zero_group f d xy
  simp [keep,xy]

end Erdos151.Order67.Master.Conflict37
