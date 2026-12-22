import order67_lean.master.StarAntichain

/-! When the edge budget permits at most two lost edges, the
discarded vertices are independent. Each of them costs an edge.
A vertex retained in one critical failure is retained in every
failure since it has at least four edges in the common remainder. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank ComparisonFloors
open scoped Classical
open private miss_one from order67_lean.master.StarUnion20
open private lose_one from order67_lean.master.StarUnion22
open private out_sub from order67_lean.master.StarCore20
variable {Q K : Host} {x : V}

private theorem small_drop (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 8)
    (sub : Sub K (cut Q (PathRank.residual Q x)))
    (lo : 65 ≤ edges K) (hi : edges (cut Q (PathRank.residual Q x)) ≤ 67) :
    count (diff (PathRank.residual Q x) (support K)) ≤ 2 := by
  let R := PathRank.residual Q x
  let S := support K
  let T := diff R S
  have sr : ∀ i, S i → R i := by
    rintro i ⟨j,e⟩
    exact (sub e).2.1
  have ind : Independent Q T := by
    intro i j a b e
    have ne : j ≠ i := fun h => Q.loopless i (h ▸ e)
    have sub' := (miss_one sub a.1 a.2).1
    have z := (miss_one sub' ⟨b.1,ne⟩ b.2).2
    have h := shrink a.1 Q
    have small := lose_one Q R i j
    have pair := outside_adjacent k m d a.1 b.1 e
    unfold R at *
    omega
  have nil : mass Q T T = 0 := by
    rw [← total_zero]
    apply total_congr
    intro i
    by_cases a : T i
    · have h : into Q T i = 0 := count_empty fun j e => ind i j a e.1 e.2
      simp [keep,h]
    simp [keep,a]
  have pay : (count T : Int) ≤ mass Q T R := by
    rw [← indicator]
    apply total_le
    intro i
    by_cases a : T i
    · simpa [keep,a] using Int.ofNat_le.mpr (outside_pos m a.1)
    simp [keep,a]
  have a : mass Q R R = mass Q S R + mass Q T R := part_mass Q sr R
  have b : mass Q R S = mass Q S S + mass Q T S := part_mass Q sr S
  have c : mass Q R T = mass Q S T + mass Q T T := part_mass Q sr T
  rw [mass_eq,mass_symm Q S R] at a
  rw [mass_eq] at b
  rw [mass_symm Q R T,mass_symm Q S T,nil] at c
  have paid : edges K ≤ edges (cut Q S) :=
    le_edges fun i j e => ⟨(sub e).1,⟨j,e⟩,⟨i,K.symm e⟩⟩
  change count T ≤ 2
  change edges (cut Q R) ≤ 67 at hi
  omega

theorem all_closed28 (a : Local) (k : K4Free Q) (m : Minimal Q) (n : 28 ≤ order Q)
    (d : degree Q x = 8) (sz : ∀ i, Q.adj x i → count (prescribed Q x i) ≤ 9)
    (fail : ∀ i, Q.adj x i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i))
    (hi : edges (cut Q (PathRank.residual Q x)) ≤ 67) : False := by
  let R := PathRank.residual Q x
  have existsCore (i : V) (e : Q.adj x i) : ∃ K, common Q x i K ∧ 65 ≤ edges K := by
    have tf : NoTriangle (cut Q R) (prescribed Q x i) :=
      fun b c u h j q t => k i b c u h.1 j.1 q.1 (t.mono (cut_sub ..))
    obtain ⟨K,u,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q R))
      ((unrestricted m e).mono (out_sub e)) tf (fail i e)
    have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle (sz i e) r.bad
    rw [twice_edges] at p
    exact ⟨K,⟨u,r⟩,by omega⟩
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨i,xi⟩ := sx
  obtain ⟨K,⟨sub,r⟩,lo⟩ := existsCore i xi
  have small := small_drop k m d sub lo hi
  have cover : ∀ y, support K y → R y := by
    rintro y ⟨z,e⟩
    exact (sub e).2.1
  have high (y : V) (s : support K y) : 8 ≤ into Q R y := by
    have ry := cover y s
    obtain ⟨v,e,miss⟩ := incomparable m (show support Q x from ⟨i,xi⟩) ry.2.1.symm
    obtain ⟨L,⟨ul,rl⟩,low⟩ := existsCore v e
    rw [← inside_degree (G := Q) ry]
    have keepY : support L y := by
      by_contra absent
      have lost := (miss_one ul ry absent).2
      have f := four r y s
      have b := degree_mono sub y
      rw [inside_degree (G := Q) ry] at b
      unfold R at *
      omega
    exact Nat.le_trans (rl.eight ⟨keepY,fun h => miss (Q.symm h.1)⟩) (degree_mono ul y)
  have bound : (count (support K) : Int)*8 ≤ mass Q R R := by
    rw [← total_keep]
    apply total_le
    intro y
    by_cases s : support K y
    · simpa [keep,s,cover y s] using Int.ofNat_le.mpr (high y s)
    rw [keep,if_neg s,keep]
    split <;> simp
  rw [mass_eq] at bound
  have := part_count cover
  have := residual_size (show support Q x from ⟨i,xi⟩)
  unfold R at *
  omega

end Erdos151.Order67.Master.SmallStar
