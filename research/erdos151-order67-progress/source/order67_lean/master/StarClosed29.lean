import order67_lean.master.StarDouble28

/-! At most one of the nineteen exterior positions has only one
exterior neighbour. Every other deficient position belongs to the
prescription at every failed start. Two adjacent starts force at least
five exterior neighbours there. This exhausts the contact budget. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank ComparisonFloors
open scoped Classical
open private miss_one from order67_lean.master.StarUnion20
open private out_sub from order67_lean.master.StarCore20
variable {Q K : Host} {x y z : V} {C : Set67}

private theorem size_nine (m : Minimal Q) (e : Q.adj x y) (hi : degree Q y ≤ 12) :
    count (prescribed Q x y) ≤ 9 := by
  obtain ⟨a,b,ne,xa,ya,xb,yb⟩ := m.two_triangles e
  let S := fun i => Q.adj y i ∧ Q.adj x i
  let U := fun i => i = x ∨ S i
  have two := count_disjoint_le (U := S) (S := fun i => i = a) (T := fun i => i = b)
    (fun _ h => h.symm ▸ (show S a from ⟨ya,xa⟩)) (fun _ h => h.symm ▸ (show S b from ⟨yb,xb⟩))
    (fun _ h t => ne (h.symm.trans t))
  have three := count_disjoint_le (U := U) (S := fun i => i = x) (T := S)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ h t => Q.loopless x (h ▸ t.2))
  have rest := count_disjoint_le (U := Q.adj y) (S := prescribed Q x y) (T := U)
    (fun _ h => h.1) (fun _ h => h.elim (fun t => t.symm ▸ Q.symm e) (fun t => t.1))
    (fun _ h t => h.2.2 (t.resolve_left h.2.1).2)
  rw [count_singleton,count_singleton] at two
  rw [count_singleton] at three
  unfold degree at hi
  omega

private theorem leaf_pair (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 9)
    (hy : PathRank.residual Q x y) (hz : PathRank.residual Q x z) (e : Q.adj y z) :
    3 ≤ into Q (PathRank.residual Q x) y + into Q (PathRank.residual Q x) z := by
  let D := fun i => Q.adj x i ∧ Q.adj y i ∧ ¬ Q.adj z i
  have lo : into Q (Q.adj x) y ≤ into Q (Q.adj z) y + count D := by
    apply count_cover_le
    intro i h
    by_cases a : Q.adj z i
    · exact .inl ⟨a,h.2⟩
    exact .inr ⟨h.1,h.2,a⟩
  have hi : count D + into Q (Q.adj x) z ≤ degree Q x :=
    count_disjoint_le (fun _ a => a.1) (fun _ b => b.1) (fun _ a b => a.2.2 b.2)
  have := link_gap k m (Q.symm e)
  have := WitnessCore.minimum_degree k m hz.1
  have := outside_partition hy
  have := outside_partition hz
  omega

private theorem few_leaves (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 9)
    (sub : Sub K (cut Q (PathRank.residual Q x)))
    (lo : 65 ≤ edges K) (hi : edges (cut Q (PathRank.residual Q x)) ≤ 66)
    {X : Set67} (r : Failure.Critical K X) :
    count (fun y => PathRank.residual Q x y ∧ into Q (PathRank.residual Q x) y ≤ 1) ≤ 1 := by
  let R := PathRank.residual Q x
  let T := fun i => R i ∧ into Q R i ≤ 1
  have off (i : V) (h : T i) : ¬ support K i := by
    intro s
    have := four r i s
    have b := degree_mono sub i
    rw [inside_degree (G := Q) h.1] at b
    exact Nat.not_lt_of_ge h.2 (by omega)
  change count T ≤ 1
  by_cases any : ∃ y, T y
  case neg => rw [count_empty (S := T) fun i h => any ⟨i,h⟩]; decide
  obtain ⟨i,u⟩ := any
  rw [← count_singleton i]
  apply count_mono
  intro j v
  by_contra ne
  have no : ¬ Q.adj j i := fun e =>
    Nat.not_lt_of_ge (Nat.add_le_add v.2 u.2) (leaf_pair k m d v.1 u.1 e)
  have sub' := (miss_one sub u.1 (off i u)).1
  have pay := (miss_one sub' ⟨v.1,ne⟩ (off j v)).2
  have h := shrink u.1 Q
  have same : into Q R j ≤ into Q (without R i) j :=
    count_mono fun w t => ⟨⟨t.1,fun eq => no (eq ▸ t.2)⟩,t.2⟩
  have := outside_pos m u.1
  have := outside_pos m v.1
  unfold R at *
  omega

set_option maxHeartbeats 900000 in
theorem many_closed29_three (a : Local) (k : K4Free Q) (m : Minimal Q) (n : order Q = 29)
    (d : degree Q x = 9) (top : ∀ i, degree Q i ≤ 12) (cs : ∀ i, C i → Q.adj x i)
    (fail : ∀ i, C i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i))
    (sz : 3 ≤ count C) (hi : edges (cut Q (PathRank.residual Q x)) ≤ 66)
    (charge : mass Q C (PathRank.residual Q x) ≤ 5*(count C : Int))
    (pair : ∃ i j, C i ∧ C j ∧ Q.adj i j) : False := by
  let R := PathRank.residual Q x
  let T := fun y => R y ∧ into Q R y ≤ 1
  let D := fun y => R y ∧ 2 ≤ into Q R y ∧ into Q R y < 8
  have core (i : V) (ci : C i) : ∃ K, common Q x i K ∧ 65 ≤ edges K := by
    have e := cs i ci
    have tf : NoTriangle (cut Q R) (prescribed Q x i) :=
      fun b c u h j q t => k i b c u h.1 j.1 q.1 (t.mono (cut_sub ..))
    obtain ⟨K,u,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q R))
      ((unrestricted m e).mono (out_sub e)) tf (fail i ci)
    have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle
      (size_nine m e (top i)) r.bad
    rw [twice_edges] at p
    exact ⟨K,⟨u,r⟩,by omega⟩
  have fixed {i y K} (h : D y) (u : common Q x i K) (lo : 65 ≤ edges K) :
      support K y ∧ Q.adj i y := by
    have s : support K y := by
      by_contra no
      have := (miss_one u.1 h.1 no).2
      have low := h.2.1
      unfold R at *
      omega
    refine ⟨s,?_⟩
    by_contra miss
    have := u.2.eight (v := y) ⟨s,fun t => miss t.1⟩
    have b := degree_mono u.1 y
    rw [inside_degree (G := Q) h.1] at b
    exact Nat.not_lt_of_ge (by omega) h.2.2
  obtain ⟨i,j,ci,cj,ij⟩ := pair
  obtain ⟨K,uk,lk⟩ := core i ci
  obtain ⟨L,ul,ll⟩ := core j cj
  have few : count T ≤ 1 := few_leaves k m d uk.1 lk hi uk.2
  have five (y) (h : D y) : 5 ≤ into Q R y := by
    by_contra small
    obtain ⟨s,iy⟩ := fixed h uk lk
    obtain ⟨t,jy⟩ := fixed h ul ll
    have lim : degree (cut Q R) y ≤ 4 := by rw [inside_degree h.1]; omega
    exact separate_four (k.mono (cut_sub Q R)) lim uk.1 ul.1 uk.2 ul.2 s t
      (fun r u yr yu ir iu ru => k i y r u iy ir.1 iu.1 ⟨yr.1,ru.1,Q.symm yu.1⟩)
      (fun r u yr yu jr ju ru => k j y r u jy jr.1 ju.1 ⟨yr.1,ru.1,Q.symm yu.1⟩)
      (fun r yr ir jr => k y i j r (Q.symm iy) (Q.symm jy) yr.1 ⟨ij,jr.1,Q.symm ir.1⟩)
  have bill : (count R : Int)*8 ≤ mass Q R R + (count D : Int)*3 + (count T : Int)*7 := by
    rw [mass,← total_keep,← total_keep,← total_keep,← total_add,← total_add]
    apply total_le
    intro y
    by_cases ry : R y
    · have one : 1 ≤ into Q R y := outside_pos m ry
      by_cases t : T y
      · have no : ¬ D y := fun h => Nat.not_lt_of_ge t.2 h.2.1
        simp only [keep,if_pos ry,if_neg no,if_pos t]
        omega
      by_cases b : D y
      · have := five y b
        simp only [keep,if_pos ry,if_pos b,if_neg t]
        omega
      have : 8 ≤ into Q R y := by
        have low : 2 ≤ into Q R y := Nat.le_of_not_gt fun z => t ⟨ry,by omega⟩
        exact Nat.le_of_not_gt fun z => b ⟨ry,low,z⟩
      simp only [keep,if_pos ry,if_neg b,if_neg t]
      omega
    simp [keep,T,D,ry]
  rw [mass_eq] at bill
  have size : count R = 19 := by
    have := residual_size (show support Q x from ⟨i,cs i ci⟩)
    unfold R
    omega
  change edges (cut Q R) ≤ 66 at hi
  have many : 5 ≤ count D := by omega
  have off : 1 ≤ count T ∨ 7 ≤ count D := by omega
  have extra : 1 ≤ mass Q C T ∨ 7 ≤ count D := by
    rcases off with t|u
    · have bound := contacts k m d cs (S := T) (fun _ h => h.1)
      have lim : mass Q T R ≤ (count T : Int)*1 := by
        rw [← total_keep]
        apply total_le
        intro y
        by_cases h : T y
        · simpa [keep,h] using Int.ofNat_le.mpr h.2
        simp [keep,h]
      change (count T : Int) * ((count C : Int)-1) ≤ mass Q C T + mass Q T R at bound
      rw [show count T = 1 by omega] at bound
      simp only [show ((1:Nat):Int) = 1 from rfl,Int.one_mul] at bound
      exact .inl (by omega)
    exact .inr u
  have paid : (count C : Int) * (count D : Int) + mass Q C T ≤ mass Q C R := by
    unfold mass
    rw [← total_keep,← total_add]
    apply total_le
    intro v
    by_cases cv : C v
    · obtain ⟨M,u,b⟩ := core v cv
      have bound : count D + into Q T v ≤ into Q R v :=
        count_disjoint_le (fun _ h => ⟨h.1,(fixed h u b).2⟩) (fun _ h => ⟨h.1.1,h.2⟩)
          (fun _ h t => Nat.not_lt_of_ge t.1.2 h.2.1)
      simpa [keep,cv] using Int.ofNat_le.mpr bound
    simp [keep,cv]
  have nn : 0 ≤ mass Q C T := by
    rw [← total_zero]
    apply total_le
    intro y
    unfold keep
    split <;> omega
  change mass Q C R ≤ _ at charge
  rcases extra with e|e
  · have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr many) (Int.natCast_nonneg (count C))
    omega
  have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr e) (Int.natCast_nonneg (count C))
  omega

theorem many_closed29 (a : Local) (k : K4Free Q) (m : Minimal Q) (n : order Q = 29)
    (d : degree Q x = 9) (top : ∀ i, degree Q i ≤ 12) (cs : ∀ i, C i → Q.adj x i)
    (fail : ∀ i, C i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i))
    (sz : 5 ≤ count C) (hi : edges (cut Q (PathRank.residual Q x)) ≤ 66)
    (charge : mass Q C (PathRank.residual Q x) ≤ 5*(count C : Int))
    (pair : ∃ i j, C i ∧ C j ∧ Q.adj i j) : False :=
  many_closed29_three a k m n d top cs fail (by omega) hi charge pair

end Erdos151.Order67.Master.SmallStar
