import order67_lean.master.PrivBoard

/-! Sort the rows by size and the ten remaining positions by side and mask. -/
namespace Erdos151.Order67.Master.Priv
open Reduction Exterior41 Private41
open scoped Classical

noncomputable def group (F : Host) (p q v : V) :=
  if F.adj p v then 0 else if F.adj q v then 1 else 2

def bin (f : Nat → Bool) :=
  8 * (f 0).toNat + 4 * (f 1).toNat + 2 * (f 2).toNat + (f 3).toNat

noncomputable def digit (F : Host) (n : Nat → V) (v : V) (i : Nat) := decide (F.adj v (n i))

structure Sorted (F : Host) (R N : Set67) (p q : V) (k : Nat) (g n : Nat → V) : Prop
    extends Board F R N p q k where
  rows : Labels N 4 n
  widths : ∀ i, i < 4 → into F R (n i) = if i < k then 3 else 4
  cols : Labels (core R p q) 10 g
  sides : ∀ i, i < 10 → group F p q (g i) = side i
  sorted : ∀ a b, Fits a b → bin (digit F n (g a)) ≤ bin (digit F n (g b))

variable {F : Host} {R N : Set67} {x y p q : V} {k : Nat}

theorem bin_le (f : Nat → Bool) : bin f ≤ 15 := by
  unfold bin
  have l (i : Nat) : (f i).toNat ≤ 1 := by cases f i <;> decide
  have := l 0
  have := l 1
  have := l 2
  have := l 3
  omega

theorem group0 : group F p q x = 0 ↔ F.adj p x := by
  unfold group; split <;> simp_all
  split <;> decide

theorem group1 (tf : ∀ i j k, ¬ Tri F i j k) (e : F.adj p q) :
    group F p q x = 1 ↔ F.adj q x := by
  by_cases a : F.adj p x
  · simp [group,a,show ¬F.adj q x from fun h => tf p q x ⟨e,h,F.symm a⟩]
  · by_cases b : F.adj q x <;> simp [group,a,b]

theorem group2 : group F p q x ≤ 2 := by
  unfold group
  split
  · decide
  split <;> decide

namespace Board
variable (b : Board F R N p q k)
include b

theorem rowLabels : ∃ n, Labels N 4 n ∧ ∀ i, i < 4 →
    into F R (n i) = if i < k then 3 else 4 := by
  obtain ⟨n,s,o⟩ := labels N 4 b.masks (into F R)
  let bit3 := fun i => decide (into F R (n i) = 3)
  have c : (List.range 4).countP bit3 = k :=
    (s.measure (b := bit3) b.masks (fun i => into F R i = 3)
      (fun _ _ => by simp [bit3])).trans b.small
  have ord : ∀ a t, a < t → t < 4 → bit3 t = true → bit3 a = true := by
    intro a t at' h d
    have := o a t at' h
    have := b.width _ (s.mem a (by omega))
    simp only [bit3,decide_eq_true_eq] at *
    omega
  refine ⟨n,s,?_⟩
  intro i hi
  have p := initial c ord hi
  simp only [bit3,decide_eq_true_eq] at p
  have := b.width _ (s.mem i hi)
  split <;> omega

theorem buckets : count (fun v => core R p q v ∧ group F p q v < 1) = 3 ∧
    count (fun v => core R p q v ∧ group F p q v < 2) = 6 := by
  have h := b.pop p
  have d := b.pop q
  simp [b.endpoint b.left b.mp,F.loopless,F.symm b.edge] at h
  simp [b.endpoint b.right b.mq,F.loopless,b.edge] at d
  let A := fun v => core R p q v ∧ F.adj p v
  let B := fun v => core R p q v ∧ F.adj q v
  let U := fun v => core R p q v ∧ group F p q v < 2
  have eq : (fun v => core R p q v ∧ group F p q v < 1) = A := by
    funext v
    simp [A,Nat.lt_one_iff,group0]
  rw [eq]
  change count A = 3 at h
  change count B = 3 at d
  have low := count_disjoint_le (S := A) (T := B) (U := U)
    (fun v a => ⟨a.1,by rw [group0.mpr a.2];decide⟩)
    (fun v a => ⟨a.1,by rw [(group1 b.tf b.edge).mpr a.2];decide⟩)
    (fun v a z => b.tf p q v ⟨b.edge,z.2,F.symm a.2⟩)
  have up := count_cover_le (S := A) (T := B) (U := U) (fun v a => by
    have := a.2
    by_cases t : group F p q v = 0
    · exact .inl ⟨a.1,group0.mp t⟩
    exact .inr ⟨a.1,(group1 b.tf b.edge).mp (by omega)⟩)
  change count A = 3 ∧ count U = 6
  omega

theorem normalize : ∃ g n, Sorted F R N p q k g n := by
  obtain ⟨n,nl,nw⟩ := b.rowLabels
  let key := fun x => 16 * group F p q x + bin (digit F n x)
  obtain ⟨g,gl,go⟩ := labels _ _ b.length key
  have ord (i j) (ij : i < j) (hj : j < 10) : group F p q (g i) ≤ group F p q (g j) := by
    have h := go i j ij hj
    unfold key at h
    have := bin_le (digit F n (g j))
    omega
  have bounds (t r : Nat) (c : count (fun v => core R p q v ∧ group F p q v < t) = r)
      (i) (hi : i < 10) : group F p q (g i) < t ↔ i < r := by
    let f := fun j => decide (group F p q (g j) < t)
    have len : (List.range 10).countP f = r :=
      (gl.measure (b := f) b.length (fun v => group F p q v < t) (fun _ _ => by simp [f])).trans c
    apply Iff.trans (b := f i = true) (by simp [f])
    apply initial len _ hi
    intro a z az hz h
    have := ord a z az hz
    simp only [f,decide_eq_true_eq] at h ⊢
    omega
  have sides (i : Nat) (hi : i < 10) : group F p q (g i) = side i := by
    have := bounds 1 3 b.buckets.1 i hi
    have := bounds 2 6 b.buckets.2 i hi
    have := group2 (F := F) (p := p) (q := q) (x := g i)
    unfold side
    split
    · omega
    split <;> omega
  refine ⟨g,n,b,nl,nw,gl,sides,?_⟩
  rintro i j ⟨ij,hj,e⟩
  have h := go i j ij hj
  unfold key at h
  rw [sides j hj,sides i (by omega),e] at h
  omega
end Board
end Erdos151.Order67.Master.Priv
