import order67_lean.master.StarFour20
import order67_lean.comparisonfloors.Erase
import order67_lean.pathrank.Accounting

/-! Compare each minimal prescription failure with the union of all their
supports. Each vertex of the union has at least four neighbours there.
A failure using at least 65 of at most 71 edges misses at most one such
vertex. The cost of missing it pays its full eight units of degree. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank ComparisonFloors
open scoped Classical
variable {Q K : Host} {S T X : Set67}

theorem le_edges {A B : Host} (le : Sub A B) : edges A ≤ edges B := by
  have h := twice_mono le
  rw [twice_edges,twice_edges] at h
  omega

theorem shrink {x : V} (h : S x) (Q : Host) :
    edges (cut Q (without S x)) + (into Q S x : Int) = edges (cut Q S) := by
  have t := (erase_identity h Q).2
  rw [mass_eq,mass_eq] at t
  omega

private theorem miss_one (sub : Sub K (cut Q S)) {x : V} (sx : S x)
    (absent : ¬ support K x) :
    Sub K (cut Q (without S x)) ∧
    edges K + (into Q S x : Int) ≤ edges (cut Q S) := by
  have le : Sub K (cut Q (without S x)) := by
    intro i j e
    exact ⟨(sub e).1,⟨(sub e).2.1,fun a => absent (a ▸ (show support K i from ⟨j,e⟩))⟩,
      ⟨(sub e).2.2,fun a => absent (a ▸ (show support K j from ⟨i,K.symm e⟩))⟩⟩
  exact ⟨le,by have := le_edges le; have := shrink sx Q; omega⟩

private theorem union_cost (sub : Sub K (cut Q S))
    (lo : 65 ≤ edges K) (hi : edges (cut Q S) ≤ 71)
    (deg : ∀ i, S i → 4 ≤ into Q S i) :
    4 * (count S : Int) - edges (cut Q S) ≤ 4 * (order K : Int) - edges K := by
  by_cases all : ∀ i, S i → support K i
  · have h : count S ≤ order K := count_mono all
    have := le_edges sub
    omega
  obtain ⟨i,si,miss⟩ := Classical.not_forall.mp all |>.imp fun _ a => Classical.not_imp.mp a
  obtain ⟨sub',cost⟩ := miss_one sub si miss
  have di := deg i si
  have keepall : ∀ y, without S i y → support K y := by
    intro y hy
    apply Classical.byContradiction
    intro out
    have t := (miss_one sub' hy out).2
    have d := deg y hy.1
    have h : into Q S y ≤ into Q (without S i) y + count (fun z => z = i) :=
      count_cover_le fun z e => (Classical.em (z = i)).symm.imp_left fun ne => ⟨⟨e.1,ne⟩,e.2⟩
    rw [count_singleton] at h
    have := shrink si Q
    omega
  have h : count (without S i) ≤ order K := count_mono keepall
  have := (erase_identity si Q).1
  omega

theorem union_price (m : Failure.Critical K X)
    (sub : Sub K (cut Q S)) (lo : 65 ≤ edges K) (hi : edges (cut Q S) ≤ 71)
    (deg : ∀ i, S i → 4 ≤ into Q S i) :
    4 * (count S : Int) - edges (cut Q S) ≤ 2 * (count (Failure.inside K X) : Int) := by
  have h : 8 * (order K : Int) ≤ twice K + 4 * (count (Failure.inside K X) : Int) := by
    rw [order,← sum_degree,Int.mul_comm 8,Int.mul_comm 4,← total_keep,← total_keep,← total_add]
    apply total_le
    intro v
    by_cases s : support K v
    · by_cases a : X v
      · have := four m v s
        rw [keep, if_pos s, keep, if_pos (show Failure.inside K X v from ⟨s,a⟩)]
        omega
      have := m.eight (show Failure.free K X v from ⟨s,a⟩)
      simp [Failure.inside,keep,s,a]
      omega
    simp [Failure.inside,keep,s]
  have := union_cost sub lo hi deg
  rw [twice_edges] at h
  omega

end Erdos151.Order67.Master.SmallStar
