import order67_lean.master.PathMask124
import order67_lean.master.StarBalance28

/-! Deleting the centre and a forced set of positions costs the
degree of the centre plus the remaining degrees of those positions,
with one correction for each edge between them. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank ComparisonFloors
open scoped Classical
variable {Q H : Host} {x v : V} {Z : Set67}

theorem cost125 (sub : Sub H Q) (root : ¬ support H x)
    (adj : ∀ i, Z i → Q.adj x i) (no : ∀ i, Z i → ¬ support H i) :
    2 * (degree Q x : Int) + Exterior41.total
      (fun i => keep (Z i) (2*((degree Q i:Int)-1) - into Q Z i)) ≤
      2*(edges Q - edges H) := by
  let U : Set67 := fun _ => True
  let R := diff U Z
  have all : ∀ i, Z i → U i := fun _ _ => trivial
  have a := part_mass Q all U
  have b := part_mass Q all Z
  have c := part_mass Q all R
  have K : mass Q U U = 2*edges Q := by
    rw [← twice_edges,← sum_degree]
    apply total_congr
    intro i
    simp [U,degree,into,keep]
  change mass Q U U = mass Q Z U + mass Q R U at a
  change mass Q U Z = mass Q Z Z + mass Q R Z at b
  change mass Q U R = mass Q Z R + mass Q R R at c
  rw [K] at a
  rw [mass_symm Q U Z,mass_symm Q R Z] at b
  rw [mass_symm Q U R,mass_eq] at c
  have rx : R x := ⟨trivial,fun z => Q.loopless x (adj _ z)⟩
  have half : Sub H (cut Q (without R x)) := by
    have inc (i) (si : support H i) : without R x i :=
      ⟨⟨trivial,fun z => no _ z si⟩,fun eq => root (eq ▸ si)⟩
    exact fun _ _ h => ⟨sub h,inc _ ⟨_,h⟩,inc _ ⟨_,H.symm h⟩⟩
  have price := le_edges half
  have lost := shrink rx Q
  have cutx : degree Q x ≤ count Z + into Q R x :=
    count_cover_le fun y e => (Classical.em (Z y)).imp_right fun ny => ⟨⟨trivial,ny⟩,e⟩
  have debit : Exterior41.total
      (fun i => keep (Z i) (2*((degree Q i:Int)-1) - into Q Z i)) =
      2*mass Q Z U - (count Z : Int)*2 - mass Q Z Z := by
    rw [← total_keep,mass,mass,← total_mul,← total_sub,← total_sub]
    apply total_congr
    intro i
    by_cases zi : Z i
    · have v : into Q U i = degree Q i := by simp [U,degree,into]
      simp only [keep,if_pos zi,v]
      omega
    simp [keep,zi]
  omega

theorem star125 (a : Local) (m : Minimal Q) (M : edges Q ≤ 125) (dv : degree Q v ≤ 12)
    (e : Q.adj x v) (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    (root : ¬ support H x) (adj : ∀ i, Z i → Q.adj x i) (no : ∀ i, Z i → ¬ support H i) :
    2*(degree Q x:Int) + Exterior41.total
      (fun i => keep (Z i) (2*((degree Q i:Int)-1) - into Q Z i)) ≤ 120 := by
  have h := cost125 (sub.trans (cut_sub ..)) root adj no
  have size := Floor125.prescribe_size_of_bound m dv e
  have pay := Failure.prescription a.positions a.stars p.four p.colour p.triangle size p.bad
  rw [twice_edges] at pay
  omega

end Erdos151.Order67.Master.SmallStar
