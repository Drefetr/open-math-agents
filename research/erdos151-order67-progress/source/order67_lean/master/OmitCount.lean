import order67_lean.master.OmitRamsey
import order67_lean.lowerprices.Comparison

/-! Sort each edge and triangle once. The minority map removes at most
one candidate per triangle, regardless of how many triangles share it. -/
namespace Erdos151.Order67.Master.Omit
open Reduction Exterior41
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev Edge := V × V
abbrev Face := V × V × V

def key (x y : V) : Edge := if x < y then (x,y) else (y,x)

theorem key_swap (x y : V) : key x y = key y x := by
  unfold key
  rcases lt_trichotomy x y with h|h|h
  · rw [if_pos h,if_neg (not_lt_of_ge (le_of_lt h))]
  · subst y
    rfl
  rw [if_neg (not_lt_of_ge (le_of_lt h)),if_pos h]

theorem key_eq {x y u v : V} (h : key x y = key u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold key at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> aesop

noncomputable def edgeSet (Q : Host) : Finset Edge :=
  Finset.univ.filter fun e => Q.adj e.1 e.2 ∧ e.1 < e.2

noncomputable def faces (Q : Host) : Finset Face :=
  Finset.univ.filter fun t => t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
    Tri Q t.1 t.2.1 t.2.2

private theorem total_sum (f : V → Int) : Exterior41.total f = ∑ x, f x := by
  rw [Exterior41.total,← List.sum_toFinset f (List.nodup_finRange 67),List.toFinset_finRange]

theorem edge_count (Q : Host) : ((edgeSet Q).card : Int) = edges Q := by
  unfold edgeSet
  rw [← Finset.sum_boole,Fintype.sum_prod_type,edge_total]
  simp only [total_sum,keep]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

theorem face_count (Q : Host) : ((faces Q).card : Int) = triangles Q := by
  unfold faces
  rw [← Finset.sum_boole,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,triangles,triple,increasing,total_sum,keep]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> rfl

def minority (c : Paint) (f : Face) : Edge :=
  let x := f.1
  let y := f.2.1
  let z := f.2.2
  if c y z = c z x then key x y else if c z x = c x y then key y z else key z x

noncomputable def eligible (Q : Host) (c : Paint) : Finset Edge :=
  edgeSet Q \ (faces Q).image (minority c)

theorem eligible_size (Q : Host) (c : Paint) :
    edges Q - triangles Q ≤ ((eligible Q c).card : Int) := by
  rw [← edge_count,← face_count]
  have count := Finset.card_sdiff_add_card_inter (edgeSet Q) ((faces Q).image (minority c))
  have sub : (edgeSet Q ∩ (faces Q).image (minority c)).card ≤ (faces Q).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
  unfold eligible
  omega

variable {Q : Host} {c : Paint} {x y z : V}

private theorem face_mem (t : Tri Q x y z) (xy : x < y) (yz : y < z) :
    (x,y,z) ∈ faces Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy,yz,t⟩

private theorem safe_sorted (good : Good Q c) (t : Tri Q x y z) (lt : x < y)
    (ok : key x y ∈ eligible Q c) : c y z ≠ c z x := by
  intro eq
  have diff : c x y ≠ c y z := fun e => good.2 x y z t.1 t.2.1 t.2.2 ⟨e,eq⟩
  apply (Finset.mem_sdiff.mp ok).2
  by_cases yz : y < z
  · exact Finset.mem_image.mpr ⟨(x,y,z),face_mem t lt yz,by simp [minority,eq]⟩
  by_cases zx : z < x
  · refine Finset.mem_image.mpr ⟨(z,x,y),face_mem t.rotate.rotate zx lt,?_⟩
    simp only [minority,if_neg diff,if_pos eq]
  have ne₁ : z ≠ x := fun h => Q.loopless x (h ▸ t.2.2)
  have ne₂ : z ≠ y := fun h => Q.loopless y (h ▸ t.2.1)
  have swapped : Tri Q x z y := ⟨Q.symm t.2.2,Q.symm t.2.1,Q.symm t.1⟩
  refine Finset.mem_image.mpr ⟨(x,z,y),face_mem swapped (lt_of_le_of_ne (le_of_not_gt zx) ne₁.symm) (lt_of_le_of_ne (le_of_not_gt yz) ne₂),?_⟩
  have a : c z y ≠ c y x := by rw [good.1 z y,good.1 y x]; exact Ne.symm diff
  have b : c y x ≠ c x z := by rw [good.1 y x,good.1 x z,← eq]; exact diff
  simp only [minority,a,b,if_false]
  exact key_swap _ _

theorem safe_edge (good : Good Q c) (t : Tri Q x y z)
    (ok : key x y ∈ eligible Q c) : c y z ≠ c z x := by
  by_cases xy : x < y
  · exact safe_sorted good t xy ok
  have ne : x ≠ y := fun h => Q.loopless y (h ▸ t.1)
  have swapped : Tri Q y x z := ⟨Q.symm t.1,Q.symm t.2.2,Q.symm t.2.1⟩
  rw [key_swap] at ok
  have d := safe_sorted good swapped (lt_of_le_of_ne (le_of_not_gt xy) ne.symm) ok
  rw [good.1 x z,good.1 z y] at d
  exact Ne.symm d

end Erdos151.Order67.Master.Omit
