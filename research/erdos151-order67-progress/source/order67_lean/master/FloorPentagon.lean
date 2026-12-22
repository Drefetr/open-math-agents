import order67_lean.master.FloorFold

/-! A pentagon through the root is compulsory whenever two of
its neighbours lack the budget for the folded comparison. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P : Set67} {x y z : V} {s n m b : Nat} {r t : List Nat}

theorem cap_sites (px : P x) (xy : F.adj x y) :
    into F (far F P x) y + 1 ≤ into F P y := by
  have lt : into F (far F P x) y < into F P y :=
    count_lt (fun _ h => ⟨h.1.1,h.2⟩) ⟨px,F.symm xy⟩ (fun h => h.1.2.1 rfl)
  exact lt

def AcrossPath (F : Host) (P : Set67) (x y z : V) : Prop :=
  ∃ i j, far F P x i ∧ far F P x j ∧ F.adj y i ∧ F.adj i j ∧ F.adj j z

theorem path_from_pair (h : FloorWindow F P s n m b r t)
    (fold : FoldTest F P r) (px : P x) (xy : F.adj x y) (xz : F.adj x z) (ne : y ≠ z)
    (strict : (m : Int) + into F P y + into F P z <
      (val r (n-into F P x) : Int) + mass F (link F P x) P + 2) :
    AcrossPath F P x y z := by
  apply Classical.byContradiction
  intro miss
  let R := far F P x
  have no : Independent F (sideSet F R y z) := by
    rintro i j ⟨a,yi|zi⟩ ⟨c,yj|zj⟩ e
    · exact h.triangleFree _ _ _ ⟨yi,e,F.symm yj⟩
    · exact miss ⟨i,j,a,c,yi,e,F.symm zj⟩
    · exact miss ⟨j,i,c,a,yj,F.symm e,F.symm zi⟩
    exact h.triangleFree _ _ _ ⟨zi,e,F.symm zj⟩
  have cnt : count (sideSet F R y z) ≤ into F R y + into F R z :=
    count_cover_le fun _ p => p.2.imp (fun q => ⟨p.1,q⟩) (fun q => ⟨p.1,q⟩)
  have z' := fold x y z px xy xz ne R (fun _ h => h) no
  have eq : count R + 1 = n - into F P x := by
    unfold R
    have := h.order
    have := split_size px F
    omega
  rw [eq] at z'
  have := cap_sites px xy
  have := cap_sites px xz
  have := far_identity h.triangleFree px
  have := h.size
  unfold R at z' cnt
  omega

theorem pair_demand (py : P y) (pz : P z)
    (xy : F.adj x y) (xz : F.adj x z) (ne : y ≠ z) :
    (into F P y : Int) + into F P z ≤ mass F (link F P x) P := by
  have e (u : V) : total (fun i => keep (i = u) (into F P u : Int)) = (into F P u : Int) := by
    rw [total_keep,count_singleton];omega
  rw [←e y,←e z,←total_add]
  apply total_le
  intro i
  by_cases iy : i = y
  · subst i
    have a : link F P x y := ⟨py,xy⟩
    simp [keep,ne,a]
  by_cases iz : i = z
  · subst i
    have a : link F P x z := ⟨pz,xz⟩
    simp [keep,iy,a]
  simp only [keep,if_neg iy,if_neg iz]
  split <;> omega

def Pentagons (F : Host) (P : Set67) : Prop :=
  ∀ x y z, into F P x = 2 → F.adj x y → F.adj x z → y ≠ z → AcrossPath F P x y z

theorem force_pentagon (h : FloorWindow F P s n m b r t)
    (fold : FoldTest F P r) (strict : m < val r (n-2) + 2) : Pentagons F P := by
  intro i j k di ij ik ne
  have u := h.onSet _ _ ij
  apply path_from_pair h fold u.1 ij ik ne
  have := pair_demand u.2 (h.onSet _ _ ik).2 ij ik ne
  rw [di]
  omega

end Erdos151.Order67.Master.Sparse
