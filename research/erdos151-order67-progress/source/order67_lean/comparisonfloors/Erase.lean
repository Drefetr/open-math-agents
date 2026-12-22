import order67_lean.comparisonfloors.Charges

namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey

def without (P : Set67) (x y : V) := P y ∧ y ≠ x

theorem erase_identity {P : Set67} {x : V} (hx : P x) (F : Host) :
    count (without P x) + 1 = count P ∧
    mass F P P = mass F (without P x) (without P x) + 2*(into F P x : Int) := by
  have aux (T : Set67) :
      mass F P T = mass F (without P x) T + (into F T x : Int) := by
    have e := total_keep (fun y => y = x) (into F T x : Int)
    rw [count_singleton] at e
    change _ = 1 * _ at e
    rw [Int.one_mul] at e
    rw [← e]
    unfold mass
    rw [← total_add]
    apply total_congr
    intro y
    by_cases t : y = x
    · subst y; simp [without,keep,hx]
    · have eq : without P x y = P y := propext ⟨And.left,fun h => ⟨h,t⟩⟩
      rw [eq]; simp [keep,t]
  have eq : into F (without P x) x = into F P x :=
    Nat.le_antisymm (count_mono fun _ h => ⟨h.1.1,h.2⟩)
      (count_mono fun _ h => ⟨⟨h.1,fun q => F.loopless x (q ▸ h.2)⟩,h.2⟩)
  constructor
  · rw [← count_singleton x]
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ h => h.1) (fun _ h => h.symm ▸ hx) (fun _ h => h.2)
    · exact count_cover_le fun _ h => (Classical.em _).symm.imp_left (fun a => ⟨h,a⟩)
  · have z := aux (without P x)
    rw [mass_symm,eq] at z
    have := aux P
    omega

theorem eraseStep {s n c b : Nat} (old : Floor s (n-1) c)
    (pos : 2 < n) (test : (n-2)*(b-1) < n*c) : Floor s n b := by
  intro F tf P cap sz
  let m := edges (cut F P)
  have eq : mass F P P = 2*m := mass_edges _ _
  have bound : mass F P P ≤ (count P : Int) * (m - c) := by
    rw [← total_keep]
    apply total_le
    intro x
    by_cases hx : P x
    · obtain ⟨small,z⟩ := erase_identity hx F
      have low := old F tf (without P x) (fun S h => cap S (fun i u => (h i u).1)) (by omega)
      simp only [keep,if_pos hx]
      omega
    · simp [keep,hx]
  rw [eq,sz,Int.mul_sub] at bound
  have h := Int.ofNat_lt.mpr test
  rw [Int.natCast_mul,Int.natCast_mul,Int.ofNat_sub (Nat.le_of_lt pos)] at h
  have p : 0 < (n : Int) - 2 := by omega
  have hi : (n : Int) * c ≤ ((n : Int)-2)*m := by rw [Int.sub_mul]; omega
  have z := Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le h hi) (Int.le_of_lt p)
  rw [eq]
  omega

end Erdos151.Order67.ComparisonFloors
