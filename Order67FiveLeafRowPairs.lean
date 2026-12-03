import Order67BarePacking

/-! Same-pair consequences for two five-leaf high supports. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- Two supports choosing the same pair `P` and all but one of `V` differ
only in their omitted leaves. If `y` has at least three bare contacts in
its own support `R`, but at most two in `S`, the leaf omitted by `S` must
be a bare neighbor of `y`. The size of `V` is immaterial to this step. -/
theorem five_leaf_same_pair_omitted_neighbor
    (V P S R : Finset (Fin n)) (u v y : Fin n)
    (hS : S = V.erase u ∪ P) (hR : R = V.erase v ∪ P)
    (hThree : 3 ≤ bareContacts G R y) (hTwo : bareContacts G S y ≤ 2) :
    Bare G y u := by
  by_contra hNot
  have hSub : R.filter (Bare G y) ⊆ S.filter (Bare G y) := by
    intro z hz
    obtain ⟨hzR, hyz⟩ := mem_filter.mp hz
    apply mem_filter.mpr
    refine ⟨?_, hyz⟩
    rw [hR, mem_union] at hzR
    rw [hS, mem_union]
    rcases hzR with hzV | hzP
    · left
      apply mem_erase.mpr
      refine ⟨?_, (mem_erase.mp hzV).2⟩
      intro hzu
      subst z
      exact hNot hyz
    · exact Or.inr hzP
  have hh := card_le_card hSub
  change bareContacts G R y ≤ bareContacts G S y at hh
  omega

open Classical in
/-- A single leaf bare adjacent to a selected member of the common pair
must be omitted in both independent supports. The two supports then agree,
contradicting the three-versus-two contact bounds. -/
theorem five_leaf_same_pair_attached_leaf_impossible
    (V P S R : Finset (Fin n)) (u v y leaf p : Fin n)
    (hLeaf : leaf ∈ V) (hp : p ∈ P)
    (hS : S = V.erase u ∪ P) (hR : R = V.erase v ∪ P)
    (hSInd : G.IsIndepSet S) (hRInd : G.IsIndepSet R)
    (hEdge : Bare G leaf p)
    (hThree : 3 ≤ bareContacts G R y) (hTwo : bareContacts G S y ≤ 2) : False := by
  have hpS : p ∈ S := by rw [hS]; exact mem_union_right _ hp
  have hpR : p ∈ R := by rw [hR]; exact mem_union_right _ hp
  have hLeafNotS : leaf ∉ S := fun hh => hSInd hh hpS hEdge.1.ne hEdge.1
  have hLeafNotR : leaf ∉ R := fun hh => hRInd hh hpR hEdge.1.ne hEdge.1
  have hlu : leaf = u := by
    by_contra hh
    apply hLeafNotS
    rw [hS]
    exact mem_union_left _ (mem_erase.mpr ⟨hh, hLeaf⟩)
  have hlv : leaf = v := by
    by_contra hh
    apply hLeafNotR
    rw [hR]
    exact mem_union_left _ (mem_erase.mpr ⟨hh, hLeaf⟩)
  have huv : u = v := hlu.symm.trans hlv
  have hSame : S = R := by rw [hS, hR, huv]
  rw [← hSame] at hThree
  omega

open Classical in
/-- Three distinct centers cannot share the same five-leaf pair when every
leaf has at most one bare neighbor in the center class. This form asks only
for the two exact-receiver contact bounds needed in the argument. -/
theorem five_leaf_same_pair_three_centers_impossible
    (V P S Ry Rz C : Finset (Fin n)) (u vy vz y z : Fin n)
    (hyC : y ∈ C) (hzC : z ∈ C) (hyz : y ≠ z)
    (hS : S = V.erase u ∪ P) (hRy : Ry = V.erase vy ∪ P)
    (hRz : Rz = V.erase vz ∪ P) (hu : u ∈ V)
    (hY3 : 3 ≤ bareContacts G Ry y) (hY2 : bareContacts G S y ≤ 2)
    (hZ3 : 3 ≤ bareContacts G Rz z) (hZ2 : bareContacts G S z ≤ 2)
    (hUnique : ∀ w ∈ V, ∀ a ∈ C, ∀ b ∈ C,
      Bare G a w → Bare G b w → a = b) : False := by
  have hyu := five_leaf_same_pair_omitted_neighbor V P S Ry u vy y hS hRy hY3 hY2
  have hzu := five_leaf_same_pair_omitted_neighbor V P S Rz u vz z hS hRz hZ3 hZ2
  exact hyz (hUnique u hu y hyC z hzC hyu hzu)

end Erdos151.Order67
