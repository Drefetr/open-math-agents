import Order67ThirteenHighTenTriangleCode
import Order67TriangleFreeAtlasCoverage

/-! Finite support certificates for the remaining two ten-hub atlas shapes. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph

abbrev Shape445363 : SimpleGraph (Fin 13) :=
  graphOfTriangleCode 13 0x00fc09858438ca100000

abbrev Shape477713 : SimpleGraph (Fin 13) :=
  graphOfTriangleCode 13 0x00fe22914132ca100000

def highNeighbors (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (i : Fin 13) : Finset (Fin 13) :=
  Finset.univ.filter (F.Adj i)

def pairPool (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (x : Fin 13) : Finset (Fin 13) :=
  Finset.univ \ insert x
    (highNeighbors F x ∪ (highNeighbors F x).biUnion (highNeighbors F))

private def gradeCap (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (i : Fin 13) : ℕ :=
  if (highNeighbors F i).card < 5 then 9 else 10

def excess (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (x : Fin 13) (T : Finset (Fin 13)) : ℕ :=
  ∑ z ∈ Finset.univ \ insert x T, ((T.filter (F.Adj z)).card - 2)

private def support445ABE : Finset (Fin 13) := {7,9,10,11,12}
private def support445CDF : Finset (Fin 13) := {6,8,10,11,12}
private def support477ACE : Finset (Fin 13) := {7,8,9,11,12}
private def support477BDF : Finset (Fin 13) := {6,8,9,10,12}
private def support445K : Finset (Fin 13) := {2,3,5,9,11}
private def support445L : Finset (Fin 13) := {0,1,4,8,10}
private def support477I : Finset (Fin 13) := {2,3,5,7,9}
private def support477J : Finset (Fin 13) := {0,1,4,6,8}
private def support445Alternate : Finset (Fin 13) := {8,9,10,11,12}

private theorem support445ABE_independent : AtlasIndependentMask Shape445363 support445ABE := by
  simp [AtlasIndependentMask,support445ABE,Shape445363,graphOfTriangleCode,rowOffset] <;> decide

private theorem support445CDF_independent : AtlasIndependentMask Shape445363 support445CDF := by
  simp [AtlasIndependentMask,support445CDF,Shape445363,graphOfTriangleCode,rowOffset] <;> decide

private theorem support477ACE_independent : AtlasIndependentMask Shape477713 support477ACE := by
  simp [AtlasIndependentMask,support477ACE,Shape477713,graphOfTriangleCode,rowOffset] <;> decide

private theorem support477BDF_independent : AtlasIndependentMask Shape477713 support477BDF := by
  simp [AtlasIndependentMask,support477BDF,Shape477713,graphOfTriangleCode,rowOffset] <;> decide

private theorem support445K_independent : AtlasIndependentMask Shape445363 support445K := by
  simp [AtlasIndependentMask,support445K,Shape445363,graphOfTriangleCode,rowOffset] <;> decide

private theorem support445L_independent : AtlasIndependentMask Shape445363 support445L := by
  simp [AtlasIndependentMask,support445L,Shape445363,graphOfTriangleCode,rowOffset] <;> decide

private theorem support477I_independent : AtlasIndependentMask Shape477713 support477I := by
  simp [AtlasIndependentMask,support477I,Shape477713,graphOfTriangleCode,rowOffset] <;> decide

private theorem support477J_independent : AtlasIndependentMask Shape477713 support477J := by
  simp [AtlasIndependentMask,support477J,Shape477713,graphOfTriangleCode,rowOffset] <;> decide

theorem support445ABE_geometry :
    support445ABE.card = 5 ∧
    highNeighbors Shape445363 0 ⊆ support445ABE ∧
    AtlasIndependentMask Shape445363 support445ABE ∧
    excess Shape445363 0 support445ABE = 2 := by
  classical
  refine ⟨by decide, by decide, support445ABE_independent, by decide⟩

theorem support445CDF_geometry :
    support445CDF.card = 5 ∧
    highNeighbors Shape445363 2 ⊆ support445CDF ∧
    AtlasIndependentMask Shape445363 support445CDF ∧
    excess Shape445363 2 support445CDF = 2 := by
  classical
  refine ⟨by decide, by decide, support445CDF_independent, by decide⟩

theorem support477ACE_geometry :
    support477ACE.card = 5 ∧
    highNeighbors Shape477713 0 ⊆ support477ACE ∧
    AtlasIndependentMask Shape477713 support477ACE ∧
    excess Shape477713 0 support477ACE = 2 := by
  classical
  refine ⟨by decide, by decide, support477ACE_independent, by decide⟩

theorem support477BDF_geometry :
    support477BDF.card = 5 ∧
    highNeighbors Shape477713 1 ⊆ support477BDF ∧
    AtlasIndependentMask Shape477713 support477BDF ∧
    excess Shape477713 1 support477BDF = 2 := by
  classical
  refine ⟨by decide, by decide, support477BDF_independent, by decide⟩

theorem support445K_geometry :
    support445K.card = 5 ∧
    highNeighbors Shape445363 10 ⊆ support445K ∧
    AtlasIndependentMask Shape445363 support445K ∧
    excess Shape445363 10 support445K = 1 := by
  classical
  refine ⟨by decide, by decide, support445K_independent, by decide⟩

theorem support445L_geometry :
    support445L.card = 5 ∧
    highNeighbors Shape445363 11 ⊆ support445L ∧
    AtlasIndependentMask Shape445363 support445L ∧
    excess Shape445363 11 support445L = 1 := by
  classical
  refine ⟨by decide, by decide, support445L_independent, by decide⟩

theorem support477I_geometry :
    support477I.card = 5 ∧
    highNeighbors Shape477713 8 ⊆ support477I ∧
    AtlasIndependentMask Shape477713 support477I ∧
    excess Shape477713 8 support477I = 1 := by
  classical
  refine ⟨by decide, by decide, support477I_independent, by decide⟩

theorem support477J_geometry :
    support477J.card = 5 ∧
    highNeighbors Shape477713 9 ⊆ support477J ∧
    AtlasIndependentMask Shape477713 support477J ∧
    excess Shape477713 9 support477J = 1 := by
  classical
  refine ⟨by decide, by decide, support477J_independent, by decide⟩

theorem grade_cap_sum445ABE : (∑ i ∈ support445ABE, gradeCap Shape445363 i) = 46 := by decide
theorem grade_cap_sum445CDF : (∑ i ∈ support445CDF, gradeCap Shape445363 i) = 46 := by decide
theorem grade_cap_sum477ACE : (∑ i ∈ support477ACE, gradeCap Shape477713 i) = 46 := by decide
theorem grade_cap_sum477BDF : (∑ i ∈ support477BDF, gradeCap Shape477713 i) = 46 := by decide
theorem grade_cap_sum445K : (∑ i ∈ support445K, gradeCap Shape445363 i) = 45 := by decide
theorem grade_cap_sum445L : (∑ i ∈ support445L, gradeCap Shape445363 i) = 45 := by decide
theorem grade_cap_sum477I : (∑ i ∈ support477I, gradeCap Shape477713 i) = 45 := by decide
theorem grade_cap_sum477J : (∑ i ∈ support477J, gradeCap Shape477713 i) = 45 := by decide

theorem pair_pool_445_A : pairPool Shape445363 0 = {7,8,10} := by decide
theorem pair_pool_445_B : pairPool Shape445363 1 = {7,8,10} := by decide
theorem pair_pool_445_E : pairPool Shape445363 4 = {9,10} := by decide
theorem pair_pool_445_C : pairPool Shape445363 2 = {6,9,11} := by decide
theorem pair_pool_445_D : pairPool Shape445363 3 = {6,9,11} := by decide
theorem pair_pool_445_F : pairPool Shape445363 5 = {8,11} := by decide
theorem pair_pool_477_A : pairPool Shape477713 0 = {7,8} := by decide
theorem pair_pool_477_B : pairPool Shape477713 1 = {6,8} := by decide
theorem pair_pool_477_C : pairPool Shape477713 2 = {7,9} := by decide
theorem pair_pool_477_D : pairPool Shape477713 3 = {6,9} := by decide
theorem pair_pool_477_E : pairPool Shape477713 4 = {8,11} := by decide
theorem pair_pool_477_F : pairPool Shape477713 5 = {9,10} := by decide

theorem selected_support445_A :
    highNeighbors Shape445363 0 ∪ {7,10} = support445ABE := by decide
theorem selected_support445_B :
    highNeighbors Shape445363 1 ∪ {7,10} = support445ABE := by decide
theorem selected_support445_E :
    highNeighbors Shape445363 4 ∪ {9,10} = support445ABE := by decide
theorem selected_support445_C :
    highNeighbors Shape445363 2 ∪ {6,11} = support445CDF := by decide
theorem selected_support445_D :
    highNeighbors Shape445363 3 ∪ {6,11} = support445CDF := by decide
theorem selected_support445_F :
    highNeighbors Shape445363 5 ∪ {8,11} = support445CDF := by decide
theorem selected_support477_A :
    highNeighbors Shape477713 0 ∪ {7,8} = support477ACE := by decide
theorem selected_support477_C :
    highNeighbors Shape477713 2 ∪ {7,9} = support477ACE := by decide
theorem selected_support477_E :
    highNeighbors Shape477713 4 ∪ {8,11} = support477ACE := by decide
theorem selected_support477_B :
    highNeighbors Shape477713 1 ∪ {6,8} = support477BDF := by decide
theorem selected_support477_D :
    highNeighbors Shape477713 3 ∪ {6,9} = support477BDF := by decide
theorem selected_support477_F :
    highNeighbors Shape477713 5 ∪ {9,10} = support477BDF := by decide

theorem support445A_three_outside_witnesses :
    ({1,2,3} : Finset (Fin 13)) ⊆ Finset.univ \ insert 0 support445Alternate ∧
      ∀ z ∈ ({1,2,3} : Finset (Fin 13)),
        (support445Alternate.filter (Shape445363.Adj z)).card = 3 := by
  decide

theorem support445A_outside_excess :
    excess Shape445363 0 support445Alternate = 3 := by decide
theorem support445B_outside_excess :
    excess Shape445363 1 support445Alternate = 3 := by decide
theorem support445C_outside_excess :
    excess Shape445363 2 support445Alternate = 3 := by decide
theorem support445D_outside_excess :
    excess Shape445363 3 support445Alternate = 3 := by decide

theorem pair_profile_445_A (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 0) (hb : b ∈ pairPool Shape445363 0)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 0
      (highNeighbors Shape445363 0 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2) :
    insert a ({b} : Finset (Fin 13)) = {7,10} := by
  revert a b
  decide

theorem pair_profile_445_B (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 1) (hb : b ∈ pairPool Shape445363 1)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 1
      (highNeighbors Shape445363 1 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2) :
    insert a ({b} : Finset (Fin 13)) = {7,10} := by
  revert a b
  decide

theorem pair_options_445_A (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 0) (hb : b ∈ pairPool Shape445363 0)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 0
      (highNeighbors Shape445363 0 ∪ insert a ({b} : Finset (Fin 13))) ≤ 3) :
    insert a ({b} : Finset (Fin 13)) = {7,10} ∨
      insert a ({b} : Finset (Fin 13)) = {8,10} := by
  revert a b
  decide

theorem pair_options_445_B (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 1) (hb : b ∈ pairPool Shape445363 1)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 1
      (highNeighbors Shape445363 1 ∪ insert a ({b} : Finset (Fin 13))) ≤ 3) :
    insert a ({b} : Finset (Fin 13)) = {7,10} ∨
      insert a ({b} : Finset (Fin 13)) = {8,10} := by
  revert a b
  decide

theorem pair_profile_445_C (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 2) (hb : b ∈ pairPool Shape445363 2)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 2
      (highNeighbors Shape445363 2 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2) :
    insert a ({b} : Finset (Fin 13)) = {6,11} := by
  revert a b
  decide

theorem pair_profile_445_D (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 3) (hb : b ∈ pairPool Shape445363 3)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 3
      (highNeighbors Shape445363 3 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2) :
    insert a ({b} : Finset (Fin 13)) = {6,11} := by
  revert a b
  decide

theorem pair_options_445_C (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 2) (hb : b ∈ pairPool Shape445363 2)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 2
      (highNeighbors Shape445363 2 ∪ insert a ({b} : Finset (Fin 13))) ≤ 3) :
    insert a ({b} : Finset (Fin 13)) = {6,11} ∨
      insert a ({b} : Finset (Fin 13)) = {9,11} := by
  revert a b
  decide

theorem pair_options_445_D (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 3) (hb : b ∈ pairPool Shape445363 3)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b)
    (hExcess : excess Shape445363 3
      (highNeighbors Shape445363 3 ∪ insert a ({b} : Finset (Fin 13))) ≤ 3) :
    insert a ({b} : Finset (Fin 13)) = {6,11} ∨
      insert a ({b} : Finset (Fin 13)) = {9,11} := by
  revert a b
  decide

theorem pair_profile_477_A (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 0) (hb : b ∈ pairPool Shape477713 0)
    (hab : a ≠ b) (hNoEdge : ¬ Shape477713.Adj a b)
    (hExcess : excess Shape477713 0
      (highNeighbors Shape477713 0 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2) :
    insert a ({b} : Finset (Fin 13)) = {7,8} := by
  revert a b
  decide

theorem pair_profile_477_B (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 1) (hb : b ∈ pairPool Shape477713 1)
    (hab : a ≠ b) (hNoEdge : ¬ Shape477713.Adj a b)
    (hExcess : excess Shape477713 1
      (highNeighbors Shape477713 1 ∪ insert a ({b} : Finset (Fin 13))) ≤ 2) :
    insert a ({b} : Finset (Fin 13)) = {6,8} := by
  revert a b
  decide

theorem pair_profile_445_E (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 4) (hb : b ∈ pairPool Shape445363 4)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b) :
    insert a ({b} : Finset (Fin 13)) = {9,10} := by
  revert a b
  decide

theorem pair_profile_445_F (a b : Fin 13)
    (ha : a ∈ pairPool Shape445363 5) (hb : b ∈ pairPool Shape445363 5)
    (hab : a ≠ b) (hNoEdge : ¬ Shape445363.Adj a b) :
    insert a ({b} : Finset (Fin 13)) = {8,11} := by
  revert a b
  decide

theorem pair_profile_477_C (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 2) (hb : b ∈ pairPool Shape477713 2)
    (hab : a ≠ b) (hNoEdge : ¬ Shape477713.Adj a b) :
    insert a ({b} : Finset (Fin 13)) = {7,9} := by
  revert a b
  decide

theorem pair_profile_477_D (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 3) (hb : b ∈ pairPool Shape477713 3)
    (hab : a ≠ b) (hNoEdge : ¬ Shape477713.Adj a b) :
    insert a ({b} : Finset (Fin 13)) = {6,9} := by
  revert a b
  decide

theorem pair_profile_477_E (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 4) (hb : b ∈ pairPool Shape477713 4)
    (hab : a ≠ b) (hNoEdge : ¬ Shape477713.Adj a b) :
    insert a ({b} : Finset (Fin 13)) = {8,11} := by
  revert a b
  decide

theorem pair_profile_477_F (a b : Fin 13)
    (ha : a ∈ pairPool Shape477713 5) (hb : b ∈ pairPool Shape477713 5)
    (hab : a ≠ b) (hNoEdge : ¬ Shape477713.Adj a b) :
    insert a ({b} : Finset (Fin 13)) = {9,10} := by
  revert a b
  decide

#print axioms support445ABE_geometry
#print axioms support477ACE_geometry
#print axioms pair_profile_445_A
#print axioms pair_profile_445_B
#print axioms pair_profile_445_C
#print axioms pair_profile_445_D
#print axioms pair_profile_477_A
#print axioms pair_profile_477_B
#print axioms pair_profile_445_E
#print axioms pair_profile_445_F
#print axioms pair_profile_477_C
#print axioms pair_profile_477_D
#print axioms pair_profile_477_E
#print axioms pair_profile_477_F

end Erdos151.Order67.RankTenJoint
