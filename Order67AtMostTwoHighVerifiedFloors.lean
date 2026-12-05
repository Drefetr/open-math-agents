import Order67NineAnchorVerifiedFloor
import Order67TenAnchorVerifiedFloor
import Order67ElevenAnchorVerifiedFloor
import Order67TwelveAnchorFloor
import Order67TenAnchorCross

/-! The at-most-two-high branch from the verified local packing floors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- An independent thirteen-set has effective bare-contact sum at least 95. -/
theorem effective_floor_at_independent_thirteen
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 13) :
    95 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  let P := privateGroup (G := G) I
  have hPrivate (a : Fin 67) (ha : a ∈ I) : (P a).card ≤ 1 := by
    apply bare_private_card_le_one_of_independent_thirteen hNo14 hI hSize ha
      (privateGroup_disjoint_anchors I a)
    intro p hp
    exact ⟨privateGroup_bare hp, fun j hj => privateGroup_pair_compatible j hj p hp⟩
  have hPrivateSum : (∑ a ∈ I, (P a).card) ≤ 13 := by
    have h := sum_le_sum (s := I) hPrivate
    simpa [hSize] using h
  have hCovered : ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 54 := by
    have hEq : (univ \ I).filter (fun x => bareContacts G I x ≠ 0) = univ \ I := by
      apply filter_eq_self.mpr
      intro x hx
      have hxI : x ∉ I := (mem_sdiff.mp hx).2
      obtain ⟨a, ha, hax⟩ := bare_contact_of_independent_thirteen hNo14 hI hSize hxI
      have hxa : Bare G x a :=
        ⟨hax.1.symm, fun ⟨w, hwx, hwa⟩ => hax.2 ⟨w, hwa, hwx⟩⟩
      have hPos : 0 < (I.filter (Bare G x)).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩⟩
      change 0 < bareContacts G I x at hPos
      omega
    rw [hEq]
    simp [card_sdiff, hSize]
  have hIdentity := effective_sum_add_bare_private_count (G := G) I
  rw [← privateGroup_card_sum, hCovered] at hIdentity
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) +
    (∑ a ∈ I, (P a).card) = 2 * 54 at hIdentity
  omega

open Classical in
/-- The bare neighborhood is independent, so every bare degree is at most
the ordinary independence number. -/
theorem bare_degree_le_independence_number (G : SimpleGraph (Fin 67)) (v : Fin 67) :
    bareDegree G v ≤ G.indepNum := by
  have h := (bareNeighbors_independent G univ v).card_le_indepNum
  simpa [bareDegree] using h

open Classical in
/-- Split the raw bare sum of an independent set into its low and high parts. -/
theorem independent_bare_sum_high_low_cap
    {G : SimpleGraph (Fin 67)} {I H : Finset (Fin 67)} {r : Nat}
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ I ∩ H, bareDegree G v ≤ r) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + r * (I ∩ H).card := by
  let S := I ∩ H
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2))
  have hHighSum : (∑ v ∈ S, bareDegree G v) ≤ r * S.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := S) (fun v hv => hHigh v hv))
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) +
    (∑ v ∈ S, bareDegree G v) = ∑ v ∈ I, bareDegree G v at hSplit
  rw [sdiff_inter_self_left] at hSplit
  dsimp [S] at hHighSum hSplit
  omega

open Classical in
/-- Every maximum independent set is ordinary local. -/
theorem ordinary_local_of_maximum_independent
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hMax : I.card = G.indepNum) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hBound := hJ.card_le_indepNum
  have hStepSize := hStep.size
  omega

open Classical in
/-- At ordinary independence nine, the verified nine-anchor floor rules
out a nine-set consisting only of low vertices. -/
theorem nine_independence_low_set_card_le_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hJ : G.IsIndepSet J) (hJLow : J ⊆ univ \ H) : J.card ≤ 8 := by
  have hMax := hJ.card_le_indepNum
  by_contra! hLarge
  have hSize : J.card = 9 := by omega
  have hLocal := ordinary_local_of_maximum_independent hJ (by omega)
  have hFloor := effective_floor_at_local_nine hG hNo14 hJ hLocal hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hCap : (∑ v ∈ J, bareDegree G v) ≤ 45 := by
    have h := sum_le_sum (s := J) (fun v hv => hLow v (mem_sdiff.mp (hJLow hv)).2)
    simpa [hSize] using h
  omega

open Classical in
/-- Given the predecessor lower bound on ordinary independence, at most two
vertices of bare degree at least six force a safe fourteen-set. -/
theorem safe_fourteen_of_at_most_two_highs_of_independence_nine
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hAlpha : 9 ≤ G.indepNum) (hHigh : highCount G ≤ 2) :
    ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S := by
  by_contra hNo
  have hNo14 : ∀ S, Safe G S → S.card ≤ 13 := by
    intro S hSafe
    by_contra! hLarge
    exact hNo ⟨S, by omega, hSafe⟩
  have hUpper : G.indepNum ≤ 13 := indepNum_le_thirteen_of_no_safe_fourteen hNo
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hH : H.card ≤ 2 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    have hNot : ¬ 6 ≤ bareDegree G v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    omega
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hInd : G.IsIndepSet I := hI.isIndepSet
  have hSize : I.card = G.indepNum := hI.card_eq
  have hLocal := ordinary_local_of_maximum_independent hInd hSize
  have hGrade (v : Fin 67) : bareDegree G v ≤ G.indepNum :=
    bare_degree_le_independence_number G v
  have hWidth : (I ∩ H).card ≤ 2 := (card_le_card inter_subset_right).trans hH
  have hPartition := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  have hCap := independent_bare_sum_high_low_cap hLow (r := G.indepNum)
    (I := I) (fun v _ => hGrade v)
  have hCases : G.indepNum = 9 ∨ G.indepNum = 10 ∨ G.indepNum = 11 ∨
      G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h9 | h10 | h11 | h12 | h13
  · have hI9 : I.card = 9 := by omega
    have hFloor := effective_floor_at_local_nine hG hNo14 hInd hLocal hI9
    by_cases hSmall : (I ∩ H).card ≤ 1
    · rw [h9] at hCap
      omega
    · have hTwo : (I ∩ H).card = 2 := by omega
      have hAllHigh : H ⊆ I := by
        have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro v hv
        have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
        exact (mem_inter.mp hv').1
      have hHighEight (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 := by
        let N := univ.filter (Bare G v)
        have hNLow : N ⊆ univ \ H := by
          intro w hw
          obtain ⟨_, hvw⟩ := mem_filter.mp hw
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          intro hwH
          exact hInd (mem_inter.mp hv).1 (hAllHigh hwH) hvw.1.ne hvw.1
        have hNInd : G.IsIndepSet N := bareNeighbors_independent G univ v
        have hN := nine_independence_low_set_card_le_eight hG hNo14 h9 hLow hNInd hNLow
        simpa [N, bareDegree] using hN
      have hCapEight := independent_bare_sum_high_low_cap hLow (r := 8) (I := I) hHighEight
      omega
  · have hI10 : I.card = 10 := by omega
    have hFloor := effective_floor_at_local_ten hG hNo14 hInd hLocal hI10
    rw [h10] at hCap
    omega
  · have hI11 : I.card = 11 := by omega
    have hFloor := effective_floor_at_local_eleven hG hNo14 hInd hLocal hI11
    rw [h11] at hCap
    omega
  · have hI12 : I.card = 12 := by omega
    have hFloor := effective_floor_at_local_twelve hG hNo14 hInd hLocal hI12
    rw [h12] at hCap
    omega
  · have hI13 : I.card = 13 := by omega
    have hFloor := effective_floor_at_independent_thirteen hNo14 hInd hI13
    rw [h13] at hCap
    omega

end Erdos151.Order67

#print axioms Erdos151.Order67.effective_floor_at_independent_thirteen
#print axioms Erdos151.Order67.safe_fourteen_of_at_most_two_highs_of_independence_nine
