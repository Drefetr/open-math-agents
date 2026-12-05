import Order67ElevenHighThirteenAfterNine

/-! Marked packing and the grade-ten cutoff after isolating eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Only other non-eight-spoke omissions can receive bare high crossings. -/
theorem Context.non_eight_spoke_isolated_marked_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    {u : Fin 67} (hu : u ∈ H \ I) (huNot : spokes G H u ≠ 8) :
    let A := H.filter (fun v => spokes G H v = 8)
    let K := I ∩ A
    let D := I ∩ (H \ A)
    let Y := (H \ I) \ A
    effective G I + bareContacts G (I \ H) u ≤
      5 * I.card + 3 * K.card + 2 * D.card + 2 + (Y.card - 1) * min 2 D.card := by
  let A := H.filter (fun v => spokes G H v = 8)
  let K := I ∩ A
  let D := I ∩ (H \ A)
  let Y := (H \ I) \ A
  let S := I ∩ H
  let U := (H \ I).erase u
  let Z := U \ A
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * K.card + 2 * D.card + 2 + (Y.card - 1) * min 2 D.card
  have huA : u ∉ A := fun h => huNot (mem_filter.mp h).2
  have huY : u ∈ Y := mem_sdiff.mpr ⟨hu, huA⟩
  have hZ : Z = Y.erase u := by
    ext v
    simp only [Z, U, Y, mem_sdiff, mem_erase]
    tauto
  have hZcard : Z.card = Y.card - 1 := by rw [hZ, card_erase_of_mem huY]
  have hKS : K ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hSD : S \ K = D := by
    ext v
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hParts := card_sdiff_add_card_eq_card hKS
  rw [hSD] at hParts
  have hLow := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hLow
  have hK : (∑ v ∈ K, spokes G H v) = 8 * K.card := by
    calc
      _ = ∑ _v ∈ K, (8 : Nat) := sum_congr rfl fun v hv => (mem_filter.mp (mem_inter.mp hv).2).2
      _ = _ := by simp [Nat.mul_comm]
  have hD : (∑ v ∈ D, spokes G H v) ≤ 7 * D.card := by
    have hEach (v : Fin 67) (hv : v ∈ D) : spokes G H v ≤ 7 := by
      obtain ⟨hvH, hvA⟩ := mem_sdiff.mp (mem_inter.mp hv).2
      have hCap := hSpokes v hvH
      have hNe : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
      omega
    simpa [Nat.mul_comm] using (sum_le_sum (s := D) hEach)
  have hSpokeSum := sum_sdiff (f := fun v => spokes G H v) hKS
  rw [hSD, hK] at hSpokeSum
  have hOnlyD (w : Fin 67) (hw : w ∈ H) : bareContacts G S w ≤ D.card := by
    apply card_le_card
    intro v hv
    obtain ⟨hvS, hwv⟩ := mem_filter.mp hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hvS
    refine mem_inter.mpr ⟨hvI, mem_sdiff.mpr ⟨hvH, ?_⟩⟩
    intro hvA
    have hv8 := (mem_filter.mp hvA).2
    have hvw : Bare G v w := ⟨hwv.1.symm, fun ⟨z, hzv, hzw⟩ => hwv.2 ⟨z, hzw, hzv⟩⟩
    exact hIsolated v hvH hv8 w hw hvw
  have hZero : (∑ v ∈ U \ Z, min 2 (bareContacts G S v)) = 0 := by
    apply sum_eq_zero
    intro v hv
    obtain ⟨hvU, hvZ⟩ := mem_sdiff.mp hv
    have hvA : v ∈ A := by
      by_contra h
      exact hvZ (mem_sdiff.mpr ⟨hvU, h⟩)
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hvA
    have hEmpty : S.filter (Bare G v) = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
      hIsolated v hvH hv8 w (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
    simp [bareContacts, hEmpty]
  have hSplit := sum_sdiff (f := fun v => min 2 (bareContacts G S v)) (show Z ⊆ U from sdiff_subset)
  rw [hZero, zero_add] at hSplit
  have hCross : (∑ v ∈ U, min 2 (bareContacts G S v)) ≤ (Y.card - 1) * min 2 D.card := by
    rw [← hSplit, ← hZcard]
    calc
      _ ≤ ∑ _v ∈ Z, min 2 D.card := sum_le_sum fun v hv =>
        min_le_min_left _ (hOnlyD v (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp hv).1)).1)
      _ = _ := by simp
  have hBalance :
      (∑ v ∈ U, (2 - bareContacts G S v)) + (∑ v ∈ U, min 2 (bareContacts G S v)) = 2 * U.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ U, (2 : Nat) := sum_congr rfl fun v _ => by omega
      _ = _ := by simp [Nat.mul_comm]
  have hUSize : U.card + 1 = (H \ I).card := by
    have hErase := card_erase_of_mem hu
    have hPos := card_pos.mpr ⟨u, hu⟩
    change U.card = (H \ I).card - 1 at hErase
    omega
  have hMarked := c.marked_spoke_budget hI hu
  change effective G I + bareContacts G (I \ H) u + (∑ v ∈ U, (2 - bareContacts G S v)) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
  omega

open Classical in
/-- Keep the actual selected spoke sum while charging omitted eight-spoke highs. -/
theorem Context.non_eight_spoke_isolated_spoke_sum_cap (c : Context G H)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    {u : Fin 67} (hu : u ∈ H \ I) (huNot : spokes G H u ≠ 8) :
    let A := H.filter (fun v => spokes G H v = 8)
    effective G I + bareContacts G (I \ H) u + 2 * (A.card - (I ∩ A).card) ≤
      5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card := by
  let A := H.filter (fun v => spokes G H v = 8)
  let S := I ∩ H
  let M := A \ I
  let U := (H \ I).erase u
  change effective G I + bareContacts G (I \ H) u + 2 * (A.card - (I ∩ A).card) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card
  have hSub : M ⊆ U := by
    intro v hv
    obtain ⟨hvA, hvI⟩ := mem_sdiff.mp hv
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hvA
    exact mem_erase.mpr ⟨fun h => huNot (h ▸ hv8), mem_sdiff.mpr ⟨hvH, hvI⟩⟩
  have hM : (∑ v ∈ M, (2 - bareContacts G S v)) = 2 * M.card := by
    calc
      _ = ∑ _v ∈ M, (2 : Nat) := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨hvH, hv8⟩ := mem_filter.mp (mem_sdiff.mp hv).1
        have hEmpty : S.filter (Bare G v) = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
          hIsolated v hvH hv8 w (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
        simp [bareContacts, hEmpty]
      _ = _ := by simp [Nat.mul_comm]
  have hCharge := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
    hSub (fun _ _ _ => Nat.zero_le _)
  rw [hM] at hCharge
  have hCount := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hCount
  change M.card + (I ∩ A).card = A.card at hCount
  have hMarked := c.marked_spoke_budget hI hu
  change effective G I + bareContacts G (I \ H) u + (∑ v ∈ U, (2 - bareContacts G S v)) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
  omega

open Classical in
/-- Charge two units for each omitted eight-spoke high at a non-eight-spoke center. -/
theorem Context.non_eight_spoke_isolated_linear_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    {u : Fin 67} (hu : u ∈ H \ I) (huNot : spokes G H u ≠ 8) :
    let A := H.filter (fun v => spokes G H v = 8)
    effective G I + bareContacts G (I \ H) u + 2 * A.card ≤
      5 * I.card + 22 + 3 * (I ∩ A).card := by
  let A := H.filter (fun v => spokes G H v = 8)
  let D := I ∩ (H \ A)
  let Y := (H \ I) \ A
  change effective G I + bareContacts G (I \ H) u + 2 * A.card ≤
    5 * I.card + 22 + 3 * (I ∩ A).card
  have hSharp := c.non_eight_spoke_isolated_marked_cap hSpokes hIsolated hI hu huNot
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * (I ∩ A).card + 2 * D.card + 2 + (Y.card - 1) * min 2 D.card at hSharp
  have hSmall := Nat.mul_le_mul_left (Y.card - 1) (min_le_left 2 D.card)
  have hOrder : (H \ A).card + A.card = 11 := by
    rw [card_sdiff_add_card_eq_card (show A ⊆ H from filter_subset _ _), c.eleven]
  have hSplit : (H \ A) \ I = Y := by
    ext v
    simp only [Y, mem_sdiff]
    tauto
  have hDsplit : (H \ A) ∩ I = D := inter_comm _ _
  have hY := card_sdiff_add_card_inter (H \ A) I
  rw [hSplit, hDsplit] at hY
  have hYpos : 0 < Y.card := card_pos.mpr ⟨u, mem_sdiff.mpr ⟨hu, fun h => huNot (mem_filter.mp h).2⟩⟩
  omega

open Classical in
/-- With at least two isolated eight-spoke highs, the grade-twelve spoke cap
and the centered bounds rule out every bare grade above ten. -/
theorem Context.twelve_bare_grade_le_ten_after_isolation (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hAtLeastTwo : 2 ≤ (H.filter (fun v => spokes G H v = 8)).card)
    (hGradeTwelve : ∀ v ∈ H, bareDegree G v = 12 →
      spokes G H v + 2 ≤ (H.filter (fun w => spokes G H w = 8)).card)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 10 := by
  let A := H.filter (fun v => spokes G H v = 8)
  let B := univ.filter (Bare G u)
  have hB : B.card = bareDegree G u := rfl
  by_contra! hLarge
  have hBound := bare_degree_le_independence_number G u
  have hGradeSplit := bare_grade_spoke_split (G := G) (H := H) u
  have huNot : spokes G H u ≠ 8 := by
    intro hu8
    have hEmpty : H.filter (Bare G u) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
      hIsolated u hu hu8 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
    omega
  have huA : u ∉ A := fun h => huNot (mem_filter.mp h).2
  have hOldNonEight (v : Fin 67) (hv : v ∈ B) : v ∉ A := by
    intro hvA
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hvA
    have huv := (mem_filter.mp hv).2
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    exact hIsolated v hvH hv8 u hu hvu
  have hSupport : H.filter (Bare G u) ⊆ (H \ A).erase u := by
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _, huv⟩
    exact mem_erase.mpr ⟨huv.1.ne.symm, mem_sdiff.mpr ⟨hvH, hOldNonEight v hvB⟩⟩
  have hAin : A ⊆ H := filter_subset _ _
  have huRest : u ∈ H \ A := mem_sdiff.mpr ⟨hu, huA⟩
  have hHighCap := card_le_card hSupport
  rw [card_erase_of_mem huRest, card_sdiff_of_subset hAin, c.eleven] at hHighCap
  change bareContacts G H u ≤ 11 - A.card - 1 at hHighCap
  have hAmax : A.card ≤ 10 := by
    have hRestPos := card_pos.mpr ⟨u, huRest⟩
    rw [card_sdiff_of_subset hAin, c.eleven] at hRestPos
    omega
  have hGrade : bareDegree G u = 11 := by
    by_contra hNot11
    have hTwelve : bareDegree G u = 12 := by omega
    have hSpokesTwelve := hGradeTwelve u hu hTwelve
    change spokes G H u + 2 ≤ A.card at hSpokesTwelve
    omega
  have hCenterSpokes : A.card + 1 ≤ spokes G H u := by omega
  have hAmin : 2 ≤ A.card := hAtLeastTwo
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  have hNewEights : I ∩ A ⊆ I \ B := by
    intro v hv
    obtain ⟨hvI, hvA⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨hvI, fun hvB => hOldNonEight v hvB hvA⟩
  have hCount := (card_le_card hNewEights).trans hBounds.2.2
  have hMark := c.non_eight_spoke_isolated_linear_cap hSpokes hIsolated hI (mem_sdiff.mpr ⟨hu, huI⟩) huNot
  change effective G I + bareContacts G (I \ H) u + 2 * A.card ≤
    5 * I.card + 22 + 3 * (I ∩ A).card at hMark
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h <;> simp [rankFloor, h] at hFloor <;> omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.non_eight_spoke_isolated_marked_cap
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.non_eight_spoke_isolated_spoke_sum_cap
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.non_eight_spoke_isolated_linear_cap
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_bare_grade_le_ten_after_isolation
