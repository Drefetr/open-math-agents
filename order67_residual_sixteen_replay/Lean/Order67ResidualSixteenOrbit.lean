import Order67ResidualSixteenBoundedCut

/-! A checked row search can be transported along an automorphism of the
neighbor graph. Only the selected profile widths have to agree. -/
namespace Erdos151.Order67

private theorem residual_root_adj_swap (rows : Array Nat) (i j : Nat) :
    residualRootAdj rows i j = residualRootAdj rows j i := by
  simp only [residualRootAdj]
  rw [bne_comm (a := i) (b := j), Bool.or_comm]

private theorem residual_root_triple_cover_unordered {s d : Nat}
    {neighbors : Array Nat} {masks : Nat → Nat}
    (cover : ResidualRootTripleColumns s d neighbors masks)
    (a b c : Fin d) (z : Fin s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : residualRootAdj neighbors a b = false)
    (hAC : residualRootAdj neighbors a c = false)
    (hBC : residualRootAdj neighbors b c = false) :
    ((masks a.val).testBit z.val || (masks b.val).testBit z.val ||
      (masks c.val).testBit z.val) = true := by
  have habVal : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hacVal : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hbcVal : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hBA := (residual_root_adj_swap neighbors b a).trans hAB
  have hCA := (residual_root_adj_swap neighbors c a).trans hAC
  have hCB := (residual_root_adj_swap neighbors c b).trans hBC
  by_cases hab' : a < b
  · by_cases hbc' : b < c
    · exact cover a b c z hab' hbc' hAB hAC hBC
    · by_cases hac' : a < c
      · simpa only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using
          cover a c b z hac' (by omega) hAC hAB hCB
      · simpa only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using
          cover c a b z (by omega) hab' hCA hCB hAB
  · by_cases hac' : a < c
    · simpa only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using
        cover b a c z (by omega) hac' hBA hBC hAC
    · by_cases hbc' : b < c
      · simpa only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using
          cover b c a z hbc' (by omega) hBC hBA hCA
      · simpa only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using
          cover c b a z (by omega) (by omega) hCB hCA hBA

private def permutedMasks {d : Nat} (perm : Fin d → Fin d) (masks : Nat → Nat) (i : Nat) : Nat :=
  if hi : i < d then masks (perm ⟨i, hi⟩).val else 0

-- The search uses row, pair and triple constraints, so the transported
-- model may use its own crossing sum as its budget.
private theorem residual_root_neighbor_permuted_cut {s d : Nat}
    {outside neighbors : Array Nat} {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (cover : ResidualRootTripleColumns s d neighbors masks)
    (perm : Fin d → Fin d) (hInjective : Function.Injective perm)
    (hAdj : ∀ i j : Fin d, residualRootAdj neighbors (perm i) (perm j) = residualRootAdj neighbors i j)
    (hDegree : ∀ i : Fin d,
      residualRootNeighborDegree d neighbors (perm i) = residualRootNeighborDegree d neighbors i) :
    (∃ newBudget, ResidualRootCutModel s d outside neighbors newBudget (permutedMasks perm masks)) ∧
      ResidualRootTripleColumns s d neighbors (permutedMasks perm masks) := by
  let newMasks := permutedMasks perm masks
  have newMaskAt (i : Fin d) : newMasks i.val = masks (perm i).val := by
    simp [newMasks, permutedMasks, i.isLt]
  let newBudget := ((List.range d).map fun i => residualRootMaskCard s (newMasks i)).sum
  have model' : ResidualRootCutModel s d outside neighbors newBudget newMasks := by
    refine ⟨?_, ?_, ?_, le_rfl⟩
    · intro i hi
      rw [newMaskAt ⟨i, hi⟩]
      exact model.maskBound _ (perm ⟨i, hi⟩).isLt
    · intro i hi
      let x : Fin d := ⟨i, hi⟩
      have h := model.rowsOK (perm x) (perm x).isLt
      rw [newMaskAt x]
      simpa only [residualRootRowCheck, hDegree x] using h
    · intro i j hi hj hne
      let x : Fin d := ⟨i, hi⟩
      let y : Fin d := ⟨j, hj⟩
      have hne' : (perm x).val ≠ (perm y).val := by
        intro he
        exact hne (congrArg Fin.val (hInjective (Fin.ext he)))
      have h := model.pairsOK (perm x) (perm y) (perm x).isLt (perm y).isLt hne'
      rw [newMaskAt x, newMaskAt y]
      simpa only [residualRootPairCheck, hAdj x y] using h
  have cover' : ResidualRootTripleColumns s d neighbors newMasks := by
    intro i j k z hij hjk hIJ hIK hJK
    rw [newMaskAt i, newMaskAt j, newMaskAt k]
    exact residual_root_triple_cover_unordered cover (perm i) (perm j) (perm k) z
      (fun he => (ne_of_lt hij) (hInjective he))
      (fun he => (ne_of_lt (hij.trans hjk)) (hInjective he))
      (fun he => (ne_of_lt hjk) (hInjective he))
      ((hAdj i j).trans hIJ) ((hAdj i k).trans hIK) ((hAdj j k).trans hJK)
  exact ⟨⟨newBudget, model'⟩, cover'⟩

/-- Every candidate has a listed witness and a listed relabeling agreeing at
the witness's selected rows. No completeness of the relabeling list is needed. -/
def residualSixteenOrbitWidthsCovered (outside neighbors : Array Nat)
    (perms : List (Fin 7 → Fin 7)) (witnesses : List ResidualRootTripleWidthWitness) : Bool :=
  (residualRootBoundedWidthCandidates 8 7 neighbors
    (residualRootEdgeBudget 8 7 outside neighbors 59)).all fun actual =>
      witnesses.any fun (checked, rows, _) =>
        perms.any fun perm => rows.all fun i =>
          if hi : i < 7 then checked[i]?.getD 0 == actual[(perm ⟨i, hi⟩).val]?.getD 0 else false

def residualRootNeighborPermCheck {d : Nat} (neighbors : Array Nat)
    (perm : Fin d → Fin d) : Bool :=
  decide (∀ i j : Fin d, perm i = perm j → i = j) &&
  decide (∀ i j : Fin d, residualRootAdj neighbors (perm i) (perm j) =
    residualRootAdj neighbors i j) &&
  decide (∀ i : Fin d, residualRootNeighborDegree d neighbors (perm i) =
    residualRootNeighborDegree d neighbors i)

private theorem residual_sixteen_covered_orbit_widths_elim {outside neighbors : Array Nat}
    {masks : Nat → Nat}
    (model : ResidualSixteenCutModel outside neighbors masks)
    (perms : List (Fin 7 → Fin 7)) (witnesses : List ResidualRootTripleWidthWitness)
    (hPerms : perms.all (residualRootNeighborPermCheck neighbors) = true)
    (hCover : residualSixteenOrbitWidthsCovered outside neighbors perms witnesses = true)
    (exclude : ∀ w ∈ witnesses, ∀ {budget' : Nat} {masks' : Nat → Nat},
      ResidualRootCutModel 8 7 outside neighbors budget' masks' →
      ResidualRootTripleColumns 8 7 neighbors masks' →
      residualRootTripleWidthCovered
        ((List.range 7).map fun i => residualRootMaskCard 8 (masks' i)) [w] = true → False) :
    False := by
  let actual := (List.range 7).map fun i => residualRootMaskCard 8 (masks i)
  have hMem := residual_root_model_bounded_widths_mem model.cut model.pairWidth model.rowUpper
  have hActual := List.all_eq_true.mp hCover actual hMem
  obtain ⟨⟨widths, rows, triples⟩, hWitness, hSome⟩ := List.any_eq_true.mp hActual
  obtain ⟨perm, hPerm, hAgree⟩ := List.any_eq_true.mp hSome
  have hp := List.all_eq_true.mp hPerms perm hPerm
  simp only [residualRootNeighborPermCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hInjective, hAdj⟩, hDegree⟩ := hp
  have hinj : Function.Injective perm := fun {_ _} h => hInjective _ _ h
  obtain ⟨⟨_, hCut'⟩, hColumns'⟩ :=
    residual_root_neighbor_permuted_cut model.cut model.columnTriples perm hinj hAdj hDegree
  apply exclude (widths, rows, triples) hWitness hCut' hColumns'
  simp only [residualRootTripleWidthCovered, List.any_cons, List.any_nil, Bool.or_false]
  apply List.all_eq_true.mpr
  intro i hi
  have hid : i < 7 := by
    by_contra h
    have hRow := List.all_eq_true.mp hAgree i hi
    simp [h] at hRow
  have hRow := List.all_eq_true.mp hAgree i hi
  have hIndex := (perm ⟨i, hid⟩).isLt
  simpa [actual, hIndex, hid, permutedMasks] using hRow

theorem residual_sixteen_covered_orbit_widths_excluded {outside neighbors : Array Nat}
    {masks : Nat → Nat} {common touching : Nat}
    (model : ResidualSixteenCutModel outside neighbors masks)
    (tables : ResidualRootPackedTablesValid 8 outside common touching)
    (perms : List (Fin 7 → Fin 7)) (witnesses : List ResidualRootTripleWidthWitness)
    (hPerms : perms.all (residualRootNeighborPermCheck neighbors) = true)
    (hCover : residualSixteenOrbitWidthsCovered outside neighbors perms witnesses = true)
    (hCheck : residualRootTripleWidthWitnessCheck 8 7 outside neighbors common touching witnesses = true) :
    False := by
  apply residual_sixteen_covered_orbit_widths_elim model perms witnesses hPerms hCover
  intro w hw _ _ hCut hColumns hSame
  have hOne : residualRootTripleWidthWitnessCheck 8 7 outside neighbors common touching [w] = true := by
    apply List.all_eq_true.mpr
    intro w' hw'
    obtain rfl := List.mem_singleton.mp hw'
    exact List.all_eq_true.mp hCheck _ hw
  exact residual_root_covered_width_witnesses_exclude hCut hColumns tables [w] hSame hOne

theorem residual_sixteen_covered_orbit_widths_excluded_with_options {outside neighbors : Array Nat}
    {masks : Nat → Nat} {common touching : Nat} {options : Array (List Nat)}
    (model : ResidualSixteenCutModel outside neighbors masks)
    (tables : ResidualRootPackedTablesValid 8 outside common touching)
    (hOptions : ResidualRootWidthOptionsValid 8 outside options)
    (perms : List (Fin 7 → Fin 7)) (witnesses : List ResidualRootTripleWidthWitness)
    (hPerms : perms.all (residualRootNeighborPermCheck neighbors) = true)
    (hCover : residualSixteenOrbitWidthsCovered outside neighbors perms witnesses = true)
    (hCheck : residualRootTripleWidthWitnessCheckWithOptions 8 7 neighbors common touching options
      witnesses = true) : False := by
  apply residual_sixteen_covered_orbit_widths_elim model perms witnesses hPerms hCover
  intro w hw _ _ hCut hColumns hSame
  have hOne : residualRootTripleWidthWitnessCheckWithOptions 8 7 neighbors common touching options
      [w] = true := by
    apply List.all_eq_true.mpr
    intro w' hw'
    obtain rfl := List.mem_singleton.mp hw'
    exact List.all_eq_true.mp hCheck _ hw
  exact residual_root_covered_width_witnesses_exclude_with_options hCut hColumns tables hOptions [w] hSame hOne

end Erdos151.Order67
