import Order67ResidualRootTripleWidths

/-! Reuse a checked cut exclusion after relabeling the neighbors of the root. -/
namespace Erdos151.Order67.ResidualRootOrbit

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

def permCheck {d : Nat} (neighbors : Array Nat)
    (perm : Fin d → Fin d) : Bool :=
  decide (∀ i j : Fin d, perm i = perm j → i = j) &&
  decide (∀ i j : Fin d, residualRootAdj neighbors (perm i) (perm j) =
    residualRootAdj neighbors i j) &&
  decide (∀ i : Fin d, residualRootNeighborDegree d neighbors (perm i) =
    residualRootNeighborDegree d neighbors i)

/-- Decode a row permutation from the certificate's array of images. -/
def permutationOfArray {d : Nat} (images : Array Nat) (i : Fin d) : Fin d :=
  ⟨images[i.val]?.getD 0 % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- A listed permutation makes the actual widths agree with a witness on its selected rows. -/
def widthCovered (d : Nat) (perms : List (Fin d → Fin d)) (witnesses : List ResidualRootTripleWidthWitness)
    (actual : List Nat) : Bool :=
  witnesses.any fun (checked, rows, _) =>
    perms.any fun perm => rows.all fun i =>
      if hi : i < d then checked[i]?.getD 0 == actual[(perm ⟨i, hi⟩).val]?.getD 0 else false

private def widthRouteCheck (d : Nat) (perms : List (Fin d → Fin d))
    (witnesses : List ResidualRootTripleWidthWitness) (actual : List Nat) (route : Nat × Nat) : Bool :=
  match perms[route.1]?, witnesses[route.2]? with
  | some perm, some (checked, rows, _) => rows.all fun i =>
      if hi : i < d then checked[i]?.getD 0 == actual[(perm ⟨i, hi⟩).val]?.getD 0 else false
  | _, _ => false

private theorem width_route_check_sound {d : Nat} {perms : List (Fin d → Fin d)}
    {witnesses : List ResidualRootTripleWidthWitness} {actual : List Nat} {route : Nat × Nat}
    (h : widthRouteCheck d perms witnesses actual route = true) : widthCovered d perms witnesses actual = true := by
  cases hp : perms[route.1]? with
  | none => simp [widthRouteCheck, hp] at h
  | some perm =>
    cases hw : witnesses[route.2]? with
    | none => simp [widthRouteCheck, hp, hw] at h
    | some entry =>
      obtain ⟨checked, rows, triples⟩ := entry
      simp only [widthRouteCheck, hp, hw] at h
      apply List.any_eq_true.mpr
      exact ⟨(checked, rows, triples), List.mem_of_getElem? hw,
        List.any_eq_true.mpr ⟨perm, List.mem_of_getElem? hp, h⟩⟩

/-- Check the supplied permutation and witness index for every width profile. -/
def widthRoutesCovered (d : Nat) (perms : List (Fin d → Fin d)) (witnesses : List ResidualRootTripleWidthWitness) :
    List (List Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | actual :: rest, route :: routes =>
      widthRouteCheck d perms witnesses actual route && widthRoutesCovered d perms witnesses rest routes
  | _, _ => false

theorem width_routes_covered_of_mem {d : Nat} {perms : List (Fin d → Fin d)}
    {witnesses : List ResidualRootTripleWidthWitness} {actual : List Nat}
    {widths : List (List Nat)} {routes : List (Nat × Nat)}
    (h : widthRoutesCovered d perms witnesses widths routes = true) (hm : actual ∈ widths) :
    widthCovered d perms witnesses actual = true := by
  induction widths generalizing routes with
  | nil => simp at hm
  | cons first rest ih =>
    cases routes with
    | nil => simp [widthRoutesCovered] at h
    | cons route routes =>
      simp only [widthRoutesCovered, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hr
      · exact width_route_check_sound h.1
      · exact ih (routes := routes) h.2 hr

theorem covered_width_excluded_with_options {s d : Nat} {outside neighbors : Array Nat}
    {budget : Nat} {masks : Nat → Nat} {common touching : Nat} {options : Array (List Nat)}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hCols : ResidualRootTripleColumns s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hOptions : ResidualRootWidthOptionsValid s outside options)
    (perms : List (Fin d → Fin d)) (witnesses : List ResidualRootTripleWidthWitness)
    (hPerms : perms.all (permCheck neighbors) = true)
    (hCover : widthCovered d perms witnesses ((List.range d).map fun i => residualRootMaskCard s (masks i)) = true)
    (hChecked : residualRootTripleWidthWitnessCheckWithOptions s d neighbors common touching options
      witnesses = true) : False := by
  let actual := (List.range d).map fun i => residualRootMaskCard s (masks i)
  change widthCovered d perms witnesses actual = true at hCover
  obtain ⟨⟨widths, rows, triples⟩, hWitness, hSome⟩ := List.any_eq_true.mp hCover
  obtain ⟨perm, hPerm, hAgree⟩ := List.any_eq_true.mp hSome
  have hp := List.all_eq_true.mp hPerms perm hPerm
  simp only [permCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hInjective, hAdj⟩, hDegree⟩ := hp
  have hinj : Function.Injective perm := fun {_ _} h => hInjective _ _ h
  obtain ⟨⟨_, hCut'⟩, hCols'⟩ := residual_root_neighbor_permuted_cut model hCols perm hinj hAdj hDegree
  apply residual_root_covered_width_witnesses_exclude_with_options hCut' hCols' hTables hOptions
    witnesses _ hChecked
  apply List.any_eq_true.mpr
  refine ⟨(widths, rows, triples), hWitness, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hRow := List.all_eq_true.mp hAgree i hi
  have hid : i < d := by
    by_contra h
    simp [h] at hRow
  have hIndex := (perm ⟨i, hid⟩).isLt
  simpa [actual, hIndex, hid, permutedMasks] using hRow

end Erdos151.Order67.ResidualRootOrbit
