import Order67ResidualRootGraph
import Order67ResidualTwelveExactAtlasTwentySevenPhysical
import Order67ResidualTwelveExactAtlasTwentySevenKernelSearch

/-! Check rooted permutation routes and their physical graph-to-search lift. -/

/- Reindex both sides of a rooted crossing graph using checked permutations. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Decode the image of one vertex in a finite side. -/
def residualRootRelabelIndex {k : Nat} (images : Array Nat) (i : Fin k) : Fin k :=
  ResidualTwelveTwentySeven.imageIndex images i

/-- Check that the numeric image list gives a side graph automorphism. -/
def residualRootRelabelCheck (k : Nat) (rows images : Array Nat) : Bool :=
  let p := residualRootRelabelIndex (k := k) images
  decide (∀ i j, p i = p j → i = j) &&
    decide (∀ i j, residualRootAdj rows (p i) (p j) = residualRootAdj rows i j)

/-- A new row and column read their declared images in the old cut. -/
def residualRootRelabelMasks {s d : Nat} (pS : Fin s → Fin s) (pN : Fin d → Fin d)
    (masks : Nat → Nat) (i : Nat) : Nat :=
  ResidualTwelveTwentySeven.readPermutedMask pS pN masks i

theorem residual_root_relabel_mask_bit {s d : Nat} (pS : Fin s → Fin s) (pN : Fin d → Fin d)
    (masks : Nat → Nat) (i : Fin d) (j : Fin s) :
    (residualRootRelabelMasks pS pN masks i.val).testBit j.val = (masks (pN i).val).testBit (pS j).val := by
  simp only [residualRootRelabelMasks, ResidualTwelveTwentySeven.readPermutedMask,
    i.isLt, dif_pos, Fin.eta, BitVec.testBit_toNat,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [j.isLt]

private def residualRootRelabelIso {s d : Nat} (outside neighbors : Array Nat) (masks : Nat → Nat)
    (eS : Equiv.Perm (Fin s)) (eN : Equiv.Perm (Fin d))
    (hS : ∀ i j, (atlasGraphOfRows outside)ᶜ.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hN : ∀ i j, (atlasGraphOfRows neighbors).Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j) :
    residualRootGraph s d outside neighbors (residualRootRelabelMasks eS eN masks) ≃g
      residualRootGraph s d outside neighbors masks := by
  let e := Equiv.optionCongr (Equiv.sumCongr eN eS)
  refine ⟨e, ?_⟩
  intro a b
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some t => cases t <;> rfl
  | some t =>
      cases b with
      | none => cases t <;> rfl
      | some u =>
          cases t with
          | inl i =>
              cases u with
              | inl j => exact hN i j
              | inr j =>
                  change (masks (eN i).val).testBit (eS j).val = true ↔
                    (residualRootRelabelMasks eS eN masks i.val).testBit j.val = true
                  rw [residual_root_relabel_mask_bit eS eN masks i j]
          | inr j =>
              cases u with
              | inl i =>
                  change (masks (eN i).val).testBit (eS j).val = true ↔
                    (residualRootRelabelMasks eS eN masks i.val).testBit j.val = true
                  rw [residual_root_relabel_mask_bit eS eN masks i j]
              | inr k => exact hS j k

/-- Every checked pair of side permutations preserves the full rooted graph. -/
theorem residual_root_graph_iso_of_checked_relabel {s d : Nat} (outside neighbors : Array Nat)
    (masks : Nat → Nat) (pS pN : Array Nat)
    (hS : residualRootRelabelCheck s outside pS = true)
    (hN : residualRootRelabelCheck d neighbors pN = true) :
    Nonempty ((residualRootGraph s d outside neighbors
      (residualRootRelabelMasks (residualRootRelabelIndex (k := s) pS)
        (residualRootRelabelIndex (k := d) pN) masks)) ≃g
      residualRootGraph s d outside neighbors masks) := by
  simp only [residualRootRelabelCheck, Bool.and_eq_true, decide_eq_true_eq] at hS hN
  obtain ⟨hSinj, hSadj⟩ := hS
  obtain ⟨hNinj, hNadj⟩ := hN
  have hIS : Function.Injective (residualRootRelabelIndex (k := s) pS) := fun {_ _} => hSinj _ _
  have hIN : Function.Injective (residualRootRelabelIndex (k := d) pN) := fun {_ _} => hNinj _ _
  let eS := Equiv.ofBijective _ ⟨hIS, Finite.surjective_of_injective hIS⟩
  let eN := Equiv.ofBijective _ ⟨hIN, Finite.surjective_of_injective hIN⟩
  refine ⟨residualRootRelabelIso outside neighbors masks eS eN ?_ ?_⟩
  · intro i j
    have hAdj : (atlasGraphOfRows outside).Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside).Adj i j := by
      rw [← residualRootAdj_iff, ← residualRootAdj_iff]
      exact Iff.of_eq (congrArg (fun x : Bool => x = true) (hSadj i j))
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
    exact and_congr eS.injective.ne_iff (not_congr hAdj)
  · intro i j
    rw [← residualRootAdj_iff, ← residualRootAdj_iff]
    exact Iff.of_eq (congrArg (fun x : Bool => x = true) (hNadj i j))

/-- The form of the relabeling theorem used by the standalone numeric route checker. -/
theorem residual_root_graph_iso_of_checked_numeric_relabel {s d : Nat} (outside neighbors : Array Nat)
    (masks : Nat → Nat) (pS pN : Array Nat)
    (hS : residualRootRelabelCheck s outside pS = true)
    (hN : residualRootRelabelCheck d neighbors pN = true) :
    Nonempty ((residualRootGraph s d outside neighbors
      (ResidualTwelveTwentySeven.readPermutedMask (ResidualTwelveTwentySeven.imageIndex (k := s) pS)
        (ResidualTwelveTwentySeven.imageIndex (k := d) pN) masks)) ≃g
      residualRootGraph s d outside neighbors masks) :=
  residual_root_graph_iso_of_checked_relabel outside neighbors masks pS pN hS hN

end Erdos151.Order67


/- Route each feasible exact-width rooted cut to a checked isomorphism witness. -/

namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

abbrev ResidualTwelveTwentySevenRoute := ResidualTwelveTwentySeven.MaskRoute

private abbrev physicalColumns := ResidualTwelveTwentySeven.columnChecks

private theorem physical_columns_of_model {s d : Nat} {outside neighbors : Array Nat} {masks : Nat → Nat}
    (hTriples : ResidualRootTripleColumns s d neighbors masks)
    (hDegree : ∀ j : Fin s, d ≤ residualRootColumnDegree s d outside masks j.val) :
    physicalColumns s d outside neighbors masks = true := by
  rw [physicalColumns, ResidualTwelveTwentySeven.columnChecks, Bool.and_eq_true]
  constructor
  · exact List.all_eq_true.mpr fun j hj => decide_eq_true (hDegree ⟨j, List.mem_range.mp hj⟩)
  · apply List.all_eq_true.mpr
    intro (i, j, k) hmem
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
    obtain ⟨ht, ⟨⟨hij, hik⟩, hjk⟩⟩ := hmem
    obtain ⟨⟨a, b⟩, hAB, hC⟩ := List.mem_flatMap.mp ht
    obtain ⟨c, hc, hABC⟩ := List.mem_filterMap.mp hC
    split at hABC
    next hbc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hABC
      obtain ⟨hi, hj, hk⟩ := hABC
      subst a
      subst b
      subst c
      obtain ⟨a', _, hAB'⟩ := List.mem_flatMap.mp hAB
      obtain ⟨b', _, hAB''⟩ := List.mem_filterMap.mp hAB'
      split at hAB''
      next hab =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hAB''
        obtain ⟨hi, hj⟩ := hAB''
        subst a'
        subst b'
        have hk := List.mem_range.mp hc
        exact List.all_eq_true.mpr fun z hz => hTriples ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩
          ⟨z, List.mem_range.mp hz⟩ hab hbc hij hik hjk
      next => contradiction
    next => contradiction

/-- The routing table only suggests which checked permutation and target to use. -/
def residualTwelveTwentySevenRouteCheck (s d : Nat) (farPerms nearPerms : Array (Array Nat))
    (witnesses : Array (ResidualTwelveAtlasRow s d)) (routes : Array ResidualTwelveTwentySevenRoute)
    (masks : List Nat) : Bool :=
  ResidualTwelveTwentySeven.routeCheck s d farPerms nearPerms (witnesses.map (·.masks)) routes masks

/-- Check physical column bounds before attempting an isomorphism route. -/
def residualTwelveTwentySevenLeaf (s d : Nat) (outside neighbors : Array Nat)
    (farPerms nearPerms : Array (Array Nat)) (witnesses : Array (ResidualTwelveAtlasRow s d))
    (routes : Array ResidualTwelveTwentySevenRoute) (masks : Nat → Nat) : Bool :=
  ResidualTwelveTwentySeven.leaf s d outside neighbors farPerms nearPerms (witnesses.map (·.masks)) routes masks

theorem residual_twelve_twenty_seven_leaf_ext {s d : Nat} {outside neighbors : Array Nat}
    {farPerms nearPerms : Array (Array Nat)} {witnesses : Array (ResidualTwelveAtlasRow s d)}
    {routes : Array ResidualTwelveTwentySevenRoute} (a b : Nat → Nat)
    (h : ∀ i < d, a i = b i) :
    residualTwelveTwentySevenLeaf s d outside neighbors farPerms nearPerms witnesses routes a =
    residualTwelveTwentySevenLeaf s d outside neighbors farPerms nearPerms witnesses routes b := by
  have he : (List.range d).map a = (List.range d).map b :=
    List.map_congr_left fun i hi => h i (List.mem_range.mp hi)
  simp only [residualTwelveTwentySevenLeaf, ResidualTwelveTwentySeven.leaf, he]

theorem residual_twelve_twenty_seven_route_sound {s d : Nat} {outside neighbors : Array Nat}
    {catalogue : List (Array Nat)} {farPerms nearPerms : Array (Array Nat)}
    {witnesses : Array (ResidualTwelveAtlasRow s d)} {routes : Array ResidualTwelveTwentySevenRoute}
    {masks : List Nat}
    (hFar : farPerms.all (residualRootRelabelCheck s outside) = true)
    (hNear : nearPerms.all (residualRootRelabelCheck d neighbors) = true)
    (hRows : witnesses.all (residualTwelveAtlasRowCheck s d outside neighbors catalogue) = true)
    (hRoute : residualTwelveTwentySevenRouteCheck s d farPerms nearPerms witnesses routes masks = true) :
    let H := residualRootGraph s d outside neighbors (fun i => masks[i]?.getD 0)
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs catalogue, Nonempty (H ≃g B) := by
  dsimp only
  intro hMin hInd
  cases hFind : ResidualTwelveTwentySeven.lookupMaskRoute routes masks with
  | none => simp [residualTwelveTwentySevenRouteCheck, ResidualTwelveTwentySeven.routeCheck, hFind] at hRoute
  | some route =>
    simp only [residualTwelveTwentySevenRouteCheck, ResidualTwelveTwentySeven.routeCheck, hFind,
      Array.getElem?_map] at hRoute
    cases hw : witnesses[route.row]? with
    | none => simp [hw] at hRoute
    | some w =>
      cases hS : farPerms[route.far]? with
      | none => simp [hw, hS] at hRoute
      | some pS =>
        cases hN : nearPerms[route.near]? with
        | none => simp [hw, hS, hN] at hRoute
        | some pN =>
          have hPermS := Array.all_eq_true'.mp hFar pS (Array.mem_of_getElem? hS)
          have hPermN := Array.all_eq_true'.mp hNear pN (Array.mem_of_getElem? hN)
          have hRow := Array.all_eq_true'.mp hRows w (Array.mem_of_getElem? hw)
          let m : Nat → Nat := fun i => masks[i]?.getD 0
          let m' := ResidualTwelveTwentySeven.readPermutedMask (ResidualTwelveTwentySeven.imageIndex (k := s) pS)
            (ResidualTwelveTwentySeven.imageIndex (k := d) pN) m
          have hm : (List.range d).map m' = w.masks := by simpa [hw, hS, hN, m', m] using hRoute
          have he : ∀ i < d, m' i = w.masks[i]?.getD 0 := by
            intro i hi
            rw [← hm]
            simp [List.getElem?_range hi]
          have hGraph := residual_root_graph_masks_eq (s := s) outside neighbors he
          obtain ⟨iso⟩ := residual_root_graph_iso_of_checked_numeric_relabel outside neighbors m pS pN hPermS hPermN
          rw [hGraph] at iso
          have hMin' : ∀ x, d ≤ (residualRootGraph s d outside neighbors (fun i => w.masks[i]?.getD 0)).degree x := by
            intro x
            rw [← residual_root_iso_degree iso x]
            exact hMin _
          have hInd' := hInd.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
          obtain ⟨B, hB, ⟨rel⟩⟩ := residual_twelve_atlas_row_sound outside neighbors catalogue w hRow hMin' hInd'
          exact ⟨B, hB, ⟨iso.symm.trans rel⟩⟩

theorem residual_twelve_twenty_seven_routed_of_leaf {s d : Nat} {outside neighbors : Array Nat}
    {catalogue : List (Array Nat)} {farPerms nearPerms : Array (Array Nat)}
    {witnesses : Array (ResidualTwelveAtlasRow s d)} {routes : Array ResidualTwelveTwentySevenRoute}
    {masks : Nat → Nat}
    (hFar : farPerms.all (residualRootRelabelCheck s outside) = true)
    (hNear : nearPerms.all (residualRootRelabelCheck d neighbors) = true)
    (hRows : witnesses.all (residualTwelveAtlasRowCheck s d outside neighbors catalogue) = true)
    (hLeaf : residualTwelveTwentySevenLeaf s d outside neighbors farPerms nearPerms witnesses routes masks = true)
    (hTriples : ResidualRootTripleColumns s d neighbors masks)
    (hDegrees : ∀ j : Fin s, d ≤ residualRootColumnDegree s d outside masks j.val) :
    let H := residualRootGraph s d outside neighbors masks
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs catalogue, Nonempty (H ≃g B) := by
  dsimp only
  intro hMin hInd
  let rows := (List.range d).map masks
  let m := fun i : Nat => rows[i]?.getD 0
  have hm : ∀ i < d, m i = masks i := by
    intro i hi
    simp [m, rows, List.getElem?_range hi]
  have hTriples' : ResidualRootTripleColumns s d neighbors m := by
    intro i j k z hij hjk hIJ hIK hJK
    rw [hm _ i.isLt, hm _ j.isLt, hm _ k.isLt]
    exact hTriples i j k z hij hjk hIJ hIK hJK
  have hDegrees' (j : Fin s) : d ≤ residualRootColumnDegree s d outside m j.val := by
    have he : residualRootColumnDegree s d outside m j.val = residualRootColumnDegree s d outside masks j.val := by
      unfold residualRootColumnDegree
      congr 2
      apply List.filter_congr
      intro i hi
      rw [hm i (List.mem_range.mp hi)]
    rw [he]
    exact hDegrees j
  have hmcol := physical_columns_of_model hTriples' hDegrees'
  have hRoute : residualTwelveTwentySevenRouteCheck s d farPerms nearPerms witnesses routes rows = true := by
    change (!physicalColumns s d outside neighbors m ||
      residualTwelveTwentySevenRouteCheck s d farPerms nearPerms witnesses routes rows) = true at hLeaf
    simpa only [hmcol, Bool.not_true, Bool.false_or] using hLeaf
  have hGraph := residual_root_graph_masks_eq (s := s) outside neighbors hm
  let iso : residualRootGraph s d outside neighbors m ≃g residualRootGraph s d outside neighbors masks :=
    ⟨Equiv.refl _, fun {a b} => by
      change (residualRootGraph s d outside neighbors masks).Adj a b ↔
        (residualRootGraph s d outside neighbors m).Adj a b
      rw [hGraph]⟩
  have hResult := residual_twelve_twenty_seven_route_sound hFar hNear hRows hRoute
    (fun x => by rw [← residual_root_iso_degree iso x]; exact hMin _) (by rwa [hGraph])
  rwa [hGraph] at hResult

end Erdos151.Order67



/- Lift a `Std`-only finite cut replay to coverage for physical twelve-vertex cuts. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven

/-- A verified numeric search suffices once its leaf agrees with the checked route predicate. -/
theorem routed_profile_of_kernel_search
    {s d : Nat} {outside neighbors : Array Nat} {catalogue : List (Array Nat)}
    {farPerms nearPerms : Array (Array Nat)} {witnesses : Array (ResidualTwelveAtlasRow s d)}
    {select : Nat → Array ResidualTwelveTwentySevenRoute} {widths : List Nat} {common touching : Nat}
    {options : Array (List Nat)} {accept : (Nat → Nat) → Bool} (hNonempty : 0 < d)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hOptions : ResidualRootWidthOptionsValid s outside options)
    (hFar : farPerms.all (residualRootRelabelCheck s outside) = true)
    (hNear : nearPerms.all (residualRootRelabelCheck d neighbors) = true)
    (hRows : witnesses.all (residualTwelveAtlasRowCheck s d outside neighbors catalogue) = true)
    (hSame : ∀ m, accept m =
      residualTwelveTwentySevenLeaf s d outside neighbors farPerms nearPerms witnesses (select (m 0)) m)
    (hSearch : search (packedCompatible neighbors common touching) accept 0
      (rowDomains options widths) (fun _ => 0) = true) :
    ResidualTwelveTwentySevenProfileCovered s d outside neighbors widths catalogue := by
  intro budget masks model hWidths
  have hWidthCount : widths.length = d := by rw [← hWidths]; simp
  have hCount : (rowDomains options widths).length = d := by simp [rowDomains, hWidthCount]
  have hPair (i j : Nat) (hij : i < j) (hj : j < d) :
      packedCompatible neighbors common touching i j (masks i) (masks j) = true := by
    have hi := hij.trans hj
    have hIntersection := (hTables ⟨masks i &&& masks j, Nat.and_lt_two_pow (masks i) (model.maskBound j hj)⟩).1
    have hUnion := (hTables ⟨masks i ||| masks j, Nat.or_lt_two_pow (model.maskBound i hi) (model.maskBound j hj)⟩).2
    change residualRootPackedLookup common (masks i &&& masks j) = _ at hIntersection
    change residualRootPackedLookup touching (masks i ||| masks j) = _ at hUnion
    change (if residualRootAdj neighbors i j then residualRootPackedLookup common (masks i &&& masks j)
      else residualRootPackedLookup touching (masks i ||| masks j)) = true
    rw [hIntersection, hUnion]
    exact model.pairsOK i j hi hj hij.ne
  have hExt (candidate : Nat → Nat) (hEq : ∀ i < d, candidate i = masks i) : accept candidate = accept masks := by
    rw [hSame candidate, hSame masks, hEq 0 hNonempty]
    exact residual_twelve_twenty_seven_leaf_ext candidate masks hEq
  have hDomain (j : Nat) (hj : j < (rowDomains options widths).length) :
      masks (0 + j) ∈ (rowDomains options widths)[j]?.getD [] := by
    have hjd := hCount ▸ hj
    have hWidth : widths[j]? = some (residualRootMaskCard s (masks j)) := by
      rw [← hWidths]
      simp [List.getElem?_range hjd]
    simp only [Nat.zero_add, rowDomains, List.getElem?_map, hWidth, Option.map_some, Option.getD_some]
    rw [hOptions ⟨residualRootMaskCard s (masks j), Nat.lt_succ_of_le (residual_root_mask_card_le_size s _)⟩]
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (model.maskBound j hjd), ?_⟩
    have hRow := model.rowsOK j hjd
    simp only [residualRootRowCheck, Bool.and_eq_true] at hRow
    change (decide (residualRootMaskCard s (masks j) = residualRootMaskCard s (masks j)) &&
      (residualRootOutsideTriangles s outside).all (fun (a, b, c) =>
        !((masks j).testBit a && (masks j).testBit b && (masks j).testBit c))) = true
    have hEq : decide (residualRootMaskCard s (masks j) = residualRootMaskCard s (masks j)) = true :=
      decide_eq_true rfl
    rw [hEq, Bool.true_and]
    exact hRow.2
  have hAccepted := search_accepts_assignment _ _ masks d hPair hExt 0 _ _ (by simpa using hCount)
    hDomain (fun i hi => (Nat.not_lt_zero i hi).elim) hSearch
  rw [hSame] at hAccepted
  exact residual_twelve_twenty_seven_routed_of_leaf hFar hNear hRows hAccepted

end Erdos151.Order67.ResidualTwelveTwentySeven
