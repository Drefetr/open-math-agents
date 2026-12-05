import Order67TriangleFreeAtlasEightBase
import Mathlib.Data.Nat.Bitwise

/-! Finite cross-edge constraints around a minimum-degree vertex.
The nonneighbor rows encode the complementary graph. -/
namespace Erdos151.Order67

def residualRootAdj (rows : Array Nat) (i j : Nat) : Bool :=
  i != j && ((rows[i]?.getD 0).testBit j || (rows[j]?.getD 0).testBit i)

theorem residualRootAdj_iff {n : Nat} (rows : Array Nat) (i j : Fin n) :
    residualRootAdj rows i.val j.val = true ↔ (atlasGraphOfRows rows).Adj i j := by
  simp [residualRootAdj, atlasGraphOfRows, Fin.ext_iff]

def residualRootOutsideAdj (rows : Array Nat) (i j : Nat) : Bool :=
  i != j && !residualRootAdj rows i j

theorem residualRootOutsideAdj_iff {n : Nat} (rows : Array Nat) (i j : Fin n) :
    residualRootOutsideAdj rows i.val j.val = true ↔ (atlasGraphOfRows rows)ᶜ.Adj i j := by
  simp [residualRootOutsideAdj, Bool.eq_false_iff, residualRootAdj_iff, SimpleGraph.compl_adj, Fin.ext_iff]

def residualRootPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j then some (i, j) else none

def residualRootTriples (n : Nat) : List (Nat × Nat × Nat) :=
  (residualRootPairs n).flatMap fun (i, j) => (List.range n).filterMap fun k =>
    if j < k then some (i, j, k) else none

def residualRootMaskCard (s m : Nat) : Nat := ((List.range s).filter m.testBit).length

def residualRootNeighborDegree (d : Nat) (neighbors : Array Nat) (i : Nat) : Nat :=
  ((List.range d).filter (residualRootAdj neighbors i)).length

def residualRootOutsideTriangles (s : Nat) (outside : Array Nat) : List (Nat × Nat × Nat) :=
  (residualRootTriples s).filter fun (a, b, c) =>
    residualRootOutsideAdj outside a b && residualRootOutsideAdj outside a c &&
      residualRootOutsideAdj outside b c

def residualRootRowCheck (s d : Nat) (outside neighbors : Array Nat) (i m : Nat) : Bool :=
  decide (d - 1 - residualRootNeighborDegree d neighbors i ≤ residualRootMaskCard s m) &&
    (residualRootOutsideTriangles s outside).all fun (a, b, c) =>
      !(m.testBit a && m.testBit b && m.testBit c)

def residualRootIntersectionCheck (s : Nat) (outside : Array Nat) (common : Nat) : Bool :=
  ((residualRootPairs s).filter fun (a, b) => residualRootOutsideAdj outside a b).all
    fun (a, b) => !(common.testBit a && common.testBit b)

def residualRootUnionCheck (s : Nat) (outside : Array Nat) (touched : Nat) : Bool :=
  ((residualRootPairs s).filter fun (a, b) => residualRootAdj outside a b).all
    fun (a, b) => touched.testBit a || touched.testBit b

def residualRootPairCheck (s : Nat) (outside neighbors : Array Nat) (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then residualRootIntersectionCheck s outside (m &&& other)
  else residualRootUnionCheck s outside (m ||| other)

/-- The constraints obtained from degrees, four-cliques, independent four-sets,
and the remaining number of edges. -/
structure ResidualRootCutModel (s d : Nat) (outside neighbors : Array Nat) (budget : Nat)
    (masks : Nat → Nat) : Prop where
  maskBound : ∀ i < d, masks i < 2^s
  rowsOK : ∀ i < d, residualRootRowCheck s d outside neighbors i (masks i) = true
  pairsOK : ∀ i j, i < d → j < d → i ≠ j →
    residualRootPairCheck s outside neighbors i j (masks i) (masks j) = true
  budgetOK : ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum ≤ budget

private def table (s : Nat) (f : Nat → Bool) : Array Bool := (Array.range (2^s)).map f

private theorem table_lookup {s : Nat} (f : Nat → Bool) {m : Nat} (hm : m < 2^s) :
    ((table s f)[m]?.getD false) = f m := by
  simp [table, hm]

private def cachedPair (neighbors : Array Nat) (common touching : Array Bool)
    (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then common[m &&& other]?.getD false
  else touching[m ||| other]?.getD false

private theorem cachedPair_eq {s : Nat} (outside neighbors : Array Nat) {i j m other : Nat}
    (hm : m < 2^s) (ho : other < 2^s) :
    cachedPair neighbors (table s (residualRootIntersectionCheck s outside))
      (table s (residualRootUnionCheck s outside)) i j m other =
      residualRootPairCheck s outside neighbors i j m other := by
  have hi : (m &&& other) < 2^s := Nat.and_lt_two_pow m ho
  have hu : (m ||| other) < 2^s := Nat.or_lt_two_pow hm ho
  simp [cachedPair, residualRootPairCheck, table_lookup, hi, hu]

private def minWeight (weight : Nat → Nat) : List Nat → Nat
  | [] => 256
  | m :: masks => min (weight m) (minWeight weight masks)

private theorem minWeight_le_of_mem (weight : Nat → Nat) {m : Nat} {masks : List Nat} (h : m ∈ masks) :
    minWeight weight masks ≤ weight m := by
  induction masks with
  | nil => simp at h
  | cons a rest ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hm)

private theorem sum_map_le_of_mem {α : Type*} (xs : List α) (left right : α → Nat)
    (h : ∀ x ∈ xs, left x ≤ right x) : (xs.map left).sum ≤ (xs.map right).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private def prune (pairOK : Nat → Nat → Nat → Nat → Bool) (i m : Nat)
    (rest : List (Nat × List Nat)) : List (Nat × List Nat) :=
  rest.map fun (j, domain) => (j, domain.filter fun other => pairOK i j m other)

private def cutSearch (pairOK : Nat → Nat → Nat → Nat → Bool) (weight : Nat → Nat) :
    Nat → Nat → List (Nat × List Nat) → Bool
  | 0, _, domains => domains.isEmpty
  | _ + 1, _, [] => true
  | fuel + 1, budget, domains@((i, domain) :: rest) =>
    decide ((domains.map fun row => minWeight weight row.2).sum ≤ budget) &&
      domain.any fun m =>
        decide (weight m ≤ budget) &&
          cutSearch pairOK weight fuel (budget - weight m) (prune pairOK i m rest)

private theorem cutSearch_complete (pairOK : Nat → Nat → Nat → Nat → Bool) (weight masks : Nat → Nat)
    (fuel budget : Nat) (domains : List (Nat × List Nat)) (hlen : domains.length ≤ fuel)
    (hDistinct : (domains.map Prod.fst).Nodup)
    (hDomain : ∀ row ∈ domains, masks row.1 ∈ row.2)
    (hPair : ∀ i ∈ domains.map Prod.fst, ∀ j ∈ domains.map Prod.fst, i ≠ j →
      pairOK i j (masks i) (masks j) = true)
    (hCost : ((domains.map fun row => weight (masks row.1)).sum) ≤ budget) :
    cutSearch pairOK weight fuel budget domains = true := by
  induction fuel generalizing budget domains with
  | zero =>
      have h : domains = [] := List.length_eq_zero_iff.mp (by omega)
      simp [h, cutSearch]
  | succ fuel ih =>
      cases domains with
      | nil => simp [cutSearch]
      | cons row rest =>
        obtain ⟨i, domain⟩ := row
        have hLower := sum_map_le_of_mem ((i, domain) :: rest)
          (fun row => minWeight weight row.2) (fun row => weight (masks row.1))
          (fun row hr => minWeight_le_of_mem _ (hDomain row hr))
        simp only [cutSearch, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        refine ⟨hLower.trans hCost, masks i, hDomain (i, domain) (by simp), ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at hCost
          omega
        let next := prune pairOK i (masks i) rest
        have hIndices : next.map Prod.fst = rest.map Prod.fst := by
          simp [next, prune, List.map_map, Function.comp_def]
        have hWeights : (next.map fun row => weight (masks row.1)) =
            (rest.map fun row => weight (masks row.1)) := by
          simp [next, prune, List.map_map, Function.comp_def]
        have hTail : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hDistinct).2
        have hi : i ∉ rest.map Prod.fst := (List.nodup_cons.mp hDistinct).1
        apply ih (budget - weight (masks i)) next
        · simp only [next, prune, List.length_map]
          simpa using hlen
        · rwa [hIndices]
        · intro row hr
          obtain ⟨⟨j, options⟩, hj, rfl⟩ := List.mem_map.mp hr
          have hj' : j ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(j, options), hj, rfl⟩
          have hij : i ≠ j := fun he => hi (he.symm ▸ hj')
          exact List.mem_filter.mpr ⟨hDomain (j, options) (by simp [hj]), hPair i (by simp)
            j (by simp [hj']) hij⟩
        · rw [hIndices]
          intro j hj k hk hne
          exact hPair j (by simp [hj]) k (by simp [hk]) hne
        · rw [hWeights]
          simp only [List.map_cons, List.sum_cons] at hCost
          omega

private def cutDomains (s d : Nat) (outside neighbors : Array Nat) : List (Nat × List Nat) :=
  (List.range d).map fun i =>
    (i, (List.range (2^s)).filter (residualRootRowCheck s d outside neighbors i))

def residualRootCutCandidate (s d : Nat) (outside neighbors : Array Nat) (budget : Nat) : Bool :=
  cutSearch (cachedPair neighbors (table s (residualRootIntersectionCheck s outside))
    (table s (residualRootUnionCheck s outside))) (residualRootMaskCard s) d budget (cutDomains s d outside neighbors)

theorem residual_root_cut_model_searched {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks) :
    residualRootCutCandidate s d outside neighbors budget = true := by
  have hFirst : (cutDomains s d outside neighbors).map Prod.fst = List.range d := by
    simp [cutDomains, List.map_map, Function.comp_def]
  unfold residualRootCutCandidate
  apply cutSearch_complete (masks := masks)
  · simp [cutDomains]
  · rw [hFirst]
    exact List.nodup_range
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hilt := List.mem_range.mp hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (model.maskBound i hilt), model.rowsOK i hilt⟩
  · rw [hFirst]
    intro i hi j hj hne
    have hilt := List.mem_range.mp hi
    have hjlt := List.mem_range.mp hj
    rw [cachedPair_eq outside neighbors (model.maskBound i hilt) (model.maskBound j hjlt)]
    exact model.pairsOK i j hilt hjlt hne
  · simpa [cutDomains, List.map_map, Function.comp_def] using model.budgetOK

theorem residual_root_mask_card_le_size (s mask : Nat) : residualRootMaskCard s mask ≤ s := by
  simpa [residualRootMaskCard] using List.length_filter_le (p := mask.testBit) (List.range s)

theorem ResidualRootCutModel.min_width {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} (model : ResidualRootCutModel s d outside neighbors budget masks) (i : Nat)
    (hi : i < d) :
    d - 1 - residualRootNeighborDegree d neighbors i ≤ residualRootMaskCard s (masks i) := by
  have h := model.rowsOK i hi
  simp only [residualRootRowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private def sizedDomains (s d : Nat) (outside neighbors : Array Nat) (widths selected : List Nat) :
    List (Nat × List Nat) :=
  selected.map fun i => (i, (List.range (2^s)).filter fun m =>
    decide (residualRootMaskCard s m = widths[i]?.getD 0) && residualRootRowCheck s d outside neighbors i m)

def residualRootPackedLookup (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1

/-- The two packed truth tables agree with the graph-derived pair tests. -/
def ResidualRootPackedTablesValid (s : Nat) (outside : Array Nat) (common touching : Nat) : Prop :=
  ∀ i : Fin (2^s), residualRootPackedLookup common i.val = residualRootIntersectionCheck s outside i.val ∧
    residualRootPackedLookup touching i.val = residualRootUnionCheck s outside i.val

private def packedPair (neighbors : Array Nat) (common touching : Nat) (i j m other : Nat) : Bool :=
  if residualRootAdj neighbors i j then residualRootPackedLookup common (m &&& other)
  else residualRootPackedLookup touching (m ||| other)

private theorem packedPair_eq {s : Nat} {outside neighbors : Array Nat} {common touching i j m other : Nat}
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hm : m < 2^s) (ho : other < 2^s) :
    packedPair neighbors common touching i j m other = residualRootPairCheck s outside neighbors i j m other := by
  have hi := (hTables ⟨m &&& other, Nat.and_lt_two_pow m ho⟩).1
  have hu := (hTables ⟨m ||| other, Nat.or_lt_two_pow hm ho⟩).2
  change residualRootPackedLookup common (m &&& other) = residualRootIntersectionCheck s outside (m &&& other) at hi
  change residualRootPackedLookup touching (m ||| other) = residualRootUnionCheck s outside (m ||| other) at hu
  simp [packedPair, residualRootPairCheck, hi, hu]

private def sizedSearch (pairOK : Nat → Nat → Nat → Nat → Bool) :
    Nat → List (Nat × List Nat) → Bool
  | 0, domains => domains.isEmpty
  | _ + 1, [] => true
  | fuel + 1, (i, domain) :: rest =>
    domain.any fun m => sizedSearch pairOK fuel (prune pairOK i m rest)

private theorem sizedSearch_of_zero_cost (pairOK : Nat → Nat → Nat → Nat → Bool) (fuel : Nat)
    (domains : List (Nat × List Nat)) (h : cutSearch pairOK (fun _ => 0) fuel 0 domains = true) :
    sizedSearch pairOK fuel domains = true := by
  induction fuel generalizing domains with
  | zero => exact h
  | succ fuel ih =>
      cases domains with
      | nil => simp [sizedSearch]
      | cons row rest =>
        obtain ⟨i, domain⟩ := row
        simp only [cutSearch, Bool.and_eq_true, List.any_eq_true, le_refl, decide_true, Bool.true_and,
          Nat.sub_zero] at h
        obtain ⟨m, hm, hrec⟩ := h.2
        exact List.any_eq_true.mpr ⟨m, hm, ih _ hrec⟩

/-- Check a set of distinct rows at prescribed widths. Constraints on the
remaining rows are unnecessary when the selected rows already conflict. -/
def residualRootSizedCutCandidate (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths selected : List Nat) : Bool :=
  sizedSearch (packedPair neighbors common touching) selected.length
    (sizedDomains s d outside neighbors widths selected)

theorem residual_root_sized_cut_model_searched {s d : Nat} {outside neighbors : Array Nat} {budget : Nat}
    {masks : Nat → Nat} {common touching : Nat} (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (widths selected : List Nat) (hDistinct : selected.Nodup)
    (hRows : ∀ i ∈ selected, i < d ∧ residualRootMaskCard s (masks i) = widths[i]?.getD 0) :
    residualRootSizedCutCandidate s d outside neighbors common touching widths selected = true := by
  have hFirst : (sizedDomains s d outside neighbors widths selected).map Prod.fst = selected := by
    simp [sizedDomains, List.map_map, Function.comp_def]
  unfold residualRootSizedCutCandidate
  apply sizedSearch_of_zero_cost
  apply cutSearch_complete (masks := masks)
  · simp [sizedDomains]
  · simpa only [hFirst] using hDistinct
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hid, hWidth⟩ := hRows i hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (model.maskBound i hid), ?_⟩
    simp [hWidth, model.rowsOK i hid]
  · rw [hFirst]
    intro i hi j hj hne
    have hid := (hRows i hi).1
    have hjd := (hRows j hj).1
    rw [packedPair_eq hTables (model.maskBound i hid) (model.maskBound j hjd)]
    exact model.pairsOK i j hid hjd hne
  · simp

/-- Put a smallest surviving domain first, breaking ties by row index. -/
private def smallestDomainFirst : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | row :: rest =>
    match smallestDomainFirst rest with
    | [] => [row]
    | best :: tail =>
      if row.2.length < best.2.length ∨
          (row.2.length = best.2.length ∧ row.1 ≤ best.1) then row :: best :: tail
      else best :: row :: tail

private theorem smallestDomainFirst_perm (domains : List (Nat × List Nat)) :
    (smallestDomainFirst domains).Perm domains := by
  induction domains with
  | nil => exact List.Perm.nil
  | cons row rest ih =>
    cases h : smallestDomainFirst rest with
    | nil => simpa only [smallestDomainFirst, h] using ih.cons row
    | cons best tail =>
      have hCons : (row :: best :: tail).Perm (row :: rest) := by
        simpa only [h] using ih.cons row
      simp only [smallestDomainFirst, h]
      split
      · exact hCons
      · exact (List.Perm.swap row best tail).trans hCons

private def sizedSearchWith (pairOK : Nat → Nat → Nat → Nat → Bool) (accept : (Nat → Nat) → Bool) :
    Nat → List (Nat × List Nat) → (Nat → Nat) → Bool
  | 0, domains, assigned => domains.isEmpty && accept assigned
  | _ + 1, [], assigned => accept assigned
  | fuel + 1, (i, domain) :: rest, assigned =>
    domain.any fun m =>
      let next := prune pairOK i m rest
      next.all (fun row => !row.2.isEmpty) &&
        sizedSearchWith pairOK accept fuel (smallestDomainFirst next) (Function.update assigned i m)

private theorem sizedSearchWith_complete
    (pairOK : Nat → Nat → Nat → Nat → Bool) (accept : (Nat → Nat) → Bool) (masks : Nat → Nat)
    (fuel : Nat) (domains : List (Nat × List Nat)) (assigned : Nat → Nat)
    (hlen : domains.length ≤ fuel) (hDistinct : (domains.map Prod.fst).Nodup)
    (hDomain : ∀ row ∈ domains, masks row.1 ∈ row.2)
    (hPair : ∀ i ∈ domains.map Prod.fst, ∀ j ∈ domains.map Prod.fst, i ≠ j →
      pairOK i j (masks i) (masks j) = true)
    (hAccept : ∀ result, (∀ i ∈ domains.map Prod.fst, result i = masks i) →
      (∀ i ∉ domains.map Prod.fst, result i = assigned i) → accept result = true) :
    sizedSearchWith pairOK accept fuel domains assigned = true := by
  induction fuel generalizing domains assigned with
  | zero =>
      have h : domains = [] := List.length_eq_zero_iff.mp (by omega)
      subst domains
      simpa [sizedSearchWith] using hAccept assigned (by simp) (by simp)
  | succ fuel ih =>
      cases domains with
      | nil =>
          exact hAccept assigned (by simp) (by simp)
      | cons row rest =>
          obtain ⟨i, domain⟩ := row
          apply List.any_eq_true.mpr
          refine ⟨masks i, hDomain (i, domain) (by simp), ?_⟩
          let next := prune pairOK i (masks i) rest
          have hIndices : next.map Prod.fst = rest.map Prod.fst := by
            simp [next, prune, List.map_map, Function.comp_def]
          let ordered := smallestDomainFirst next
          have hOrdered : ordered.Perm next := smallestDomainFirst_perm next
          have hMapped : (ordered.map Prod.fst).Perm (rest.map Prod.fst) := by
            rw [← hIndices]
            exact hOrdered.map Prod.fst
          have hi : i ∉ rest.map Prod.fst := (List.nodup_cons.mp hDistinct).1
          have hNextDomain : ∀ row ∈ next, masks row.1 ∈ row.2 := by
            intro row hr
            obtain ⟨⟨j, options⟩, hj, rfl⟩ := List.mem_map.mp hr
            have hj' : j ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(j, options), hj, rfl⟩
            have hij : i ≠ j := fun he => hi (he.symm ▸ hj')
            exact List.mem_filter.mpr ⟨hDomain (j, options) (by simp [hj]),
              hPair i (by simp) j (by simp [hj']) hij⟩
          change (next.all (fun row => !row.2.isEmpty) &&
            sizedSearchWith pairOK accept fuel ordered (Function.update assigned i (masks i))) = true
          simp only [Bool.and_eq_true]
          constructor
          · apply List.all_eq_true.mpr
            intro row hr
            have hFound := hNextDomain row hr
            cases hDomain' : row.2 <;> simp_all
          apply ih ordered (Function.update assigned i (masks i))
          · rw [hOrdered.length_eq]
            simp only [next, prune, List.length_map]
            simpa using hlen
          · exact hMapped.nodup_iff.mpr (List.nodup_cons.mp hDistinct).2
          · intro row hr
            exact hNextDomain row (hOrdered.mem_iff.mp hr)
          · intro j hj k hk hne
            exact hPair j (by simp [hMapped.mem_iff.mp hj]) k (by simp [hMapped.mem_iff.mp hk]) hne
          · intro result hSame hElse
            apply hAccept result
            · intro j hj
              simp only [List.map_cons, List.mem_cons] at hj
              rcases hj with hji | hj
              · subst j
                simpa using hElse i (fun hm => hi (hMapped.mem_iff.mp hm))
              · exact hSame j (hMapped.mem_iff.mpr hj)
            · intro j hj
              have hne : j ≠ i := fun he => hj (by simp [he])
              have hj' : j ∉ ordered.map Prod.fst := fun hm =>
                hj (by simp [hMapped.mem_iff.mp hm])
              simpa [Function.update_of_ne hne] using hElse j hj'

/-- Check prescribed-width rows with a further predicate on the completed
selection, after pruning on the packed pair tables. -/
def residualRootSizedCutCandidateWith (s d : Nat) (outside neighbors : Array Nat) (common touching : Nat)
    (widths selected : List Nat) (accept : (Nat → Nat) → Bool) : Bool :=
  sizedSearchWith (packedPair neighbors common touching) accept selected.length
    (sizedDomains s d outside neighbors widths selected) (fun _ => 0)

theorem residual_root_sized_cut_model_searched_with {s d : Nat} {outside neighbors : Array Nat}
    {budget : Nat} {masks : Nat → Nat} {common touching : Nat}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (widths selected : List Nat) (hDistinct : selected.Nodup)
    (hRows : ∀ i ∈ selected, i < d ∧ residualRootMaskCard s (masks i) = widths[i]?.getD 0)
    (accept : (Nat → Nat) → Bool)
    (hAccept : ∀ result, (∀ i ∈ selected, result i = masks i) → accept result = true) :
    residualRootSizedCutCandidateWith s d outside neighbors common touching widths selected accept = true := by
  have hFirst : (sizedDomains s d outside neighbors widths selected).map Prod.fst = selected := by
    simp [sizedDomains, List.map_map, Function.comp_def]
  unfold residualRootSizedCutCandidateWith
  apply sizedSearchWith_complete (masks := masks)
  · simp [sizedDomains]
  · rwa [hFirst]
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hid, hWidth⟩ := hRows i hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (model.maskBound i hid), ?_⟩
    simp [hWidth, model.rowsOK i hid]
  · rw [hFirst]
    intro i hi j hj hne
    have hid := (hRows i hi).1
    have hjd := (hRows j hj).1
    rw [packedPair_eq hTables (model.maskBound i hid) (model.maskBound j hjd)]
    exact model.pairsOK i j hid hjd hne
  · intro result hSame _
    exact hAccept result (by rwa [hFirst] at hSame)

/-- The same width domains, precomputed once for each nonneighbor graph. -/
def residualRootWidthOptions (s : Nat) (outside : Array Nat) (width : Nat) : List Nat :=
  (List.range (2^s)).filter fun m =>
    decide (residualRootMaskCard s m = width) &&
      (residualRootOutsideTriangles s outside).all fun (a, b, c) =>
        !(m.testBit a && m.testBit b && m.testBit c)

def ResidualRootWidthOptionsValid (s : Nat) (outside : Array Nat) (options : Array (List Nat)) : Prop :=
  ∀ w : Fin (s + 1), options[w.val]?.getD [] = residualRootWidthOptions s outside w.val

private def lookupDomains (options : Array (List Nat)) (widths selected : List Nat) :
    List (Nat × List Nat) :=
  selected.map fun i => (i, options[widths[i]?.getD 0]?.getD [])

/-- Run the same width-domain search with a caller-supplied pair predicate. -/
def residualRootSelectedRowsSearch (options : Array (List Nat)) (widths selected : List Nat)
    (pairOK : Nat → Nat → Nat → Nat → Bool) (accept : (Nat → Nat) → Bool) : Bool :=
  sizedSearchWith pairOK accept selected.length (lookupDomains options widths selected) (fun _ => 0)

/-- Any genuine assignment on the selected rows is explored if it satisfies
the supplied domain, pair, and leaf tests. -/
theorem residual_root_selected_rows_search_complete {options : Array (List Nat)}
    {widths selected : List Nat} {pairOK : Nat → Nat → Nat → Nat → Bool}
    {accept : (Nat → Nat) → Bool} (masks : Nat → Nat) (hDistinct : selected.Nodup)
    (hDomain : ∀ i ∈ selected, masks i ∈ options[widths[i]?.getD 0]?.getD [])
    (hPair : ∀ i ∈ selected, ∀ j ∈ selected, i ≠ j → pairOK i j (masks i) (masks j) = true)
    (hAccept : ∀ result, (∀ i ∈ selected, result i = masks i) → accept result = true) :
    residualRootSelectedRowsSearch options widths selected pairOK accept = true := by
  have hFirst : (lookupDomains options widths selected).map Prod.fst = selected := by
    simp [lookupDomains, List.map_map, Function.comp_def]
  unfold residualRootSelectedRowsSearch
  apply sizedSearchWith_complete (masks := masks)
  · simp [lookupDomains]
  · simpa only [hFirst] using hDistinct
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact hDomain i hi
  · simpa only [hFirst] using hPair
  · intro result hSame _
    exact hAccept result (by simpa only [hFirst] using hSame)

def residualRootSizedCutCandidateWithOptions (neighbors : Array Nat) (common touching : Nat)
    (options : Array (List Nat)) (widths selected : List Nat) (accept : (Nat → Nat) → Bool) : Bool :=
  sizedSearchWith (packedPair neighbors common touching) accept selected.length
    (lookupDomains options widths selected) (fun _ => 0)

theorem residual_root_sized_cut_model_searched_with_options {s d : Nat} {outside neighbors : Array Nat}
    {budget : Nat} {masks : Nat → Nat} {common touching : Nat} {options : Array (List Nat)}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hOptions : ResidualRootWidthOptionsValid s outside options)
    (widths selected : List Nat) (hDistinct : selected.Nodup)
    (hRows : ∀ i ∈ selected, i < d ∧ residualRootMaskCard s (masks i) = widths[i]?.getD 0)
    (accept : (Nat → Nat) → Bool)
    (hAccept : ∀ result, (∀ i ∈ selected, result i = masks i) → accept result = true) :
    residualRootSizedCutCandidateWithOptions neighbors common touching options widths selected accept = true := by
  have hFirst : (lookupDomains options widths selected).map Prod.fst = selected := by
    simp [lookupDomains, List.map_map, Function.comp_def]
  unfold residualRootSizedCutCandidateWithOptions
  apply sizedSearchWith_complete (masks := masks)
  · simp [lookupDomains]
  · rwa [hFirst]
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hid, hWidth⟩ := hRows i hi
    have hBound := model.maskBound i hid
    have hRow := model.rowsOK i hid
    simp only [residualRootRowCheck, Bool.and_eq_true] at hRow
    change masks i ∈ options[widths[i]?.getD 0]?.getD []
    rw [← hWidth, hOptions ⟨residualRootMaskCard s (masks i), Nat.lt_succ_of_le (residual_root_mask_card_le_size s _)⟩]
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hBound, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨True.intro, hRow.2⟩
  · rw [hFirst]
    intro i hi j hj hne
    have hid := (hRows i hi).1
    have hjd := (hRows j hj).1
    rw [packedPair_eq hTables (model.maskBound i hid) (model.maskBound j hjd)]
    exact model.pairsOK i j hid hjd hne
  · intro result hSame _
    exact hAccept result (by rwa [hFirst] at hSame)

/-- Test one bucket of choices for the first row, with all other domains
and later search steps unchanged. -/
def residualRootSizedCutOptionsBucket (neighbors : Array Nat) (common touching : Nat)
    (options : Array (List Nat)) (widths selected : List Nat) (accept : (Nat → Nat) → Bool)
    (bucket : List Nat) : Bool :=
  match lookupDomains options widths selected with
  | [] => false
  | (i, domain) :: rest => sizedSearchWith (packedPair neighbors common touching) accept selected.length
      ((i, domain.filter bucket.contains) :: rest) (fun _ => 0)

def residualRootOptionsBucketCoverage (options : Array (List Nat)) (widths selected : List Nat)
    (buckets : List (List Nat)) : Bool :=
  match selected with
  | [] => false
  | i :: _ => (options[widths[i]?.getD 0]?.getD []).all fun m =>
      buckets.any fun bucket => bucket.contains m

/-- Search the selected rows with the first domain restricted to one checked bucket. -/
def residualRootSelectedRowsBucket (options : Array (List Nat)) (widths selected : List Nat)
    (pairOK : Nat → Nat → Nat → Nat → Bool) (accept : (Nat → Nat) → Bool) (bucket : List Nat) : Bool :=
  match lookupDomains options widths selected with
  | [] => false
  | (i, domain) :: rest => sizedSearchWith pairOK accept selected.length
      ((i, domain.filter bucket.contains) :: rest) (fun _ => 0)

theorem residual_root_selected_rows_excluded_by_buckets {options : Array (List Nat)} {widths selected : List Nat}
    {pairOK : Nat → Nat → Nat → Nat → Bool} {accept : (Nat → Nat) → Bool} {buckets : List (List Nat)}
    (hCover : residualRootOptionsBucketCoverage options widths selected buckets = true)
    (hBuckets : ∀ bucket ∈ buckets, residualRootSelectedRowsBucket options widths selected pairOK accept bucket = false) :
    residualRootSelectedRowsSearch options widths selected pairOK accept = false := by
  apply Bool.eq_false_iff.mpr
  intro hFound
  cases selected with
  | nil => simp [residualRootOptionsBucketCoverage] at hCover
  | cons i rest =>
      simp only [residualRootSelectedRowsSearch, lookupDomains, List.map_cons,
        List.length_cons, sizedSearchWith, List.any_eq_true] at hFound
      obtain ⟨m, hm, hSearch⟩ := hFound
      simp only [residualRootOptionsBucketCoverage] at hCover
      obtain ⟨bucket, hb, hmBucket⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCover m hm)
      have hRejected := hBuckets bucket hb
      have hAccepted : residualRootSelectedRowsBucket options widths (i :: rest) pairOK accept bucket = true := by
        simp only [residualRootSelectedRowsBucket, lookupDomains, List.map_cons,
          List.length_cons, sizedSearchWith, List.any_eq_true]
        exact ⟨m, List.mem_filter.mpr ⟨hm, hmBucket⟩, hSearch⟩
      rw [hAccepted] at hRejected
      contradiction

theorem residual_root_sized_cut_options_excluded_by_buckets {neighbors : Array Nat}
    {common touching : Nat} {options : Array (List Nat)} {widths selected : List Nat}
    {accept : (Nat → Nat) → Bool} {buckets : List (List Nat)}
    (hCover : residualRootOptionsBucketCoverage options widths selected buckets = true)
    (hBuckets : ∀ bucket ∈ buckets,
      residualRootSizedCutOptionsBucket neighbors common touching options widths selected accept bucket = false) :
    residualRootSizedCutCandidateWithOptions neighbors common touching options widths selected accept = false := by
  apply Bool.eq_false_iff.mpr
  intro hFound
  cases selected with
  | nil => simp [residualRootOptionsBucketCoverage] at hCover
  | cons i rest =>
      simp only [residualRootSizedCutCandidateWithOptions, lookupDomains, List.map_cons,
        List.length_cons, sizedSearchWith, List.any_eq_true] at hFound
      obtain ⟨m, hm, hSearch⟩ := hFound
      simp only [residualRootOptionsBucketCoverage] at hCover
      obtain ⟨bucket, hb, hmBucket⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCover m hm)
      have hRejected := hBuckets bucket hb
      have hAccepted :
          residualRootSizedCutOptionsBucket neighbors common touching options widths (i :: rest) accept bucket = true := by
        simp only [residualRootSizedCutOptionsBucket, lookupDomains, List.map_cons,
          List.length_cons, sizedSearchWith, List.any_eq_true]
        exact ⟨m, List.mem_filter.mpr ⟨hm, hmBucket⟩, hSearch⟩
      rw [hAccepted] at hRejected
      contradiction

end Erdos151.Order67
