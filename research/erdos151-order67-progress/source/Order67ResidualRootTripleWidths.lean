import Order67ResidualRootWidths

/-! Rooted width certificates with selected independent triples. -/
namespace Erdos151.Order67

/-- Every independent triple of root neighbors meets every nonneighbor
of the root. -/
def ResidualRootTripleColumns (s d : Nat) (neighbors : Array Nat) (masks : Nat → Nat) : Prop :=
  ∀ (i j k : Fin d) (z : Fin s), i < j → j < k →
    residualRootAdj neighbors i.val j.val = false →
    residualRootAdj neighbors i.val k.val = false →
    residualRootAdj neighbors j.val k.val = false →
    ((masks i.val).testBit z.val || (masks j.val).testBit z.val || (masks k.val).testBit z.val) = true

private def tripleSelectionCheck (d : Nat) (neighbors : Array Nat) (selected : List Nat)
    (triples : List (Nat × Nat × Nat)) : Bool :=
  triples.all fun (i, j, k) =>
    decide (i < j ∧ j < k ∧ k < d) &&
      (selected.contains i && selected.contains j && selected.contains k) &&
      (!residualRootAdj neighbors i j && !residualRootAdj neighbors i k && !residualRootAdj neighbors j k)

private def tripleColumnsCheck (s : Nat) (triples : List (Nat × Nat × Nat)) (masks : Nat → Nat) : Bool :=
  triples.all fun (i, j, k) => (List.range s).all fun z =>
    (masks i).testBit z || (masks j).testBit z || (masks k).testBit z

private theorem triple_columns_check_of_model {s d : Nat} {neighbors : Array Nat} {masks : Nat → Nat}
    {selected : List Nat} {triples : List (Nat × Nat × Nat)}
    (hCols : ResidualRootTripleColumns s d neighbors masks)
    (hTriples : tripleSelectionCheck d neighbors selected triples = true)
    (result : Nat → Nat) (hSame : ∀ i ∈ selected, result i = masks i) :
    tripleColumnsCheck s triples result = true := by
  apply List.all_eq_true.mpr
  intro (i, j, k) hMem
  have hValid := List.all_eq_true.mp hTriples (i, j, k) hMem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true'] at hValid
  obtain ⟨⟨⟨hij, hjk, hkd⟩, ⟨⟨hi, hj⟩, hk⟩⟩, ⟨⟨hIJ, hIK⟩, hJK⟩⟩ := hValid
  apply List.all_eq_true.mpr
  intro z hz
  rw [hSame i hi, hSame j hj, hSame k hk]
  exact hCols ⟨i, hij.trans (hjk.trans hkd)⟩ ⟨j, hjk.trans hkd⟩ ⟨k, hkd⟩
    ⟨z, List.mem_range.mp hz⟩ hij hjk hIJ hIK hJK

def residualRootOneWidthCheckWithTriples (s d : Nat) (outside neighbors : Array Nat)
    (common touching : Nat) (widths selected : List Nat) (triples : List (Nat × Nat × Nat)) : Bool :=
  decide selected.Nodup && selected.all (fun i => decide (i < d)) &&
    tripleSelectionCheck d neighbors selected triples &&
    (if triples.isEmpty then
      !residualRootSizedCutCandidate s d outside neighbors common touching widths selected
    else
      !residualRootSizedCutCandidateWith s d outside neighbors common touching widths selected
        (tripleColumnsCheck s triples))

theorem residual_root_one_width_excluded_with_triples {s d : Nat} {outside neighbors : Array Nat}
    {budget : Nat} {masks : Nat → Nat} {common touching : Nat}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hCols : ResidualRootTripleColumns s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (widths selected : List Nat) (triples : List (Nat × Nat × Nat))
    (hWidth : ∀ i ∈ selected, i < d → residualRootMaskCard s (masks i) = widths[i]?.getD 0)
    (hChecked : residualRootOneWidthCheckWithTriples s d outside neighbors common touching
      widths selected triples = true) : False := by
  simp only [residualRootOneWidthCheckWithTriples, Bool.and_eq_true, decide_eq_true_eq] at hChecked
  obtain ⟨⟨⟨hDistinct, hIndices⟩, hTriples⟩, hSearch⟩ := hChecked
  have hRows (i : Nat) (hi : i ∈ selected) : i < d ∧
      residualRootMaskCard s (masks i) = widths[i]?.getD 0 := by
    have hid := of_decide_eq_true (List.all_eq_true.mp hIndices i hi)
    exact ⟨hid, hWidth i hi hid⟩
  cases hEmpty : triples.isEmpty
  · have hFound := residual_root_sized_cut_model_searched_with model hTables widths selected
      hDistinct hRows (tripleColumnsCheck s triples) (triple_columns_check_of_model hCols hTriples)
    simp [hEmpty, hFound] at hSearch
  · have hFound := residual_root_sized_cut_model_searched model hTables widths selected hDistinct hRows
    simp [hEmpty, hFound] at hSearch

/-- The width, selected row order, and independent triples used by one check. -/
abbrev ResidualRootTripleWidthWitness := List Nat × List Nat × List (Nat × Nat × Nat)

def residualRootTripleWidthWitnessCheck (s d : Nat) (outside neighbors : Array Nat)
    (common touching : Nat) (witnesses : List ResidualRootTripleWidthWitness) : Bool :=
  witnesses.all fun (widths, rows, triples) =>
    residualRootOneWidthCheckWithTriples s d outside neighbors common touching widths rows triples

theorem residual_root_width_witnesses_exclude {s d : Nat} {outside neighbors : Array Nat}
    {budget : Nat} {masks : Nat → Nat} {common touching : Nat}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hCols : ResidualRootTripleColumns s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (witnesses : List ResidualRootTripleWidthWitness)
    (hCover : ((List.range d).map fun i => residualRootMaskCard s (masks i)) ∈ witnesses.map Prod.fst)
    (hChecked : residualRootTripleWidthWitnessCheck s d outside neighbors common touching witnesses = true) :
    False := by
  obtain ⟨⟨widths, rows, triples⟩, hMem, hWidths⟩ := List.mem_map.mp hCover
  change widths = ((List.range d).map fun i => residualRootMaskCard s (masks i)) at hWidths
  apply residual_root_one_width_excluded_with_triples model hCols hTables widths rows triples
  · intro i _ hi
    rw [hWidths]
    simp [hi]
  · exact List.all_eq_true.mp hChecked _ hMem

/-- Widths at unselected rows play no role in a checked witness. -/
def residualRootTripleWidthCovered (widths : List Nat) (witnesses : List ResidualRootTripleWidthWitness) : Bool :=
  witnesses.any fun (checked, rows, _) => rows.all fun i => checked[i]?.getD 0 == widths[i]?.getD 0

theorem residual_root_covered_width_witnesses_exclude {s d : Nat} {outside neighbors : Array Nat}
    {budget : Nat} {masks : Nat → Nat} {common touching : Nat}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hCols : ResidualRootTripleColumns s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (witnesses : List ResidualRootTripleWidthWitness)
    (hCover : residualRootTripleWidthCovered
      ((List.range d).map fun i => residualRootMaskCard s (masks i)) witnesses = true)
    (hChecked : residualRootTripleWidthWitnessCheck s d outside neighbors common touching witnesses = true) :
    False := by
  obtain ⟨⟨widths, rows, triples⟩, hMem, hSame⟩ := List.any_eq_true.mp hCover
  apply residual_root_one_width_excluded_with_triples model hCols hTables widths rows triples
  · intro i hi hid
    have hAt := beq_iff_eq.mp (List.all_eq_true.mp hSame i hi)
    simpa [hid] using hAt.symm
  · exact List.all_eq_true.mp hChecked _ hMem

/-- Evaluate the witnesses using the same precomputed row options at every width. -/
def residualRootTripleWidthWitnessCheckWithOptions (s d : Nat) (neighbors : Array Nat)
    (common touching : Nat) (options : Array (List Nat)) (witnesses : List ResidualRootTripleWidthWitness) : Bool :=
  witnesses.all fun (widths, rows, triples) =>
    decide rows.Nodup && rows.all (fun i => decide (i < d)) &&
      tripleSelectionCheck d neighbors rows triples &&
      !residualRootSizedCutCandidateWithOptions neighbors common touching options widths rows
        (tripleColumnsCheck s triples)

theorem residualRootTripleWidthWitnessCheckWithOptions_append (s d : Nat) (neighbors : Array Nat)
    (common touching : Nat) (options : Array (List Nat)) (A B : List ResidualRootTripleWidthWitness) :
    residualRootTripleWidthWitnessCheckWithOptions s d neighbors common touching options (A ++ B) =
      (residualRootTripleWidthWitnessCheckWithOptions s d neighbors common touching options A &&
        residualRootTripleWidthWitnessCheckWithOptions s d neighbors common touching options B) := by
  simp [residualRootTripleWidthWitnessCheckWithOptions]

def residualRootTripleWidthBucketCheck (s d : Nat) (neighbors : Array Nat) (common touching : Nat)
    (options : Array (List Nat)) (witness : ResidualRootTripleWidthWitness) (bucket : List Nat) : Bool :=
  let (widths, rows, triples) := witness
  decide rows.Nodup && rows.all (fun i => decide (i < d)) &&
    tripleSelectionCheck d neighbors rows triples &&
    !residualRootSizedCutOptionsBucket neighbors common touching options widths rows
      (tripleColumnsCheck s triples) bucket

theorem residual_root_triple_width_witness_checked_by_buckets {s d : Nat} {neighbors : Array Nat}
    {common touching : Nat} {options : Array (List Nat)} {witness : ResidualRootTripleWidthWitness}
    {buckets : List (List Nat)} (hNonempty : buckets ≠ [])
    (hCover : residualRootOptionsBucketCoverage options witness.1 witness.2.1 buckets = true)
    (hChecked : ∀ bucket ∈ buckets, residualRootTripleWidthBucketCheck s d neighbors common touching options
      witness bucket = true) :
    residualRootTripleWidthWitnessCheckWithOptions s d neighbors common touching options [witness] = true := by
  obtain ⟨widths, rows, triples⟩ := witness
  obtain ⟨bucket, hb⟩ := List.exists_mem_of_ne_nil buckets hNonempty
  have hWell := hChecked bucket hb
  simp only [residualRootTripleWidthBucketCheck, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hWell
  have hAll : ∀ bucket ∈ buckets,
      residualRootSizedCutOptionsBucket neighbors common touching options widths rows
        (tripleColumnsCheck s triples) bucket = false := by
    intro b hb'
    have h := hChecked b hb'
    simp only [residualRootTripleWidthBucketCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  have hExcluded := residual_root_sized_cut_options_excluded_by_buckets hCover hAll
  simp [residualRootTripleWidthWitnessCheckWithOptions, hWell.1.1.1, hWell.1.1.2, hWell.1.2, hExcluded]

theorem residual_root_covered_width_witnesses_exclude_with_options {s d : Nat}
    {outside neighbors : Array Nat} {budget : Nat} {masks : Nat → Nat}
    {common touching : Nat} {options : Array (List Nat)}
    (model : ResidualRootCutModel s d outside neighbors budget masks)
    (hCols : ResidualRootTripleColumns s d neighbors masks)
    (hTables : ResidualRootPackedTablesValid s outside common touching)
    (hOptions : ResidualRootWidthOptionsValid s outside options)
    (witnesses : List ResidualRootTripleWidthWitness)
    (hCover : residualRootTripleWidthCovered
      ((List.range d).map fun i => residualRootMaskCard s (masks i)) witnesses = true)
    (hChecked : residualRootTripleWidthWitnessCheckWithOptions s d neighbors common touching options
      witnesses = true) : False := by
  obtain ⟨⟨widths, rows, triples⟩, hMem, hSame⟩ := List.any_eq_true.mp hCover
  have hCheck := List.all_eq_true.mp hChecked _ hMem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
  obtain ⟨⟨⟨hDistinct, hIndices⟩, hTriples⟩, hSearch⟩ := hCheck
  have hRows (i : Nat) (hi : i ∈ rows) : i < d ∧
      residualRootMaskCard s (masks i) = widths[i]?.getD 0 := by
    have hid := of_decide_eq_true (List.all_eq_true.mp hIndices i hi)
    have hAt := beq_iff_eq.mp (List.all_eq_true.mp hSame i hi)
    exact ⟨hid, by simpa [hid] using hAt.symm⟩
  have hFound := residual_root_sized_cut_model_searched_with_options model hTables hOptions widths rows
    hDistinct hRows (tripleColumnsCheck s triples) (triple_columns_check_of_model hCols hTriples)
  simp [hFound] at hSearch

end Erdos151.Order67
