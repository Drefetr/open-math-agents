import Order67ElevenAnchorCatalogueSizes
import Order67ElevenAnchorCappedRecords
import Order67ElevenAnchorCriticalTriples
import Order67ElevenAnchorFiveFullLink
import Order67ElevenAnchorOrdinaryRecordCaps
import Order67ElevenAnchorResidualAtlasCases

/-! Check the ordinary links of a five-vertex five-edge residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def elevenFiveFiveRecordAccept (rows : Fin 5 → Nat)
    (triples : List (List (Fin 5 × Fin 5))) (records : List (Nat × Nat)) : Bool :=
  let p := fun k => (elevenRecordAt records k).1
  let a := fun k => (elevenRecordAt records k).2
  decide (records ≠ elevenFiveFullLinkRecord) &&
    elevenGlobalCoverageCheck (z := 5) a && elevenSizeTwoSharedLinkCheck (z := 5) p a &&
    elevenCriticalTriplesCheck triples a && elevenUniqueLinkSizeCheck (z := 5) p a &&
    elevenGlobalUniqueCheck rows p a

def elevenFiveFiveSearch (rows : Fin 5 → Nat) (sizes : List Nat) : Bool :=
  elevenCappedAnchorSearch rows (elevenFiveFiveRecordAccept rows (elevenCriticalTriples rows))
    [] 0 55 sizes

def elevenFiveFiveHeadSearch (rows : Fin 5 → Nat) (p mask : Nat) (tail : List Nat) : Bool :=
  elevenCappedAnchorHeadSearch rows (elevenFiveFiveRecordAccept rows (elevenCriticalTriples rows))
    p mask 55 tail

theorem eleven_five_five_search_false_of_heads (rows : Fin 5 → Nat) (p : Nat) (tail : List Nat)
    (h : ∀ m : Fin 32, elevenFiveFiveHeadSearch rows p m.val tail = false) :
    elevenFiveFiveSearch rows (p :: tail) = false :=
  eleven_capped_anchor_search_false_of_heads rows _ p 55 tail h

def elevenFiveFiveSmallProfiles : List (List Nat) :=
  [[0, 2] ++ List.replicate 9 3, [1, 2] ++ List.replicate 9 3,
    [1, 2, 2] ++ List.replicate 8 3, [1, 1] ++ List.replicate 9 3]

theorem eleven_five_five_profile_split : ∀ sizes ∈ elevenCatalogueSizeLists 5 5,
    sizes = [2, 2, 2, 2] ++ List.replicate 7 3 ∨ sizes ∈ elevenFiveFiveSmallProfiles := by
  have h : (elevenCatalogueSizeLists 5 5).all (fun s =>
      decide (s = [2, 2, 2, 2] ++ List.replicate 7 3 ∨ s ∈ elevenFiveFiveSmallProfiles)) = true := by
    decide +kernel
  exact fun sizes hs => of_decide_eq_true (List.all_eq_true.mp h sizes hs)

def ElevenFiveFiveChecks : Prop :=
  ∀ i : Fin 14, i.val ∈ elevenResidueAtlasGood5 →
    ((atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 5 →
    ∀ sizes ∈ elevenCatalogueSizeLists 5 5,
      elevenFiveFiveSearch (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[]))
        sizes = false

open Classical in
theorem eleven_anchor_five_five_excluded_of_checks (hChecks : ElevenFiveFiveChecks)
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 5)
    (he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 5) : False := by
  obtain ⟨i, hi, f, hAdj⟩ := eleven_anchor_residue_atlas_five hG hNo14 hI hLocal hSize hCut hz
  let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
  let A := (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ
  let iso : B ≃g A := ⟨Equiv.refl _, by intro x y; exact (hAdj x y).symm⟩
  have hB : B.edgeFinset.card = 5 := (eleven_anchor_labeled_residue_edges f).trans he
  have hA : A.edgeFinset.card = 5 := iso.card_edgeFinset_eq.symm.trans hB
  let g : Fin 11 ≃ (I : Set (Fin 67)) :=
    (Fintype.equivFinOfCardEq (by simpa using hSize)).symm
  obtain ⟨g', hSizes, hRecord⟩ :=
    eleven_anchor_atlas_catalogue_record_mem hG hNo14 hI hLocal hSize hCut f g
      (atlasLevel5Rows[i.val]?.getD #[]) hAdj hB
  let rows := elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[])
  let r : Fin 11 → Nat × Nat := fun k =>
    ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
  let records := List.ofFn r
  let sizes := records.map Prod.fst
  let p := fun k => (elevenRecordAt records k).1
  let a := fun k => (elevenRecordAt records k).2
  have hAt (k : Fin 11) : elevenRecordAt records k = r k := by
    fin_cases k <;> simp [records, elevenRecordAt]
  have hP : p = fun k => (r k).1 := funext fun k => congrArg Prod.fst (hAt k)
  have hL : a = fun k => (r k).2 := funext fun k => congrArg Prod.snd (hAt k)
  have hDuplicate : elevenSizeTwoSharedLinkCheck (z := 5) p a = true := by
    rw [hP, hL]
    exact eleven_actual_size_two_shared_link_check hNo14 hI hSize f g'
  have hConditioned : elevenUniqueLinkSizeCheck (z := 5) p a = true := by
    rw [hP, hL]
    exact eleven_actual_unique_link_size_check hG hNo14 hI hSize f g'
  have hBound : (records.map (elevenAnchorRecordCost 5)).sum ≤ 55 := by
    have hRow (k : Fin 11) : elevenAnchorRecordCost 5 (r k) ≤ 5 := by
      simpa [elevenAnchorRecordCost] using
        (card_le_univ (maskFinset (n := 5) (r k).2))
    have h := sum_le_sum (s := (univ : Finset (Fin 11))) (fun k _ => hRow k)
    simpa only [records, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h
  change records ∈ elevenCompleteRecordCandidates rows 5 sizes at hRecord
  obtain ⟨hSorted, hRecordChecks⟩ := List.mem_filter.mp hRecord
  simp only [Bool.and_eq_true, elevenGlobalCandidateCheck] at hRecordChecks
  obtain ⟨⟨hResidual, ⟨⟨⟨hCover, hUnique⟩, _⟩, _⟩⟩, _⟩ := hRecordChecks
  have hTriples := eleven_critical_triples_of_residual_replacement rows a hResidual
  have hCapped := eleven_capped_anchor_records_complete rows hSorted hBound
  have hFull : records = elevenFiveFullLinkRecord := by
    by_contra hNe
    have hAccept :
        elevenFiveFiveRecordAccept rows (elevenCriticalTriples rows) records = true := by
      change (decide (records ≠ elevenFiveFullLinkRecord) && elevenGlobalCoverageCheck (z := 5) a &&
        elevenSizeTwoSharedLinkCheck (z := 5) p a &&
        elevenCriticalTriplesCheck (elevenCriticalTriples rows) a &&
        elevenUniqueLinkSizeCheck (z := 5) p a && elevenGlobalUniqueCheck rows p a) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hNe, hCover⟩, hDuplicate⟩, hTriples⟩, hConditioned⟩, hUnique⟩
    have hYes : elevenFiveFiveSearch rows sizes = true :=
      eleven_capped_anchor_search_complete rows _ [] hCapped hAccept
    have hNo : elevenFiveFiveSearch rows sizes = false := hChecks i hi hA sizes hSizes
    have hAbsurd : false = true := hNo.symm.trans hYes
    cases hAbsurd
  exact eleven_anchor_five_full_link_record_impossible hG hNo14 hI hSize f g' hFull

end Erdos151.Order67
