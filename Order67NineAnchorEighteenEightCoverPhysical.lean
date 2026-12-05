import Order67NineAnchorEighteenEightCover
import Order67NineAnchorEighteenUntouchedEight

/-! The masks of the retained anchors cover every forced pair in the labeled eight-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

noncomputable def eightUntouchedMaskList (G : SimpleGraph (Fin 67)) {T : Finset (Fin 67)}
    (e : Fin 8 ≃ T) (I : Finset (Fin 67)) (a : Fin 67) : List Nat :=
  (I.erase a).sort.map (fun b => rootMaskCode (eightUntouchedSupport G e b))

open Classical in
theorem eight_untouched_mask_usage {G : SimpleGraph (Fin 67)} {I T : Finset (Fin 67)}
    (e : Fin 8 ≃ T) (a : Fin 67) (x : Fin 8) :
    (eightUntouchedMaskList G e I a).countP (fun m => m.testBit x.val) =
      ((ordinaryNeighbors (G := G) I (e x).val).erase a).card := by
  rw [← eight_untouched_support_usage e a x]
  simp only [eightUntouchedMaskList, List.countP_map, Function.comp_def, rootMaskCode_testBit]

open Classical in
theorem eight_untouched_mask_options {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    {I T : Finset (Fin 67)} (hG : G.CliqueFree 4) (e : Fin 8 ≃ T) (rows : Array Nat)
    (hAdj : ∀ j k, G.Adj (e j).val (e k).val ↔ (atlasGraphOfRows rows).Adj j k)
    (a : Fin 67) : ∀ m ∈ eightUntouchedMaskList G e I a, m ∈ eightCoverOptions rows := by
  intro m hm
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
  let eS := e.toEmbedding.trans (Function.Embedding.subtype _)
  let eN : Fin 1 ↪ Fin 67 := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  have hSupport : residualRootLabeledSelection G eS eN 0 = eightUntouchedSupport G e b := by
    ext j
    simp [residualRootLabeledSelection, eightUntouchedSupport, eS, eN]
    rfl
  have hRow := rooted_cut_packed_physical_row hG rows eS eN hAdj (0 : Fin 1)
  change (rootedCutPackedTables 8 rows).row.testBit
    (rootMaskCode (residualRootLabeledSelection G eS eN 0)) = true at hRow
  rw [hSupport] at hRow
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (rootMaskCode_bound _), hRow⟩

open Classical in
theorem eight_untouched_mask_pairs {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67} (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hP : (privateGroup (G := G) I a).card = 3)
    (e : Fin 8 ≃ tenAnchorUntouched G I (privateGroup (G := G) I a)) (rows : Array Nat)
    (hAdj : ∀ j k, G.Adj (e j).val (e k).val ↔ (atlasGraphOfRows rows).Adj j k) :
    ∀ p ∈ eightCoverPairs rows, ∃ m ∈ eightUntouchedMaskList G e I a, eightCoverContains m p = true := by
  rintro ⟨u, v⟩ hp
  obtain ⟨hPair, hForced⟩ := List.mem_filter.mp hp
  obtain ⟨hu, hv, _⟩ := (residual_root_pairs_membership 8 u v).mp hPair
  simp only [eightCoverForced, Bool.and_eq_true] at hForced
  obtain ⟨z, hz, hZ⟩ := List.any_eq_true.mp hForced.1.2
  obtain ⟨w, hw, hW⟩ := List.any_eq_true.mp hForced.2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hZ hW
  let U : Fin 8 := ⟨u, hu⟩
  let V : Fin 8 := ⟨v, hv⟩
  let Z : Fin 8 := ⟨z, List.mem_range.mp hz⟩
  let W : Fin 8 := ⟨w, List.mem_range.mp hw⟩
  have hHit {j k : Fin 8} (h : residualRootAdj rows j.val k.val = true) : G.Adj (e j).val (e k).val :=
    (hAdj j k).mpr ((residualRootAdj_iff rows j k).mp h)
  have hMiss {j k : Fin 8} (h : residualRootAdj rows j.val k.val = false) : ¬G.Adj (e k).val (e j).val := by
    intro hPhysical
    have hb := (residualRootAdj_iff rows j k).mpr ((hAdj j k).mp hPhysical.symm)
    rw [h] at hb
    contradiction
  obtain ⟨b, hb, hUb, hVb⟩ := nine_anchor_three_private_forced_pair hNo14 hI hSize ha hP
    (e U).property (e V).property (e W).property (hHit (j := U) (k := V) hForced.1.1)
    (hHit (j := U) (k := Z) hZ.1) (hHit (j := V) (k := Z) hZ.2)
    (hMiss (j := U) (k := W) hW.1) (hMiss (j := V) (k := W) hW.2)
  let S := eightUntouchedSupport G e b
  have hbSort : b ∈ (I.erase a).sort := by simpa using hb
  refine ⟨rootMaskCode S, List.mem_map.mpr ⟨b, hbSort, rfl⟩, ?_⟩
  simp only [eightCoverContains, Bool.and_eq_true]
  exact ⟨(rootMaskCode_testBit S U).trans (decide_eq_true (mem_filter.mpr ⟨mem_univ _, hUb.symm⟩)),
    (rootMaskCode_testBit S V).trans (decide_eq_true (mem_filter.mpr ⟨mem_univ _, hVb.symm⟩))⟩

open Classical in
theorem eight_untouched_mask_large_count {G : SimpleGraph (Fin 67)} {I T : Finset (Fin 67)}
    (hTR : T ⊆ residue (G := G) I) (e : Fin 8 ≃ T) (a : Fin 67)
    (hSmall : ∀ b ∈ I, 3 ≤ (tenAnchorLink (G := G) I b).card → (privateGroup (G := G) I b).card = 1)
    (hOne : (I.filter fun b => (privateGroup (G := G) I b).card = 1).card ≤ 2) :
    (eightUntouchedMaskList G e I a).countP eightCoverLarge ≤ 2 := by
  rw [eightUntouchedMaskList, List.countP_map, List.countP_eq_length_filter]
  let L := (I.erase a).sort.filter (fun b => eightCoverLarge (rootMaskCode (eightUntouchedSupport G e b)))
  change L.length ≤ 2
  have hNodup : L.Nodup := ((I.erase a).sort_nodup _).filter _
  rw [← List.toFinset_card_of_nodup hNodup]
  apply le_trans (card_le_card ?_) hOne
  intro b hb
  obtain ⟨hbI, hbLarge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
  have hbErase : b ∈ I.erase a := by simpa using hbI
  have hbI' := mem_of_mem_erase hbErase
  change eightCoverLarge (rootMaskCode (eightUntouchedSupport G e b)) = true at hbLarge
  simp only [eightCoverLarge, residual_root_mask_code_card, decide_eq_true_eq] at hbLarge
  exact mem_filter.mpr ⟨hbI', hSmall b hbI' (hbLarge.trans (eight_untouched_support_card_le_link hTR e b))⟩

end Erdos151.Order67
