import Order67ElevenAnchorSizeAlignment
import Order67ElevenAnchorCataloguePhysical
import Order67ElevenAnchorResidualLabels

/-! Read the arithmetic profile from the same size list used in the replay. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenSizeCount (sizes : List Nat) (j : Nat) : Nat :=
  ((univ : Finset (Fin 11)).filter fun k => sizes[k.val]?.getD 0 = j).card

open Classical in
theorem eleven_anchor_size_count_eq_group_count
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (g : Fin 11 ≃ (I : Set (Fin 67))) (j : Fin 4) :
    elevenSizeCount (List.ofFn fun k : Fin 11 =>
      (privateGroup (G := G) I (g k).1).card) j.val =
      elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) j := by
  let sizes := List.ofFn fun k : Fin 11 => (privateGroup (G := G) I (g k).1).card
  have hAt : ∀ k : Fin 11, sizes[k.val]?.getD 0 =
      (privateGroup (G := G) I (g k).1).card := by
    intro k
    fin_cases k <;> simp [sizes]
  unfold elevenSizeCount elevenAnchorGroupCount
  rw [show ((univ : Finset (Fin 11)).filter fun k => sizes[k.val]?.getD 0 = j.val) =
      ((univ : Finset (Fin 11)).filter fun k =>
        elevenAnchorPrivateSize G I (g k).1 = j) by
    ext k
    simp only [mem_filter, mem_univ, true_and, hAt k]
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize (g k).property]
    exact Fin.val_inj]
  convert eleven_anchor_anchor_filter_card g (fun a => elevenAnchorPrivateSize G I a = j) using 1 <;>
    congr 1 <;> ext x <;> simp

open Classical in
theorem eleven_anchor_atlas_profile_record_mem
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z edges : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (code : Array Nat)
    (hAdj : ∀ i j, G.Adj (f i).1 (f j).1 ↔
      ((atlasGraphOfRows (n := z) code)ᶜ).Adj i j)
    (hEdges : (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))).edgeFinset.card = edges) :
    ∃ g' : Fin 11 ≃ (I : Set (Fin 67)),
      let records := List.ofFn fun k : Fin 11 =>
        ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
      let sizes := records.map Prod.fst
      [∑ x ∈ univ \ I, min (bareContacts G I x) 2, z, edges,
        elevenSizeCount sizes 0, elevenSizeCount sizes 1,
        elevenSizeCount sizes 2, elevenSizeCount sizes 3] ∈ elevenAnchorProfiles73 ∧
      sizes ∈ elevenSortedSizeLists 11 0 ∧
      records ∈ elevenCompleteRecordCandidates (elevenAtlasResidualRow (z := z) code) edges sizes := by
  obtain ⟨g', hsizes, hrecords⟩ := eleven_anchor_atlas_sorted_size_record_mem
    hG hNo14 hI hLocal hSize f g code hAdj hEdges
  refine ⟨g', ?_, hsizes, hrecords⟩
  have hz : (residue (G := G) I).card = z := by
    have h := Fintype.card_congr f
    simpa using h.symm
  have he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = edges := by
    have h := eleven_anchor_labeled_residue_edges f
    exact h.symm.trans hEdges
  have hc (j : Fin 4) := eleven_anchor_size_count_eq_group_count hNo14 hI hSize g' j
  have hc0 : elevenSizeCount (List.ofFn fun k : Fin 11 =>
      (privateGroup (G := G) I (g' k).1).card) 0 =
      elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 0 := by simpa using hc 0
  have hc1 : elevenSizeCount (List.ofFn fun k : Fin 11 =>
      (privateGroup (G := G) I (g' k).1).card) 1 =
      elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 1 := by simpa using hc 1
  have hc2 : elevenSizeCount (List.ofFn fun k : Fin 11 =>
      (privateGroup (G := G) I (g' k).1).card) 2 =
      elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 2 := by simpa using hc 2
  have hc3 : elevenSizeCount (List.ofFn fun k : Fin 11 =>
      (privateGroup (G := G) I (g' k).1).card) 3 =
      elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) 3 := by simpa using hc 3
  have hcat := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hcut
  simpa only [List.map_ofFn, Function.comp_def, hz, he, hc0, hc1, hc2, hc3] using hcat

end Erdos151.Order67
