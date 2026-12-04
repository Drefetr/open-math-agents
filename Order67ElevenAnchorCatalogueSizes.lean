import Order67ElevenAnchorProfileAlignment

/-! Select replay size lists admitted by the checked arithmetic catalogue. -/

namespace Erdos151.Order67

def elevenProfileFits (z edges : Nat) (sizes : List Nat) : Bool :=
  elevenAnchorProfiles73.any fun row =>
    decide (row[1]?.getD 0 = z ∧ row[2]?.getD 0 = edges ∧
      row[3]?.getD 0 = elevenSizeCount sizes 0 ∧
      row[4]?.getD 0 = elevenSizeCount sizes 1 ∧
      row[5]?.getD 0 = elevenSizeCount sizes 2 ∧
      row[6]?.getD 0 = elevenSizeCount sizes 3)

def elevenCatalogueSizeLists (z edges : Nat) : List (List Nat) :=
  (elevenSortedSizeLists 11 0).filter (elevenProfileFits z edges)

theorem eleven_catalogue_size_lists_complete {effective z edges : Nat} {sizes : List Nat}
    (hSizes : sizes ∈ elevenSortedSizeLists 11 0)
    (hProfile : [effective, z, edges, elevenSizeCount sizes 0,
      elevenSizeCount sizes 1, elevenSizeCount sizes 2, elevenSizeCount sizes 3] ∈
      elevenAnchorProfiles73) :
    sizes ∈ elevenCatalogueSizeLists z edges := by
  apply List.mem_filter.mpr
  refine ⟨hSizes, ?_⟩
  unfold elevenProfileFits
  apply List.any_eq_true.mpr
  refine ⟨_, hProfile, ?_⟩
  simp

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_atlas_catalogue_record_mem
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
      sizes ∈ elevenCatalogueSizeLists z edges ∧
      records ∈ elevenCompleteRecordCandidates (elevenAtlasResidualRow (z := z) code) edges sizes := by
  obtain ⟨g', hProfile, hSizes, hRecords⟩ := eleven_anchor_atlas_profile_record_mem
    hG hNo14 hI hLocal hSize hcut f g code hAdj hEdges
  exact ⟨g', eleven_catalogue_size_lists_complete hSizes hProfile, hRecords⟩

end Erdos151.Order67
