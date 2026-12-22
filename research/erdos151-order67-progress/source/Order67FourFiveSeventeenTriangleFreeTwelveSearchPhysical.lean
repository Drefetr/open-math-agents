import Order67FourFiveSeventeenTriangleFreeTwelveSearch
import Order67RootedCutLargeIndependentPhysical

/-! A physical five-by-twelve cut satisfies the checked search predicates. -/
namespace Erdos151.Order67

open SimpleGraph

private theorem seventeen_triangle_free_selected_rows (widths : List Nat) (i : Nat) :
    i ∈ seventeenTriangleFreeOutsideSelected widths ↔ i < 5 := by
  unfold seventeenTriangleFreeOutsideSelected
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

private theorem seventeen_triangle_free_selected_nodup (widths : List Nat) :
    (seventeenTriangleFreeOutsideSelected widths).Nodup := by
  unfold seventeenTriangleFreeOutsideSelected
  split <;> decide

open Classical in
theorem seventeen_triangle_free_outside_search_physical {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {far near : Array Nat} {widths : List Nat}
    {eS : Fin 12 ↪ Fin n} {eN : Fin 5 ↪ Fin n}
    (hSeparate : ∀ i j, eS j ≠ eN i)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    (hWidth : ∀ i : Fin 5, (residualRootLabeledSelection G eS eN i.val).card = widths[i.val]?.getD 0) :
    seventeenTriangleFreeOutsideSearch far near widths = true := by
  let masks := rootedCutPhysicalMasks G eS eN
  unfold seventeenTriangleFreeOutsideSearch
  apply residual_root_selected_rows_search_complete masks (seventeen_triangle_free_selected_nodup widths)
  · intro i hi
    let j : Fin 5 := ⟨i, (seventeen_triangle_free_selected_rows widths i).mp hi⟩
    have hBound : masks i < 2 ^ 12 := rootMaskCode_bound _
    have hCount : residualRootMaskCard 12 (masks i) = widths[i]?.getD 0 := by
      rw [← hWidth j]
      exact residual_root_mask_code_card _
    have hMax : widths[i]?.getD 0 ≤ 12 := hCount ▸ residual_root_mask_card_le_size 12 _
    have hDom := rooted_cut_mask_options_mem hBound hMax hCount
    have hRow := rooted_cut_single_independent_of_physical hGc hSeparate hFar j
    unfold seventeenTriangleFreeOutsideOptions
    rw [Array.getElem?_map]
    cases hOptions : (rootedCutMaskOptions 12)[widths[i]?.getD 0]? with
    | none => simp [hOptions] at hDom
    | some opts =>
        simp only [hOptions, Option.map_some, Option.getD_some, List.mem_filter] at hDom ⊢
        exact ⟨hDom, hRow⟩
  · intro i hi j hj hne
    exact rooted_cut_packed_physical_pair_of_separate hG hGc near far eS eN hSeparate hNear hFar
      (i := ⟨i, (seventeen_triangle_free_selected_rows widths i).mp hi⟩)
      (j := ⟨j, (seventeen_triangle_free_selected_rows widths j).mp hj⟩) (fun h => hne (congrArg Fin.val h))
  · intro result hSame
    exact rooted_cut_large_independent_of_physical hGc hSeparate hNear hFar result
      (fun i hi => hSame i ((seventeen_triangle_free_selected_rows widths i).mpr hi))

end Erdos151.Order67
