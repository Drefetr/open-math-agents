import Order67ElevenAnchorRemainingShapes
import Order67ElevenAnchorTwoActive
import Order67ElevenAnchorThreeProfileRows
import Order67ElevenAnchorSixNine

/-! Combine the physical six-vertex exclusion with the five-vertex link count. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_final_three_profiles
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    let s := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
    let R := residue (G := G) I
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    s = 73 ∧ R.card = 5 ∧ e = 5 ∧ [s,R.card,e,c 0,c 1,c 2,c 3] ∈
      [[73,5,5,0,0,4,7], [73,5,5,0,1,2,8], [73,5,5,0,2,0,9]] := by
  classical
  dsimp only
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  have hShape := (eleven_anchor_remaining_shapes hG hNo14 hI hLocal hSize hCut).2
  obtain ⟨hFive, hEdges⟩ := hShape.resolve_right (fun h =>
    eleven_anchor_six_nine_excluded hG hNo14 hI hLocal hSize hCut h.1 h.2)
  have hCount (j : Fin 4) : (I.filter fun t => (privateGroup (G := G) I t).card = j.val).card = c j := by
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    refine and_congr_right fun ht => ?_
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ht]
    exact Fin.val_inj
  have hNarrow : ¬ (c 3 = 9 ∧ 0 < c 2) := by
    rintro ⟨hNine, hTwo⟩
    have hcTwo : (I.filter fun t => (privateGroup (G := G) I t).card = 2).card = c 2 :=
      hCount 2
    have hpTwo : 0 < (I.filter fun t => (privateGroup (G := G) I t).card = 2).card :=
      hcTwo.symm ▸ hTwo
    obtain ⟨b, hb⟩ := card_pos.mp hpTwo
    have hBound := eleven_anchor_nine_saturated_residue_le_four hG hNo14 hI hLocal hSize
      ((hCount 3).trans hNine) ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    exact (by decide : ¬ 5 ≤ 4) (hFive.ge.trans hBound)
  obtain ⟨hScore, hRows⟩ := eleven_five_five_live_rows hProfile hFive hEdges hNarrow
  exact ⟨hScore, hFive, hEdges, hRows⟩

end Erdos151.Order67
