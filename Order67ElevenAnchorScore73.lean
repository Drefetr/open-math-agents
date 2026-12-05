import Order67ElevenAnchorTwoActive
import Order67ElevenAnchorScore73Profile
import Order67ElevenAnchorRemainingShapes

/-! The score-72 row remaining after the physical shape exclusions has only two unsaturated anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem effective_floor_at_local_eleven_ge_seventy_three
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    73 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  let S := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
  let R := residue (G := G) I
  let E := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  change 73 ≤ S
  by_contra! hSmall
  have hCut : S ≤ 73 := by omega
  have hProfile : [S, R.card, E, c 0, c 1, c 2, c 3] ∈ elevenAnchorProfiles73 :=
    eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  have hShape : (R.card = 5 ∧ E = 5) ∨ (R.card = 6 ∧ E = 9) :=
    (eleven_anchor_remaining_shapes hG hNo14 hI hLocal hSize hCut).2
  apply (Nat.not_le_of_gt hSmall)
  apply eleven_remaining_score_ge_seventy_three hProfile hShape
  intro hNine hTwo
  have hCount (j : Fin 4) : (I.filter fun t => (privateGroup (G := G) I t).card = j.val).card = c j := by
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    refine and_congr_right fun ht => ?_
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ht]
    exact Fin.val_inj
  have hcTwo : (I.filter fun t => (privateGroup (G := G) I t).card = 2).card = c 2 :=
    hCount 2
  have hpTwo : 0 < (I.filter fun t => (privateGroup (G := G) I t).card = 2).card :=
    hcTwo.symm ▸ hTwo
  obtain ⟨b, hb⟩ := card_pos.mp hpTwo
  have hpNine : (I.filter fun t => (privateGroup (G := G) I t).card = 3).card = 9 :=
    (hCount 3).trans hNine
  exact eleven_anchor_nine_saturated_residue_le_four hG hNo14 hI hLocal hSize hpNine
      ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩

end Erdos151.Order67
