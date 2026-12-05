import Order67ElevenAnchorTwoProfiles
import Order67ElevenAnchorTwoOnes

/-! The single arithmetic profile left by the six-vertex and repeated-link exclusions. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_final_one_profile
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    let s := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
    let R := residue (G := G) I
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    [s,R.card,e,c 0,c 1,c 2,c 3] = [73,5,5,0,1,2,8] := by
  classical
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  have hCount (j : Fin 4) : (I.filter fun t => (privateGroup (G := G) I t).card = j.val).card = c j := by
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    refine and_congr_right fun ht => ?_
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ht]
    exact Fin.val_inj
  obtain ⟨_,hFive,_,hLeft⟩ := eleven_anchor_final_two_profiles hG hNo14 hI hLocal hSize hCut
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hLeft
  rcases hLeft with good | bad
  · exact good
  · apply False.elim
    simp only [List.cons.injEq] at bad
    have hOne : c 1 = 2 := bad.2.2.2.2.1
    have hThree : c 3 = 9 := bad.2.2.2.2.2.2.1
    exact eleven_anchor_five_two_ones_profile_excluded hG hNo14 hI hLocal hSize hFive
      ((hCount 1).trans hOne) ((hCount 3).trans hThree)

end Erdos151.Order67
