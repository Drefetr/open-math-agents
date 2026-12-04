import Order67ElevenAnchorCrossCosts

/-! A safe replacement constraint used by the residual replay. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- A safe residual set which misses the retained private vertices and creates
no triangle through a retained anchor can occupy at most the three available
replacement slots together with those private vertices. -/
theorem eleven_anchor_safe_replacement_budget
    {G : SimpleGraph (Fin 67)} {I J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJsub : J ⊆ residue (G := G) I) (hTsub : T ⊆ privateGroup (G := G) I a)
    (hJ : Safe G J)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    J.card + T.card ≤ 3 := by
  let A := I.erase a
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  have hA : G.IsIndepSet A := by
    intro x hx y hy hne hxy
    exact hI (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne hxy
  have hT : G.IsIndepSet T := (privateGroup_independent I a).mono hTsub
  have hBase : Safe G (A ∪ T) := by
    apply safe_union_of_independent hA hT
    intro b hb t ht
    exact privateGroup_pair_compatible b hb t (hTsub ht)
  have hSafe : Safe G ((A ∪ T) ∪ J) := by
    apply safe_union_of_no_cross_triangle hBase hJ
    · intro b hb x hx hbare
      rcases mem_union.mp hb with hb | hb
      · exact residue_misses_anchors (hJsub hx) b (mem_of_mem_erase hb)
          ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
      · exact hMiss x hx b hb hbare.1.symm
    · intro b hb c hc x hx htri
      rcases mem_union.mp hb with hb | hb <;> rcases mem_union.mp hc with hc | hc
      · exact hA hb hc htri.1.ne htri.1
      · exact hMiss x hx c hc htri.2.2.symm
      · exact hMiss x hx b hb htri.2.1.symm
      · exact hMiss x hx b hb htri.2.1.symm
    · intro x hx y hy b hb htri
      rcases mem_union.mp hb with hb | hb
      · exact hBlocked b hb x hx y hy htri.1 ⟨htri.2.1.symm, htri.2.2.symm⟩
      · exact hMiss x hx b hb htri.2.1
  have hAT : Disjoint A T := (privateGroup_disjoint_anchors I a).mono
    (erase_subset _ _) hTsub
  have hAJ : Disjoint (A ∪ T) J := by
    apply Finset.disjoint_left.mpr
    intro x hx hxJ
    have hxR := hJsub hxJ
    rcases mem_union.mp hx with hxA | hxT
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxA)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR (hTsub hxT)
  have hBound := hNo14 _ hSafe
  rw [card_union_of_disjoint hAJ, card_union_of_disjoint hAT,
    card_erase_of_mem ha, hSize] at hBound
  omega

end Erdos151.Order67
