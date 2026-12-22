import Order67ElevenAnchorPhysicalBudget
import Order67TenAnchorLinkCaps

/-! Safe-extension constraints inside an eleven-anchor ordinary link. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Any independent portion of an anchor's residual link and its private
fiber together use at most three slots. -/
theorem eleven_anchor_link_independent_budget {G : SimpleGraph (Fin 67)}
    {I J : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJ : G.IsIndepSet J)
    (hJSub : J ⊆ (residue (G := G) I).filter (G.Adj a)) :
    J.card + (privateGroup (G := G) I a).card ≤ 3 := by
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  have hJR : J ⊆ R := hJSub.trans (filter_subset _ _)
  have hSafe : Safe G ((I.erase a ∪ P) ∪ (∅ ∪ J)) := by
    apply safe_link_union_private hG hI (privateGroup_independent I a) hJ
      (fun p hp => privateGroup_bare hp) (privateGroup_pair_compatible)
    · intro x hx
      simp only [empty_union] at hx
      exact (mem_filter.mp (hJSub hx)).2
    · intro b hb x hx hbare
      simp only [empty_union] at hx
      apply residue_misses_anchors (hJR hx) b (mem_of_mem_erase hb)
      exact ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
    · simp
  have hIP : Disjoint (I.erase a) P := (privateGroup_disjoint_anchors I a).mono_left (erase_subset _ _)
  have hAll : Disjoint (I.erase a ∪ P) J := by
    apply Finset.disjoint_left.mpr
    intro x hx hJx
    have hxR := hJR hJx
    rcases mem_union.mp hx with hxI | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxI)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR hxP
  have hBound := hNo14 _ hSafe
  simp only [empty_union] at hBound
  rw [card_union_of_disjoint hAll, card_union_of_disjoint hIP,
    card_erase_of_mem ha, hSize] at hBound
  change J.card + P.card ≤ 3
  omega

/-- The ordinary-unique fiber is a clique and has at most two vertices. -/
theorem eleven_anchor_unique_le_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) {a : Fin 67} (ha : a ∈ I) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 2 :=
  ten_anchor_unique_le_two hG hLocal ha

end Erdos151.Order67
