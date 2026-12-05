import Order67ElevenAnchorTwoActiveCount
import Order67ElevenAnchorLinkCaps

/-! Nine saturated anchors and a size-two private group force at most four residue vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_nine_saturated_residue_le_four
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hNine : (I.filter fun t => (privateGroup (G := G) I t).card = 3).card = 9)
    (hTwo : ∃ b ∈ I, (privateGroup (G := G) I b).card = 2) :
    (residue (G := G) I).card ≤ 4 := by
  classical
  let R := residue (G := G) I
  apply two_active_links_card_le_four I R (fun a => (privateGroup (G := G) I a).card)
    (tenAnchorLink (G := G) I) (ordinaryUnique (G := G) I R) hSize hNine hTwo
  · exact fun a ha => eleven_anchor_unique_le_two hG hLocal ha
  · intro x hx a ha hOnly
    obtain ⟨b, hb, hxb⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hba := hOnly b hb (mem_filter.mpr ⟨hx, hxb.symm⟩)
    subst b
    apply mem_filter.mpr
    refine ⟨hx, ?_⟩
    ext b
    simp only [mem_ordinaryNeighbors, mem_singleton]
    exact ⟨fun ⟨hb, hxb⟩ => hOnly b hb (mem_filter.mpr ⟨hx, hxb.symm⟩),
      fun h => h.symm ▸ ⟨ha, hxb⟩⟩
  · exact fun a ha => (eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.1
  · exact fun a ha => (eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.2

end Erdos151.Order67
