import Order67ElevenAnchorLinkCaps

/-! With ten saturated anchors the entire residue is unique to the remaining anchor. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_ten_saturated_residue_le_two
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hTen : (I.filter fun t => (privateGroup (G := G) I t).card = 3).card = 10) :
    (residue (G := G) I).card ≤ 2 := by
  classical
  let N := I.filter fun t => ¬ (privateGroup (G := G) I t).card = 3
  have hN : N.card = 1 := by
    have hp := card_filter_add_card_filter_not (s := I)
      (fun t => (privateGroup (G := G) I t).card = 3)
    change (I.filter _).card + N.card = I.card at hp
    omega
  obtain ⟨a, haN⟩ := card_eq_one.mp hN
  have ha : a ∈ I := by
    have han : a ∈ N := haN.symm ▸ mem_singleton_self a
    exact (mem_filter.mp han).1
  let R := residue (G := G) I
  have hs : R ⊆ ordinaryUnique (G := G) I R a := by
    intro x hx
    have hOnly (t) (ht : t ∈ I) (hxt : G.Adj x t) : t = a := by
      have htN : t ∈ N := by
        apply mem_filter.mpr
        refine ⟨ht, fun hSat => ?_⟩
        have hZero := (eleven_anchor_link_caps hG hNo14 hI hSize ht).2.2.2 hSat
        have hm : x ∈ tenAnchorLink (G := G) I t := mem_filter.mpr ⟨hx, hxt.symm⟩
        have hPos := card_pos.mpr ⟨x, hm⟩
        omega
      exact mem_singleton.mp (haN ▸ htN)
    obtain ⟨b, hb, hxb⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hba := hOnly b hb hxb
    subst b
    apply mem_filter.mpr
    refine ⟨hx, ?_⟩
    ext b
    simp only [mem_ordinaryNeighbors, mem_singleton]
    exact ⟨fun ⟨hb, hxb⟩ => hOnly b hb hxb, fun h => h.symm ▸ ⟨ha, hxb⟩⟩
  exact (card_le_card hs).trans (eleven_anchor_unique_le_two hG hLocal ha)

end Erdos151.Order67
