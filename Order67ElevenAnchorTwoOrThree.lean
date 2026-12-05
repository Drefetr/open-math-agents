import Order67ElevenAnchorRepeatedPairs
import Order67ElevenAnchorLinkCaps
import Order67TenAnchorTightLinks

/-! When every private group has size two or three, a residue two-link must
be repeated by a second size-two anchor. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_residue_le_number_of_size_two
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hTypes : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3) :
    (residue (G := G) I).card ≤ (I.filter fun a => (privateGroup (G := G) I a).card = 2).card := by
  classical
  let R := residue (G := G) I
  let A := I.filter fun a => (privateGroup (G := G) I a).card = 2
  let L := tenAnchorLink (G := G) I
  have active {a x : Fin 67} (ha : a ∈ I) (hx : x ∈ L a) : a ∈ A := by
    rcases hTypes a ha with h | h
    · exact mem_filter.mpr ⟨ha, h⟩
    · have empty : L a = ∅ :=
        card_eq_zero.mp ((eleven_anchor_link_caps hG hNo14 hI hSize ha).2.2.2 h)
      rw [empty] at hx
      exact False.elim (notMem_empty x hx)
  have cap (a : Fin 67) (ha : a ∈ A) : (L a).card ≤ 2 := by
    obtain ⟨haI, hp⟩ := mem_filter.mp ha
    exact (eleven_anchor_link_caps hG hNo14 hI hSize haI).2.2.1 hp
  refine repeated_pairs_cover_card_le A R L ?_ cap ?_
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hx' : x ∈ L a := mem_filter.mpr ⟨hx, hxa.symm⟩
    exact ⟨a, active ha hx', hx'⟩
  · intro a ha hCard
    obtain ⟨haI, hp⟩ := mem_filter.mp ha
    obtain ⟨x, y, hxy, hPair⟩ := card_eq_two.mp hCard
    have hx : x ∈ L a := hPair ▸ (by simp)
    have hy : y ∈ L a := hPair ▸ (by simp)
    have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hx
    have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hy
    have split := local_anchor_near_saturated_untouched_pair hNo14 hI haI (by omega) hxT hyT hxy
    obtain ⟨b, hb, hxb, hyb⟩ := split.resolve_left
      (fun bare => bare.2 ⟨a, (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩)
    have hxb' : x ∈ L b := mem_filter.mpr ⟨(mem_filter.mp hx).1, hxb.symm⟩
    have hyb' : y ∈ L b := mem_filter.mpr ⟨(mem_filter.mp hy).1, hyb.symm⟩
    have hbA := active (mem_of_mem_erase hb) hxb'
    refine ⟨b, hbA, (mem_erase.mp hb).1, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · rw [hPair]
      exact insert_subset hxb' (singleton_subset_iff.mpr hyb')
    · exact (cap b hbA).trans hCard.ge

end Erdos151.Order67
