import Order67ThirteenHighTwelvePhysicalMarkDrop

/-! A low meeting two marks and a third high forces the two leaves to form an isolated edge. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open RankElevenLowIncidence (highMask)
open RankTwelveCrossing (flipBare)
open ElevenHighThirteen (lows)
open scoped Classical

theorem leaf_core_markdrop_forces_adjacent_leaves {G : SimpleGraph (Fin 67)} {H M : Finset (Fin 67)}
    (hIso : ∀ y ∈ M, ∀ z ∈ H, ¬ Bare G y z)
    (hD : ∀ y ∈ H \ M, bareContacts G H y = 1 ∨ bareContacts G H y = 2)
    (hSeed : ∃ y ∈ H \ M, bareContacts G H y = 2)
    (hGet : ∀ y ∈ H \ M, bareContacts G H y = 2 →
      ∃ S : Finset (Fin 67), M ⊆ S ∧ (∀ z ∈ H, Bare G y z → z ∈ S) ∧
        (((H \ M) ∩ S).filter (fun z => bareContacts G H z = 1)).card ≤ 1 ∧
        ∀ l ∈ lows H, (highMask G H l ∩ S).card ≤ 2)
    {l : Fin 67} (hl : l ∈ lows H) (hMarks : 2 ≤ (highMask G H l ∩ M).card)
    (hThree : 3 ≤ (highMask G H l).card) :
    ∃ v ∈ H \ M, ∃ w ∈ H \ M, bareContacts G H v = 1 ∧ bareContacts G H w = 1 ∧ Bare G v w := by
  let T := highMask G H l
  have ht : T ⊆ H := filter_subset _ _
  obtain ⟨y,hy,hy2⟩ := hSeed
  obtain ⟨S,hMS,_,_,hCap⟩ := hGet y hy hy2
  have hTwo : (T ∩ M).card ≤ 2 :=
    (card_le_card (inter_subset_inter (Subset.rfl : T ⊆ T) hMS)).trans (hCap l hl)
  have hPart := card_sdiff_add_card_inter T M
  change 3 ≤ T.card at hThree
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T \ M).card by omega)
  obtain ⟨hvT,hvM⟩ := mem_sdiff.mp hv
  have hvU : v ∈ H \ M := mem_sdiff.mpr ⟨ht hvT,hvM⟩
  have hOff {R : Finset (Fin 67)} (hmr : M ⊆ R) (hc : (T ∩ R).card ≤ 2) : v ∉ R := by
    intro hvr
    have hh := card_le_card (insert_subset (mem_inter.mpr ⟨hvT,hvr⟩)
      (inter_subset_inter (Subset.rfl : T ⊆ T) hmr))
    rw [card_insert_of_notMem (show v ∉ T ∩ M from fun hv => hvM (mem_inter.mp hv).2)] at hh
    change 2 ≤ (T ∩ M).card at hMarks
    omega
  have hNe (z : Fin 67) (hz : z ∈ H \ M) (hb : Bare G v z) : bareContacts G H z = 1 := by
    rcases hD z hz with h1 | h2
    · exact h1
    obtain ⟨R,hMR,hKeep,_,hLow⟩ := hGet z hz h2
    exact (hOff hMR (hLow l hl) (hKeep v (ht hvT) (flipBare hb))).elim
  have hUn (z : Fin 67) (hz : z ∈ H) (hb : Bare G v z) : z ∈ H \ M :=
    mem_sdiff.mpr ⟨hz,fun hzm => hIso z hzm v (ht hvT) (flipBare hb)⟩
  have hv1 : bareContacts G H v = 1 := by
    rcases hD v hvU with h1 | h2
    · exact h1
    obtain ⟨R,_,hKeep,hLeaf,_⟩ := hGet v hvU h2
    have he : H.filter (Bare G v) ⊆ (((H \ M) ∩ R).filter fun z => bareContacts G H z = 1) := by
      intro z hz
      obtain ⟨hzH,hb⟩ := mem_filter.mp hz
      have hzU := hUn z hzH hb
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hzU,hKeep z hzH hb⟩,hNe z hzU hb⟩
    have hLe := (card_le_card he).trans hLeaf
    change bareContacts G H v ≤ 1 at hLe
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (H.filter (Bare G v)).card from Nat.zero_lt_one.trans_le hv1.ge)
  obtain ⟨hwH,hb⟩ := mem_filter.mp hw
  have hwU := hUn w hwH hb
  exact ⟨v,hvU,w,hwU,hv1,hNe w hwU hb,hb⟩

#print axioms leaf_core_markdrop_forces_adjacent_leaves
end Erdos151.Order67.AfterIsolation
