import Order67ThirteenHighTwelveEightSpokesCrossing
import Order67ThirteenHighTwelveEightTenIsolateTerminal

/-! Two nonexclusive lows meeting a five-high chain create a third contact at one low. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_spokes_five_high_chain_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (hv : v ∈ H) (hv8 : spokes G H v = 8) (hSix : 6 ≤ (exclusiveLows G H v).card)
    (a : Fin 5 ↪ Fin 67) (hH : ∀ i, a i ∈ H) (hne : ∀ i, a i ≠ v)
    (hEdge : ∀ i j : Fin 5, j.val = i.val + 1 → Bare G (a i) (a j))
    (hCross : ∀ i, ∃ l ∈ bareRow G v \ H, Bare G (a i) l)
    (hSelected : ({0,2,4} : Finset (Fin 5)).map a ⊆ J)
    (hOff : ∀ w ≠ v, bareContacts G J w ≤ 2) : False := by
  let C := bareRow G v \ H
  let E := exclusiveLows G H v
  let B := C \ E
  have hC : C.card = 8 := by
    have hEq : C = (lows H).filter (Bare G v) := by ext x; simp [C,bareRow,lows,and_comm]
    rw [hEq]
    exact hv8
  have hE : E ⊆ C := fun x hx => by
    obtain ⟨hxL,hvx,_⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvx⟩,(mem_sdiff.mp hxL).2⟩
  have hB : B.card ≤ 2 := by
    change (C \ E).card ≤ _
    rw [card_sdiff_of_subset hE,hC]
    change 6 ≤ E.card at hSix
    omega
  have hCross' (i : Fin 5) : ∃ l ∈ B, Bare G (a i) l := by
    obtain ⟨l,hl,hxl⟩ := hCross i
    refine ⟨l,mem_sdiff.mpr ⟨hl,?_⟩,hxl⟩
    intro he
    exact hne i ((mem_filter.mp he).2.2 (a i) (hH i) hxl)
  obtain ⟨l,hl,hl0⟩ := hCross' 0
  obtain ⟨m,hm,hm1⟩ := hCross' 1
  have hStep (i j : Fin 5) (he : j.val = i.val + 1) {b : Fin 67} (hib : Bare G (a i) b) : ¬ Bare G (a j) b := by
    intro hjb
    exact hib.2 ⟨a j,(hEdge i j he).1.symm,hjb.1⟩
  have hlm : l ≠ m := fun h => hStep 0 1 rfl hl0 (h.symm ▸ hm1)
  have hTwo : ({l,m} : Finset (Fin 67)) = B := by
    apply eq_of_subset_of_card_le (insert_subset hl (singleton_subset_iff.mpr hm))
    have hn : l ∉ ({m} : Finset (Fin 67)) := fun h => hlm (mem_singleton.mp h)
    rw [card_insert_of_notMem hn,card_singleton]
    exact hB
  have hCover (i : Fin 5) : Bare G (a i) l ∨ Bare G (a i) m := by
    obtain ⟨b,hb,hit⟩ := hCross' i
    simp only [← hTwo,mem_insert,mem_singleton] at hb
    exact hb.elim (fun h => Or.inl (h ▸ hit)) (fun h => Or.inr (h ▸ hit))
  have hl2 := (hCover 2).resolve_right (hStep 1 2 rfl hm1)
  have hm3 := (hCover 3).resolve_left (hStep 2 3 rfl hl2)
  have hl4 := (hCover 4).resolve_right (hStep 3 4 rfl hm3)
  have hSub : ({0,2,4} : Finset (Fin 5)).map a ⊆ J.filter (Bare G l) := by
    intro x hx
    have hxJ := hSelected hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have hi' : i = 0 ∨ i = 2 ∨ i = 4 := by simpa using hi
    exact mem_filter.mpr ⟨hxJ,flipBare (hi'.elim (fun h => h.symm ▸ hl0)
      (fun h => h.elim (fun h => h.symm ▸ hl2) (fun h => h.symm ▸ hl4)))⟩
  have hCard := card_le_card hSub
  have h3 : ({0,2,4} : Finset (Fin 5)).card = 3 := by decide
  rw [card_map,h3] at hCard
  change 3 ≤ bareContacts G J l at hCard
  have hlV : l ≠ v := fun h => (mem_sdiff.mp (mem_sdiff.mp hl).1).2 (h.symm ▸ hv)
  exact (Nat.not_succ_le_self 2) (hCard.trans (hOff l hlV))

#print axioms rank_twelve_eight_spokes_five_high_chain_impossible
end Erdos151.Order67
