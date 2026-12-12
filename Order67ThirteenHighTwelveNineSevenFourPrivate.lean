import Order67ThirteenHighTwelveTwoMarkPrivateLowPool
import Order67ThirteenHighTwelveLocalEndpointBudget

/-! A tight twelve-vertex (9,7) probe has four private lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem nine_seven_twelve_two_marks_four_private_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    {a : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G a))
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (haJ : a ∉ e.J)
    (hSize : e.J.card = 12) (hWidth : e.width = 8) (hk : e.markCount = 2) (hDef : e.deficit = 0) :
    4 ≤ (privateHighLows G H a).card := by
  let L := e.J \ H
  let O := H \ e.J
  have hL4 : L.card = 4 := by
    have hh := card_sdiff_add_card_inter e.J H
    change L.card + e.width = e.J.card at hh
    omega
  obtain ⟨hSteps,_,hRet,_⟩ := e.bare_row_bounds
  rw [ha9,hSize] at hSteps
  rw [ha7] at hRet
  have hR4 : e.retainedLow a = 4 := by
    have hh := card_filter_le L (Bare G a)
    change e.retainedLow a ≤ L.card at hh
    omega
  have hAll (l : Fin 67) (hl : l ∈ L) : Bare G a l := by
    have he : L.filter (Bare G a) = L := eq_of_subset_of_card_le (filter_subset _ _) (by
      change L.card ≤ e.retainedLow a
      omega)
    exact (mem_filter.mp (he.symm ▸ hl)).2
  have haO : a ∈ O := mem_sdiff.mpr ⟨haH,haJ⟩
  have hBal := e.exact_balance ctx hH
  rw [TerminalIdentity.selected_low_contacts e.independent H,
    ← sum_erase_add O (bareContacts G (e.J \ H)) haO] at hBal
  change effective G e.J + ((∑ y ∈ O.erase a, e.retainedLow y) + e.retainedLow a) +
    _ + e.lowExcess + _ + e.deficit = _ at hBal
  have hFloor := e.floor_le ctx
  have hFloor84 : 84 ≤ effective G e.J := by simpa [LocalEndpoint.Endpoint.floor,hSize] using hFloor
  have hZero : (∑ y ∈ O.erase a, e.retainedLow y) = 0 := by
    rw [hR4,hSize,hk,hDef] at hBal
    omega
  have hOnly (l : Fin 67) (hl : l ∈ L) (y : Fin 67) (hyH : y ∈ H) (hly : Bare G l y) : y = a := by
    by_contra hne
    have hyJ : y ∉ e.J := fun hyJ => e.independent (mem_sdiff.mp hl).1 hyJ hly.1.ne hly.1
    have hyO : y ∈ O.erase a := mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
    have hOne : 0 < e.retainedLow y := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,flipBare hly⟩⟩
    have hh := single_le_sum (s := O.erase a) (f := e.retainedLow) (fun _ _ => Nat.zero_le _) hyO
    omega
  have hSub : L ⊆ privateHighLows G H a := by
    intro l hl
    have hal := hAll l hl
    have hla := flipBare hal
    have hRow : H.filter (Bare G l) = {a} := by
      ext y
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hyH,hly⟩
        exact hOnly l hl y hyH hly
      · intro he
        subst y
        exact ⟨haH,hla⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hl).2⟩,hRow⟩
  have hh := card_le_card hSub
  omega

#print axioms nine_seven_twelve_two_marks_four_private_lows
end Erdos151.Order67.AfterIsolation
