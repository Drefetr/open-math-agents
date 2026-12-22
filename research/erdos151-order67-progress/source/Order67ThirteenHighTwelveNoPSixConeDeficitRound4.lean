import Order67ThirteenHighTwelveNoPSevenConeEarly

/-! An eleven-terminal leaves too little capacity for the seventh marked spoke. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_six_cone_deficit_round4
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hR : 6 ≤ bareContacts G (I \ H) u ∧ I.card = 11 ∨
          5 ≤ bareContacts G (I \ H) u ∧ I.card = 12) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    (I ∩ U).card ≤ 5 ∧
    ((I.card = 11 → δ + 4 ≤ 2 * (I ∩ U).card) ∧
     (I.card = 12 → δ + 8 ≤ 2 * (I ∩ U).card)) := by
  intro U δ
  have huI := omitted_of_positive_low_contacts hI (by rcases hR with h | h <;> omega : 0 < bareContacts G (I \ H) u)
  have hK : (I ∩ U).card ≤ 5 := by
    have hSub : I ∩ U ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => huI (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨huH,hu8⟩),show U.card = 6 from h6] at hh
    exact hh
  refine ⟨hK,?_,?_⟩
  · intro h11
    have hF := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal h11
    have hh := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hF
    change 74 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 +
      (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hh
    rw [if_pos hu8,show U.card = 6 from h6,h11] at hh
    rcases hR with h | h <;> omega
  · intro h12
    have hF := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI hLocal h12
    have hh := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hF
    change 84 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 +
      (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hh
    rw [if_pos hu8,show U.card = 6 from h6,h12] at hh
    rcases hR with h | h <;> omega

#print axioms rank_twelve_no_p_six_cone_deficit_round4
end Erdos151.Order67
