import Order67ThirteenHighTwelveElevenThreeLocalUniqueFinish

/-! Two low-spoke degree-eleven hubs have no common seven-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_no_common_seven_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv3 : spokes G H v ≤ 3)
    (haH : a ∈ H) (hua : Bare G u a) (hva : Bare G v a)
    (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) : False := by
  obtain ⟨ I, hI, hLocal, hI10, hWidth, huI, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_retained_local_ten c hH hAlpha hSpokes
      huH hu11 hu3 haH hua ha9 ha7
  have hav : Bare G a v := ⟨ hva.1.symm, fun ⟨ x, hax, hvx ⟩ => hva.2 ⟨ x, hvx, hax ⟩ ⟩
  have hvI : v ∈ I := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hav ⟩, hvH ⟩)
  have hvT : v ∈ (I ∩ H).erase u := mem_erase.mpr ⟨ hvu, mem_inter.mpr ⟨ hvI, hvH ⟩ ⟩
  have hBudget := rank_twelve_eleven_three_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu3 haH hI hLocal hI10 hWidth huI hRet hTotal
  have hV := single_le_sum (s := (I ∩ H).erase u) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hvT
  omega

#print axioms rank_twelve_eleven_three_no_common_seven_spoke
end Erdos151.Order67
