import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalAElevenAllW

/-! A grade-ten high in W must have exactly five spokes in this configuration. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_forces_ten_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w s q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw9 : bareDegree G w = 9)
    (hw7 : spokes G H w = 7) (hs : s ∈ bareRow G u ∩ H) (hws : Bare G w s)
    (hq : q ∈ (H \ bareRow G u).erase u) (hq10 : bareDegree G q = 10)
    (hq5 : spokes G H q ≤ 5) : spokes G H q = 5 := by
  obtain ⟨ J, hJ, hLocal, hJ11, hJ6, huJ, hKeep, hRet, hTotal, hAll ⟩ :=
    rank_twelve_eleven_three_unique_hub_external_a_eleven_all_external c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hw hw9 hw7 hs hws hq hq10 hq5
  have hqw : q ≠ w := by intro he; subst q; omega
  have hqJ : q ∈ J := hAll (mem_erase.mpr ⟨ hqw, hq ⟩)
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hq)).1
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hwH hJ hJ11 hRet
  have hqDef := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hqJ, hqH ⟩)
  omega

#print axioms rank_twelve_eleven_three_unique_hub_external_a_forces_ten_five
end Erdos151.Order67
