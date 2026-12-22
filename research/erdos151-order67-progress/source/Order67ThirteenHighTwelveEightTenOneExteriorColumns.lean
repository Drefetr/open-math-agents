import Order67ThirteenHighTwelveEightTenTwoExteriorColumns
import Order67ThirteenHighTwelveEightTenSixP3Neighbors

/-! A lone exterior anchor of grade ten gives a saturated off-center budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing.SixHubPathFrame (family_high_contacts_two)

open Classical in
theorem rank_twelve_eight_ten_one_exterior_columns
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H) (hx : x ∉ eightTenHighs G H)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hJ5 : (J ∩ eightTenHighs G H).card = 5)
    (hS : J ∩ H = insert x (J ∩ eightTenHighs G H)) (hx10 : bareDegree G x = 10)
    (hTot : 8 ≤ bareContacts G J v) :
    (∀ y ≠ v, bareContacts G J y ≤ 2) ∧
      (spokes G H x = 6 → ∀ y ∈ H \ J, bareContacts G (J ∩ H) y = 2) := by
  let S := J ∩ H
  let T := J ∩ eightTenHighs G H
  have hxT : x ∉ T := fun h => hx (mem_inter.mp h).2
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hB : (∑ y ∈ S, bareDegree G y) = 60 := by
    change S = insert x T at hS
    rw [hS,sum_insert hxT,hx10,sum_congr rfl (g := fun _ => 10)
      (fun _ hy => (mem_filter.mp (mem_inter.mp hy).2).2.2),sum_const,smul_eq_mul,show T.card = 5 from hJ5]
  have hRaw := ctx.raw_partition_bound J
  change (∑ y ∈ J, bareDegree G y) ≤ 5 * (J \ H).card + ∑ y ∈ S, bareDegree G y at hRaw
  have hSize := (card_sdiff_add_card_inter J H).trans hJ12
  have hOff := rank_twelve_raw_ninety_center_saturates hJ hFloor (by omega) hTot
  refine ⟨hOff,?_⟩
  intro hx6
  have hx4 : bareContacts G H x = 4 := by
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hHighSum : (∑ y ∈ S, bareContacts G H y) = 14 := by
    rw [show S = insert x T from hS,sum_insert hxT,hx4,sum_congr rfl (g := fun _ => 2)
      (fun _ hy => family_high_contacts_two (mem_inter.mp hy).2),sum_const,smul_eq_mul,show T.card = 5 from hJ5]
  exact rank_twelve_eight_ten_high_columns_at_raw_ninety hH hv hJ hJ6 hOff hHighSum

#print axioms rank_twelve_eight_ten_one_exterior_columns
end Erdos151.Order67
