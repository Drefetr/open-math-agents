import Order67ThirteenHighTwelveEightTenTerminalFamily
import Order67ThirteenHighTwelveEightTenZeroDeficit
import Order67ThirteenHighTwelveEightTenIsolateColumns

/-! A terminal with four family highs fills every omitted high column exactly. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (sum_outside_contacts)

open Classical in
theorem rank_twelve_eight_ten_high_columns_at_raw_ninety
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (hH : H.card = 13) (hv : v ∈ eightTenHighs G H)
    (hJ : G.IsIndepSet J) (hJ6 : (J ∩ H).card = 6)
    (hOff : ∀ w ≠ v, bareContacts G J w ≤ 2)
    (hHighSum : (∑ x ∈ J ∩ H, bareContacts G H x) = 14) :
    ∀ x ∈ H \ J, bareContacts G (J ∩ H) x = 2 := by
  let S := J ∩ H
  let O := H \ J
  obtain ⟨_,hv8,hv10⟩ := mem_filter.mp hv
  have hvHigh : bareContacts G H v = 2 := by
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) v
    omega
  have hO7 : O.card = 7 := by
    have h := card_sdiff_add_card_inter H J
    rw [inter_comm,hJ6,hH] at h
    change O.card + 6 = 13 at h
    omega
  have hColumnCap (x : Fin 67) (hx : x ∈ O) : bareContacts G S x ≤ 2 := by
    by_cases h : x = v
    · subst x
      exact (card_le_card (filter_subset_filter _ (show S ⊆ H from inter_subset_right))).trans hvHigh.le
    · exact (card_le_card (filter_subset_filter _ (show S ⊆ J from inter_subset_left))).trans (hOff x h)
  have hCross : (∑ x ∈ O, bareContacts G S x) = 14 := by
    have hEq : O = H \ S := by ext x; simp [O,S]
    have hS : G.IsIndepSet S := hJ.mono (coe_subset.mpr inter_subset_left)
    rw [hEq,sum_outside_contacts (H := H) hS,hHighSum]
  intro x hx
  have hxO : x ∈ O := hx
  have hRest := sum_le_sum (s := O.erase x) (f := bareContacts G S) (g := fun _ => (2 : ℕ))
    (fun y hy => hColumnCap y (mem_of_mem_erase hy))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hxO,hO7] at hRest
  have hSum := sum_erase_add O (bareContacts G S) hxO
  rw [hCross] at hSum
  have hCap := hColumnCap x hxO
  change bareContacts G S x = 2
  omega


open Classical in
theorem rank_twelve_eight_ten_two_exterior_columns
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hJ4 : (J ∩ eightTenHighs G H).card = 4)
    (hRet : 6 ≤ bareContacts G (J \ H) v) (hTot : 8 ≤ bareContacts G J v) :
    ∀ x ∈ H \ J, bareContacts G (J ∩ H) x = 2 := by
  let P := eightTenHighs G H
  let S := J ∩ H
  let d (x : Fin 67) := 8 - spokes G H x
  have hPH : P ⊆ H := filter_subset _ _
  obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
  have hNoQ (x : Fin 67) (hx : x ∈ H) : bareDegree G x = 11 → spokes G H x ≠ 7 :=
    rank_twelve_seven_eleven_impossible ctx hH hAlpha hx
  obtain ⟨_,hCount,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ hJ12 hJ6 hRet hTot
  have hD2 : spokeDeficit G H J = 2 := by omega
  have hB := sum_le_sum (s := S) (f := bareDegree G)
    (g := fun x => 9 + d x + (if x ∈ P then 1 else 0))
    (fun _ hx => rank_twelve_eight_ten_terminal_grade_cap ctx hH hAlpha hNoQ hDef hx)
  have hSfilter : S.filter (· ∈ P) = J ∩ P := by
    ext x
    exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,hPH (mem_inter.mp h).2⟩,(mem_inter.mp h).2⟩⟩
  have hS6 : S.card = 6 := hJ6
  have hP4 : (J ∩ P).card = 4 := hJ4
  have hD : (∑ x ∈ S, d x) = 2 := hD2
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hS6,hD,sum_boole,hSfilter,hP4] at hB
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hRawCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  have hSize := (card_sdiff_add_card_inter J H).trans hJ12
  have hOff := rank_twelve_raw_ninety_center_saturates hJ hFloor (by omega) hTot
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hB60 : (∑ x ∈ S, bareDegree G x) = 60 := by omega
  have hContact (x : Fin 67) (hx : x ∈ S) :
      bareContacts G H x + spokes G H x = bareDegree G x := by
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hSp (x : Fin 67) (hx : x ∈ S) : spokes G H x + d x = 8 := by
    have hb := ctx.spokesCap x (mem_inter.mp hx).2
    dsimp [d]
    omega
  have hSpSum : (∑ x ∈ S, spokes G H x) + (∑ x ∈ S, d x) = 48 := by
    rw [← sum_add_distrib,sum_congr rfl hSp,sum_const,smul_eq_mul,hS6]
  have hHighSum : (∑ x ∈ S, bareContacts G H x) = 14 := by
    have h := sum_congr (f := fun x => bareContacts G H x + spokes G H x) rfl hContact
    rw [sum_add_distrib,hB60] at h
    omega
  exact rank_twelve_eight_ten_high_columns_at_raw_ninety hH hv hJ hJ6 hOff hHighSum

#print axioms rank_twelve_eight_ten_two_exterior_columns
end Erdos151.Order67
