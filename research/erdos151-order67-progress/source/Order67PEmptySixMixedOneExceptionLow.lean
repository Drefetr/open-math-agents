import Order67PEmptySixMixedFive
import Order67PEmptySixMixedFiveGeometry
import Order67PEmptyMixedSpillHighCap

/-! No excess remains at any low in a one-exception mixed terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_one_exception_remaining_zero
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (huJ : u ∉ J)
    (hv : v ∈ J ∩ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7) (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 5 →
    (U.filter (fun y => bareDegree G y = 8)).card = 1 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 2 →
    bareRemainingExcess G H J u = 0 := by
  intro U hk hOne hDef
  let B := ∑ x ∈ J, bareDegree G x
  let S := J ∩ H
  let T := J ∩ (H \ U)
  let K := J ∩ U
  let E := U.filter fun y => bareDegree G y = 8
  let O := (H \ J).erase u
  have hProfile := noP_six_bare_mixed_five_exception_bound hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hu hu8 hJ hLocal huJ hv huv hn ht hr hk
  have hBudget : B + E.card ≤ 90 := hProfile.2.1
  change E.card = 1 at hOne
  have hB89 : B ≤ 89 := by omega
  by_contra hne
  have hPos : 0 < bareRemainingExcess G H J u := by omega
  have hCap := mixed_local_twelve_positive_remaining_excess_bounds_high_crossings
    hG hNo14 hJ hLocal hn huJ hv huv hr.ge hB89 hPos
  have hId := bareDegree_sum_eq_effective_add_excess hJ
  let e (x : Fin 67) := bareContacts G J x - 2
  have hPart := sum_erase_add (univ \ J) e (show u ∈ (univ : Finset (Fin 67)) \ J from
    mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  change B = effective G J + ∑ x ∈ univ \ J, e x at hId
  change (∑ x ∈ (univ \ J).erase u,e x) + (bareContacts G J u - 2) = _ at hPart
  have hRem : 0 < (∑ x ∈ (univ \ J).erase u,e x) := by
    unfold bareRemainingExcess at hPos
    change 0 < (∑ x ∈ (univ \ J).erase u,e x) - _ at hPos
    omega
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
  have hRoot6 : 6 ≤ bareContacts G J u := by
    have hCut := bareContacts_partition (G := G) (I := J) (H := H) u
    have hHi : 0 < bareContacts G (J ∩ H) u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
    omega
  have hExact : B + E.card = 90 := by omega
  have hTgrade := hProfile.2.2 hExact hDef
  have hUH : U ⊆ H := filter_subset _ _
  have hEU : E ⊆ U := filter_subset _ _
  have hSU : S ∩ U = K := by
    ext x
    simp only [S,K,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
  have hST : S \ U = T := by ext x; simp [S,T,and_assoc]
  have hSumPart := card_sdiff_add_card_inter S U
  rw [hST,hSU,hk,ht] at hSumPart
  have hT2 : T.card = 2 := by omega
  let K' := K \ E
  have hPartK := card_sdiff_add_card_inter K E
  have hInter := card_le_card (show K ∩ E ⊆ E from inter_subset_right)
  have hK5 : K.card = 5 := hk
  have hK4 : 4 ≤ K'.card := by change K'.card + (K ∩ E).card = K.card at hPartK; omega
  have hEachT (x : Fin 67) (hx : x ∈ T) : 4 ≤ bareContacts G H x := by
    obtain ⟨hx10,hx6⟩ := hTgrade x hx
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    omega
  have hEachK (x : Fin 67) (hx : x ∈ K') : 1 ≤ bareContacts G H x := by
    obtain ⟨hxK,hxE⟩ := mem_sdiff.mp hx
    have hxU := (mem_inter.mp hxK).2
    have hx8 := (mem_filter.mp hxU).2
    have hxNe : bareDegree G x ≠ 8 := fun h => hxE (mem_filter.mpr ⟨hxU,h⟩)
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    omega
  have hSumT := sum_le_sum hEachT
  have hSumK := sum_le_sum hEachK
  rw [sum_const,smul_eq_mul,hT2] at hSumT
  rw [sum_const,smul_eq_mul,mul_one] at hSumK
  have hDis : Disjoint T K' := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mp (mem_sdiff.mp hy).1).2
  have hSub : T ∪ K' ⊆ S := by
    apply union_subset
    · exact inter_subset_inter Subset.rfl sdiff_subset
    · exact sdiff_subset.trans (inter_subset_inter Subset.rfl hUH)
  have hSum := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
    (f := fun x => bareContacts G H x)
  rw [sum_union hDis,sum_bareContacts_comm S H] at hSum
  have hOff5 : O.card = 5 := by
    have hSize := card_sdiff_add_card_inter H J
    rw [inter_comm H J,ht,hH] at hSize
    rw [show O = (H \ J).erase u from rfl,card_erase_of_mem (mem_sdiff.mpr ⟨hu,huJ⟩)]
    omega
  have hCrossSum := sum_le_sum hCap
  rw [sum_const,smul_eq_mul,show ((H \ J).erase u).card = 5 from hOff5] at hCrossSum
  change (∑ y ∈ O, bareContacts G S y) ≤ 5 * 2 at hCrossSum
  have hZero (x : Fin 67) (hx : x ∈ S) : bareContacts G S x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
    exact hJ (mem_inter.mp hx).1 (mem_inter.mp hyS).1 hxy.1.ne hxy.1
  have hHS : H \ S = H \ J := by ext x; simp [S]
  have hErase := sum_sdiff (f := fun x => bareContacts G S x) (show S ⊆ H from inter_subset_right)
  rw [hHS,sum_eq_zero hZero,add_zero] at hErase
  have hRoot := sum_erase_add (H \ J) (fun x => bareContacts G S x) (mem_sdiff.mpr ⟨hu,huJ⟩)
  change (∑ x ∈ O, bareContacts G S x) + bareContacts G S u = _ at hRoot
  have hu9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  obtain ⟨huCut,huEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
  have huLe : bareContacts G S u ≤ bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  omega

#print axioms noP_six_bare_mixed_one_exception_remaining_zero
end Erdos151.Order67.ThirteenHighThirteen
