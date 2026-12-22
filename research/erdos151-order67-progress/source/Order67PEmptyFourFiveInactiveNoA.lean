import Order67PEmptyFourMaximumNoSelectedA


/-! Five inactive nonhubs cannot coexist with a type A. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_five_inactive_no_type_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
    K.card ≤ 5 →
    ∀ a ∈ H, bareDegree G a = 10 → spokes G H a = 7 → False := by
  intro U X K hK5 a ha ha10 ha7
  obtain ⟨I,hI'⟩ := G.exists_isNIndepSet_indepNum
  have hI13 : I.card = 13 := hI'.card_eq.trans hAlpha
  have hI := hI'.isIndepSet
  let S := I ∩ X
  let A := S.filter fun x => bareDegree G x = 10
  obtain ⟨hS3,hCut⟩ :=
    noP_four_maximum_type_a_crossing_bound hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  obtain ⟨hSK,hNeed⟩ :=
    noP_four_maximum_selected_a_needs_three_omitted_inactive hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  change 3 ≤ S.card at hS3
  change 2 * (9 - S.card) ≤ 4 + 2 * S.card + A.card at hCut
  change S ⊆ K at hSK
  have hPart := card_sdiff_add_card_inter K I
  have hKS : K ∩ I = S := by
    rw [inter_comm K I]
    apply Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _))
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,hSK hx⟩
  rw [hKS] at hPart
  have hAzero : A.card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxS,hx10⟩ := mem_filter.mp hx
    have hh : 3 ≤ (K \ I).card := hNeed x hxS hx10
    omega
  have hS4 : 4 ≤ S.card := by omega
  obtain ⟨T,hTX,hTType,hTpos,_,_⟩ :=
    noP_four_ten_seven_has_inactive_companions hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
  obtain ⟨b,hb⟩ := card_pos.mp hTpos
  obtain ⟨_,hb10,hb7,hbInact⟩ := hTType b hb
  have hbX : b ∈ X := hTX hb
  have hbK : b ∈ K := mem_filter.mpr ⟨hbX,hbInact⟩
  have hbH := (mem_sdiff.mp hbX).1
  obtain ⟨R,hRX,hRType,hRpos,_,_⟩ :=
    noP_four_ten_seven_has_inactive_companions hG hNo14 hH hLow hSpokes hAlpha hP hCount hbH hb7 hb10
  obtain ⟨c,hc⟩ := card_pos.mp hRpos
  obtain ⟨hcb,hc10,_,hcInact⟩ := hRType c hc
  have hcX : c ∈ X := hRX hc
  have hcK : c ∈ K := mem_filter.mpr ⟨hcX,hcInact⟩
  have hNotI (x : Fin 67) (hxK : x ∈ K) (hx10 : bareDegree G x = 10) : x ∉ I := by
    intro hxI
    have hPos : 0 < A.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨hxI,(mem_filter.mp hxK).1⟩,hx10⟩⟩
    omega
  have hSub : ({b,c} : Finset (Fin 67)) ⊆ K \ I :=
    insert_subset (mem_sdiff.mpr ⟨hbK,hNotI b hbK hb10⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hcK,hNotI c hcK hc10⟩))
  have hh := card_le_card hSub
  rw [card_pair hcb.symm] at hh
  omega

#print axioms noP_four_five_inactive_no_type_a
end Erdos151.Order67.ThirteenHighThirteen
