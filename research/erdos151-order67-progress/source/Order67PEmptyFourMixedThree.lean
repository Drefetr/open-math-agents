import Order67PEmptyFourMixedCount
import Order67PEmptyFourMaximumNoSelectedA

/-! Three grade-nine spokes cannot occur in the mixed four-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_not_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    ((H.filter (fun y => spokes G H y = 8)).filter (fun y => bareDegree G y = 9)).card ≠ 3 := by
  intro hm
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let M := U.filter fun y => bareDegree G y = 9
  let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
  change M.card = 3 at hm
  obtain ⟨_,_,hKM,hAType⟩ :=
    noP_four_mixed_leaf_count hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  change K.card + M.card ≤ 9 at hKM
  obtain ⟨a,ha,ha10,ha7⟩ := hAType hm
  obtain ⟨I,hI₀⟩ := G.exists_isNIndepSet_indepNum
  have hI := hI₀.isIndepSet
  have hI13 : I.card = 13 := hI₀.card_eq.trans hAlpha
  let T := I ∩ X
  let A := T.filter fun x => bareDegree G x = 10
  obtain ⟨hT3,hQuota⟩ :=
    noP_four_maximum_type_a_crossing_bound_exact hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  obtain ⟨hTK,hNeeds⟩ :=
    noP_four_maximum_selected_a_needs_three_omitted_inactive hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  obtain ⟨hUI,hd,_,_⟩ :=
    noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hVRow :=
    ((noP_four_mixed_matching hG hNo14 hH hLow hSpokes hAlpha hP hCount).2 u huU v hv huv).2.1
  change U.filter (G.Adj v) = {u} at hVRow
  have hvI : v ∉ I := fun h => hI (hUI huU) h huv.1.ne huv.1
  change T ⊆ K at hTK
  change 3 ≤ T.card at hT3
  change 2 * (9 - T.card) ≤ (∑ x ∈ U, bareContacts G (H \ I) x) + 2 * T.card + A.card at hQuota
  have hHubCap (x : Fin 67) (hx : x ∈ U) :
      bareContacts G (H \ I) x ≤ if x ∈ M then 1 else 0 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have h1 := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
    have hLe : bareContacts G (H \ I) x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    by_cases hxM : x ∈ M
    · rw [if_pos hxM]
      omega
    · rw [if_neg hxM]
      have hn : bareDegree G x ≠ 9 := fun h => hxM (mem_filter.mpr ⟨hx,h⟩)
      obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      rw [he'] at he
      omega
  have hHub := sum_le_sum hHubCap
  rw [←sum_filter] at hHub
  rw [show U.filter (fun x => x ∈ M) = M by ext x; simp [M]] at hHub
  simp only [sum_const,nsmul_eq_mul,mul_one,hm] at hHub
  have hS7 (x : Fin 67) (hx : x ∈ T) : spokes G H x = 7 := by
    obtain ⟨hxI,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hh := single_le_sum (s := I ∩ H) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxI,hxH⟩)
    have h8 := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    omega
  have hT4 : 4 ≤ T.card := by
    by_contra! hh
    have hCard : T.card ≤ A.card := by omega
    have hAT : A = T := eq_of_subset_of_card_le (filter_subset _ _) hCard
    have hSub : (I ∩ H).filter (Bare G v) ⊆ {u} := by
      intro x hx
      obtain ⟨⟨hxI,hxH⟩,hvx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      by_cases hxU : x ∈ U
      · have he : x ∈ U.filter (G.Adj v) := mem_filter.mpr ⟨hxU,hvx.1⟩
        rwa [hVRow] at he
      · have hxT : x ∈ T := mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
        have hx10 := (mem_filter.mp (show x ∈ A from hAT.symm ▸ hxT)).2
        have hxv : Bare G x v := ⟨hvx.1.symm,fun ⟨z,hz₁,hz₂⟩ => hvx.2 ⟨z,hz₂,hz₁⟩⟩
        exact ((noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP
          hCount hxH (hS7 x hxT) hx10).2 v hv hxv u huU huv.1.symm).elim
    have hb := card_le_card hSub
    rw [card_singleton] at hb
    change bareContacts G (I ∩ H) v ≤ 1 at hb
    have hc := (noP_four_hubs_maximum_crossings hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13).2 v hv hvI
    omega
  have hKI : K ∩ I = T := by
    rw [inter_comm]
    apply Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _))
    exact fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hTK hx⟩
  have hRem := card_sdiff_add_card_inter K I
  rw [hKI] at hRem
  have hNoI (x : Fin 67) (hxK : x ∈ K) (hx10 : bareDegree G x = 10) : x ∉ I := by
    intro hxI
    have hh := hNeeds x (mem_inter.mpr ⟨hxI,(mem_filter.mp hxK).1⟩) hx10
    change 3 ≤ (K \ I).card at hh
    omega
  have hE : ∃ x ∈ U, bareDegree G x = 8 := by
    have hh := card_sdiff_add_card_eq_card (filter_subset (fun y => bareDegree G y = 9) U)
    change (U \ M).card + M.card = U.card at hh
    have hPos : 0 < (U \ M).card := by rw [show U.card = 4 from hCount] at hh; omega
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    obtain ⟨hxU,hxM⟩ := mem_sdiff.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hc := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [he'] at he
    have hn : bareDegree G x ≠ 9 := fun h => hxM (mem_filter.mpr ⟨hxU,h⟩)
    exact ⟨x,hxU,by omega⟩
  obtain ⟨P,hPX,hPType,hPpos,_,_⟩ :=
    noP_four_ten_seven_has_inactive_companions hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
  obtain ⟨b,hb⟩ := card_pos.mp hPpos
  obtain ⟨_,hb10,hb7,hbInactive⟩ := hPType b hb
  have hbK : b ∈ K := mem_filter.mpr ⟨hPX hb,hbInactive⟩
  have hbH := (mem_sdiff.mp (hPX hb)).1
  obtain ⟨R,hRX,hRType,_,hRCount,_⟩ :=
    noP_four_ten_seven_has_inactive_companions hG hNo14 hH hLow hSpokes hAlpha hP hCount hbH hb7 hb10
  have hSub : insert b R ⊆ K \ I := by
    apply insert_subset (mem_sdiff.mpr ⟨hbK,hNoI b hbK hb10⟩)
    intro x hx
    obtain ⟨_,hx10,_,hxInact⟩ := hRType x hx
    have hxK : x ∈ K := mem_filter.mpr ⟨hRX hx,hxInact⟩
    exact mem_sdiff.mpr ⟨hxK,hNoI x hxK hx10⟩
  have hc := card_le_card hSub
  rw [card_insert_of_notMem (fun hbR => (hRType b hbR).1 rfl)] at hc
  have hr := hRCount hE
  omega

#print axioms noP_four_mixed_not_three
end Erdos151.Order67.ThirteenHighThirteen
