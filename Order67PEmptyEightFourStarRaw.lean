import Order67PEmptyEightFourStarGeometry

/-! The exact four-star terminal forces its selected center to degree nine. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_four_star_center_degree_ge_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hOne : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 1)
    (hNoPair : ∀ a ∈ H, spokes G H a = 8 → ∀ b ∈ H,
      spokes G H b = 8 → ¬ Bare G a b)
    (hProfile : ∀ x ∈ H \ H.filter (fun y => spokes G H y = 8),
      bareContacts G (H.filter (fun y => spokes G H y = 8)) x = 0 ∨
      bareContacts G (H.filter (fun y => spokes G H y = 8)) x = 2)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hvDegree : bareContacts G (H.filter (fun y => spokes G H y = 8)) v = 2) :
    9 ≤ bareDegree G v := by
  let U := H.filter (fun y => spokes G H y = 8)
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hJcard,hRet,hJH,hK,hOmit⟩ :=
    noP_eight_four_star_terminal_omits_just_its_pair hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hOne hNoPair hProfile hu hu8 hv hv8 huv hvDegree
  let S := J ∩ H
  let K := J ∩ U
  have hS : S.card = 7 := hJH
  have hKcard : K.card = 6 := hK
  have hKS : K ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
  have hvK : v ∉ K := by
    intro h
    exact hv8 (mem_filter.mp (mem_inter.mp h).2).2
  have hRest : (S \ K).card = 1 := by
    have hPart := card_sdiff_add_card_inter S K
    rw [inter_eq_right.mpr hKS,hS,hKcard] at hPart
    omega
  have hRestSet : S \ K = {v} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      by_contra hxv
      have hxNe : x ≠ v := by
        intro heq
        apply hxv
        simp [heq]
      have hPair : ({v,x} : Finset (Fin 67)) ⊆ S \ K := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_sdiff.mpr ⟨hvS,hvK⟩
        · exact hx
      have hle := card_le_card hPair
      rw [card_pair hxNe.symm] at hle
      omega
    · rw [card_singleton,hRest]
  have hLowSize : (J \ H).card = 5 := by
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    omega
  have hFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve hG hNo14 hJ hLocal hJcard
  have hCone := cone_terminal_raw_ge_floor_add_retained hJ huJ
    (mem_inter.mpr ⟨hvJ,hv⟩) huv hFloor
  change 84 + (bareContacts G (J \ H) u - 1) ≤
    (∑ x ∈ J, bareDegree G x) at hCone
  have hRaw : 88 ≤ (∑ x ∈ J, bareDegree G x) := by omega
  have hKgrade (x : Fin 67) (hx : x ∈ K) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
  have hKsum : (∑ x ∈ K, bareDegree G x) ≤ 9 * K.card := by
    have h := sum_le_sum hKgrade
    simpa [Nat.mul_comm] using h
  have hLowsum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    have h := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    simpa [Nat.mul_comm] using h
  have hSplitS := sum_sdiff (f := bareDegree G) hKS
  change (∑ x ∈ S \ K, bareDegree G x) + (∑ x ∈ K, bareDegree G x) =
    ∑ x ∈ S, bareDegree G x at hSplitS
  rw [hRestSet,sum_singleton] at hSplitS
  have hSplitJ := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplitJ
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ J, bareDegree G x at hSplitJ
  omega

#print axioms noP_eight_four_star_center_degree_ge_nine

end Erdos151.Order67.ThirteenHighThirteen
